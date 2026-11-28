#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
CCOMP=${CCOMP:-"$ROOT/ccomp"}
CC=${CC:-gcc}
RUSTC=${RUSTC:-rustc}
WORK=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-static-direct.XXXXXX")
trap 'rm -rf "$WORK"' EXIT HUP INT TERM

positive="i32_rw u64_loop f64_rw multiple_arrays scalar_call_no_access local_call_unrelated nested_scalar_calls"
fallback="address_escape unsupported_element pointer_offset_alias cross_type_cast unknown_external_call alias_call stored_address function_pointer_call returned_pointer may_write_call"
mixed="selective_call"
native="array_argument readonly_slice_int readonly_slice_two readonly_slice_reuse readonly_const_offset readonly_nested_offset readonly_backward_offset readonly_multiple_offsets range_exact_16 range_offset_4 range_sparse decision_same_ident_functions decision_same_shape_allocations decision_repeated_access"
readonly_fallback="readonly_slice_float_loop readonly_unknown_in_callee readonly_incompatible_call readonly_recursive readonly_cross_cast readonly_alias readonly_save_global readonly_integer_roundtrip readonly_one_past readonly_temp_chain readonly_branch_sources range_too_short range_offset_5_too_far range_mixed_callers range_negative range_overflow decision_unsigned_large_offset"

run_case() {
  name=$1
  kind=$2
  case_dir="$WORK/$name"
  mkdir -p "$case_dir"
  cp "$ROOT/tests/static_direct/$name.c" "$case_dir/$name.c"
  cp "$ROOT"/runtime/*.rs "$case_dir/"
  (
    cd "$case_dir"
    "$CC" -O3 "$name.c" -o c.out -lm
    "$CCOMP" -drustlight -fstatic-direct "$name.c" >translate.stdout 2>translate.stderr
    "$RUSTC" -O --cap-lints=allow -L "$ROOT/runtime" "$name.rs" -o rust.out
    ./c.out >c.stdout 2>c.stderr
    c_status=$?
    ./rust.out >rust.stdout 2>rust.stderr
    rust_status=$?
    test "$c_status" -eq "$rust_status"
    cmp c.stdout rust.stdout
    if test "$kind" = static; then
      grep -q '\[static-direct\] StaticDirect' translate.stderr
      grep -q 'std::convert::TryFrom' "$name.rs"
    elif test "$kind" = native; then
      grep -q '\[static-direct\] NativeReadOnlySlice' translate.stderr
      grep -q ': &\[' "$name.rs"
      grep -q '&.*\[\.\.\]' "$name.rs"
      if test "$name" = readonly_const_offset ||
         test "$name" = readonly_nested_offset ||
         test "$name" = readonly_backward_offset ||
         test "$name" = readonly_multiple_offsets; then
        ! grep -q '\.offset' "$name.rs"
        ! grep -q '\.load' "$name.rs"
      fi
      cp "$name.rs" optimized.rs
      "$CCOMP" -drustlight "$name.c" >baseline-translate.stdout 2>baseline-translate.stderr
      ! grep -q ': &\[' "$name.rs"
      "$RUSTC" -O --cap-lints=allow -L "$ROOT/runtime" "$name.rs" -o baseline-rust.out
      ./baseline-rust.out >baseline-rust.stdout 2>baseline-rust.stderr
      cmp c.stdout baseline-rust.stdout
      test "$(grep -c 'unsafe[[:space:]]*{' optimized.rs || true)" -eq \
           "$(grep -c 'unsafe[[:space:]]*{' "$name.rs" || true)"
    else
      grep -q '\[static-direct\] Dynamic' translate.stderr
      grep -q 'Ptr::from_ref' "$name.rs"
    fi
  )
  echo "$name: $kind PASS"
}

for name in $positive; do
  run_case "$name" static
  grep -q '\[static-direct\] call-effect NoAccessToAllocation=' "$WORK/$name/translate.stderr"
done
for name in $fallback; do run_case "$name" fallback; done
for name in $native; do run_case "$name" native; done
for name in $readonly_fallback; do
  run_case "$name" fallback
  ! grep -q '\[static-direct\] NativeReadOnlySlice' "$WORK/$name/translate.stderr"
done
grep -q 'range=\[0,16)' "$WORK/range_exact_16/translate.stderr"
grep -q 'range=\[0,16)' "$WORK/range_offset_4/translate.stderr"
grep -q '&.*\[4usize\.\.' "$WORK/range_offset_4/optimized.rs"
grep -Eq 'insufficient-calls=[1-9]' "$WORK/range_too_short/translate.stderr"
grep -Eq 'insufficient-calls=[1-9]' "$WORK/range_offset_5_too_far/translate.stderr"
grep -Eq 'insufficient-calls=[1-9]' "$WORK/range_mixed_callers/translate.stderr"
grep -Eq 'required-range unknown=[1-9]' "$WORK/readonly_slice_float_loop/translate.stderr"
for name in unknown_external_call may_write_call; do
  grep -q 'reason=CallReceivesAllocation' "$WORK/$name/translate.stderr"
done
grep -q 'call-effect UnknownEffect=' "$WORK/unknown_external_call/translate.stderr"
grep -q 'call-effect MayWrite=' "$WORK/may_write_call/translate.stderr"
grep -q 'call-effect UnknownEffect=' "$WORK/function_pointer_call/translate.stderr"
for name in $mixed; do
  run_case "$name" mixed
  case_dir="$WORK/$name"
  grep -q '\[static-direct\] StaticDirect main::independent' "$case_dir/translate.stderr"
  grep -q '\[static-direct\] Dynamic main::related reason=CallReceivesAllocation' "$case_dir/translate.stderr"
  grep -q 'std::convert::TryFrom' "$case_dir/$name.rs"
  grep -q 'Ptr::from_ref' "$case_dir/$name.rs"
done
