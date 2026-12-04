#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-fused-capture.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM

rustc --edition=2021 --test "$root/tests/fused_capture/capture_drop_order.rs" \
  -o "$work/fused_capture"
"$work/fused_capture" --test-threads=1

# A source-level call in the RHS is lowered to a separate Rustlight call
# statement.  The fused closure therefore captures only its primitive result
# temporary; it does not capture or delay the call itself.
cp "$root/tests/fused_capture/rhs_call.c" "$work/rhs_call.c"
(
  cd "$work"
  clang -O0 rhs_call.c -o rhs_call.c.out
  ./rhs_call.c.out >c.stdout
  "$root/ccomp" -drustlight -ffused-ptr-access rhs_call.c \
    >translate.stdout 2>translate.stderr
  cp "$root/runtime/ptr.rs" "$root/runtime/callback.rs" \
    "$root/runtime/stdio.rs" .
  rustc -O --cap-lints=allow rhs_call.rs -o rhs_call.rs.out
  ./rhs_call.rs.out >rust.stdout
  cmp c.stdout rust.stdout
  grep -q 'store_at_with' rhs_call.rs
  call_line=$(grep -n 'make_value' rhs_call.rs | tail -1 | cut -d: -f1)
  store_line=$(grep -n 'store_at_with' rhs_call.rs | head -1 | cut -d: -f1)
  test "$call_line" -lt "$store_line"
)

# Literals, primitive locals, arithmetic, repeated reads, and primitive casts
# are positive members of the structured CaptureSilentRHS subset.
cp "$root/tests/fused_capture/primitive_rhs.c" "$work/primitive_rhs.c"
(
  cd "$work"
  clang -O0 primitive_rhs.c -o primitive_rhs.c.out
  ./primitive_rhs.c.out >primitive.c.stdout
  "$root/ccomp" -drustlight -ffused-ptr-access primitive_rhs.c \
    >primitive.translate.stdout 2>primitive.translate.stderr
  cp "$root/runtime/ptr.rs" "$root/runtime/callback.rs" \
    "$root/runtime/stdio.rs" .
  rustc -O --cap-lints=allow primitive_rhs.rs -o primitive_rhs.rs.out
  ./primitive_rhs.rs.out >primitive.rust.stdout
  cmp primitive.c.stdout primitive.rust.stdout
  grep -Eq '\[fused-ptr\].*stores=[5-9][0-9]*|\[fused-ptr\].*stores=[5-9]' \
    primitive.translate.stderr
  test "$(grep -c 'store_at_with' primitive_rhs.rs)" -eq 5
)

# An explicit reference nested under a pointer-to-integer cast is outside the
# capture-silent subset.  It must retain the legacy store path.
cp "$root/tests/fused_capture/explicit_ref_fallback.c" "$work/explicit_ref_fallback.c"
(
  cd "$work"
  clang -O0 explicit_ref_fallback.c -o explicit_ref_fallback.c.out
  ./explicit_ref_fallback.c.out >explicit_ref.c.stdout
  "$root/ccomp" -drustlight -ffused-ptr-access explicit_ref_fallback.c \
    >explicit_ref.translate.stdout 2>explicit_ref.translate.stderr
  cp "$root/runtime/ptr.rs" "$root/runtime/callback.rs" \
    "$root/runtime/stdio.rs" .
  rustc -O --cap-lints=allow explicit_ref_fallback.rs -o explicit_ref_fallback.rs.out
  ./explicit_ref_fallback.rs.out >explicit_ref.rust.stdout
  cmp explicit_ref.c.stdout explicit_ref.rust.stdout
  grep -Eq 'fallback_capture_rhs=[1-9][0-9]*' explicit_ref.translate.stderr
  if grep -q 'store_at_with' explicit_ref_fallback.rs; then
    echo "explicit reference RHS unexpectedly fused" >&2
    exit 1
  fi
)
