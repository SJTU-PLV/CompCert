#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-fused.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM

positive="offset_zero positive_offset negative_offset derived_chain heap_owner borrowed_owner alias rhs_side_effect repeated_access"
fallback="one_past derived_escape complex_base aggregate_store"

run_case() {
  name=$1
  expected=$2
  case_dir="$work/$name"
  mkdir -p "$case_dir"
  cp "$root/tests/fused_ptr_access/$name.c" "$case_dir/$name.c"
  cp "$root/runtime/ptr.rs" "$root/runtime/callback.rs" "$root/runtime/stdio.rs" "$case_dir/"
  (
    cd "$case_dir"
    gcc -O3 "$name.c" -lm -o c.out
    ./c.out >c.stdout 2>c.stderr
    "$root/ccomp" -drustlight "$name.c" >default.translate.stdout 2>default.translate.stderr
    rustc -O --cap-lints=allow "$name.rs" -o default.out
    ./default.out >default.stdout 2>default.stderr
    cmp c.stdout default.stdout
    cp "$name.rs" default.rs

    "$root/ccomp" -drustlight -ffused-ptr-access "$name.c" >fused.translate.stdout 2>fused.translate.stderr
    rustc -O --cap-lints=allow "$name.rs" -o fused.out
    ./fused.out >fused.stdout 2>fused.stderr
    cmp c.stdout fused.stdout
    cmp default.stdout fused.stdout
    if grep -q 'load_at\|store_at_with' default.rs; then
      echo "$name: default mode unexpectedly emitted fused access" >&2
      exit 1
    fi
    case "$expected" in
      fused)
        # Addition-based reads deliberately preserve the legacy `.load(usize)`
        # conversion and may therefore eliminate only the receiver clone.  Use
        # the compiler's structured diagnostic instead of requiring a
        # particular fused Runtime method spelling.
        grep -Eq '\[fused-ptr\] loads=[1-9][0-9]*|\[fused-ptr\].* stores=[1-9][0-9]*' fused.translate.stderr
        ;;
      fallback)
        if grep -q 'load_at\|store_at_with' "$name.rs"; then
          echo "$name: expected complete fallback" >&2
          exit 1
        fi
        ;;
      cast_fallback)
        grep -q '(p.clone()).load' "$name.rs"
        if grep -q 'p.load_at\|p.store_at_with' "$name.rs"; then
          echo "$name: cross-type target unexpectedly fused" >&2
          exit 1
        fi
        ;;
    esac
    grep -q '\[fused-ptr\]' fused.translate.stderr
  )
  echo "$name: ok ($expected)"
}

for name in $positive; do run_case "$name" fused; done
for name in $fallback; do run_case "$name" fallback; done
run_case cross_type_cast cast_fallback
