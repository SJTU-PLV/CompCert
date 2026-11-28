#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
CCOMP=${CCOMP:-"$ROOT/ccomp"}
CC=${CC:-gcc}
RUSTC=${RUSTC:-rustc}
WORK=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-struct-access.XXXXXX")
trap 'rm -rf "$WORK"' EXIT HUP INT TERM

positive="single_field multiple_fields two_objects alias_write call_between pointer_field rhs_side_effect heap_owner array_offset"
fallback="complex_pointer_place nested_field"

run_case() {
  name=$1
  expected=$2
  case_dir="$WORK/$name"
  mkdir -p "$case_dir"
  cp "$ROOT/tests/struct_access/$name.c" "$case_dir/$name.c"
  cp "$ROOT"/runtime/*.rs "$case_dir/"
  (
    cd "$case_dir"
    "$CC" -O3 "$name.c" -o c.out -lm
    ./c.out >c.stdout 2>c.stderr

    "$CCOMP" -drustlight "$name.c" >baseline.translate.stdout 2>baseline.translate.stderr
    cp "$name.rs" baseline.rs
    "$RUSTC" -O --cap-lints=allow -L "$ROOT/runtime" baseline.rs -o baseline.out
    ./baseline.out >baseline.stdout 2>baseline.stderr
    cmp c.stdout baseline.stdout
    ! grep -q '\.with_mut(0' baseline.rs

    "$CCOMP" -drustlight -fstruct-access "$name.c" >optimized.translate.stdout 2>optimized.translate.stderr
    cp "$name.rs" optimized.rs
    "$RUSTC" -O --cap-lints=allow -L "$ROOT/runtime" optimized.rs -o optimized.out
    ./optimized.out >optimized.stdout 2>optimized.stderr
    cmp c.stdout optimized.stdout
    if test "$expected" = scoped; then
      grep -q '\.with_mut(0' optimized.rs
    else
      ! grep -q '\.with_mut(0' optimized.rs
    fi
    test "$(grep -c 'unsafe[[:space:]]*{' baseline.rs || true)" -eq \
         "$(grep -c 'unsafe[[:space:]]*{' optimized.rs || true)"

    if test "$name" = pointer_field; then
      grep -q 'let mut __tmp = .*load(0)' optimized.rs
      grep -q '__tmp.next' optimized.rs
    fi
  )
  echo "$name: $expected PASS"
}

for name in $positive; do run_case "$name" scoped; done
for name in $fallback; do run_case "$name" fallback; done
