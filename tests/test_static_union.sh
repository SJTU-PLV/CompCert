#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cases="$root/tests/static_union"
work=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-static-union.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM

for runtime_file in ptr.rs callback.rs stdio.rs; do
  cp "$root/runtime/$runtime_file" "$work/$runtime_file"
done

for name in global_scalar global_array global_address union_access; do
  cc "$cases/$name.c" -o "$work/$name.c-bin"
  (cd "$work" && "$root/ccomp" -drustlight "$cases/$name.c")
  rustc -Awarnings "$work/$name.rs" -o "$work/$name.rs-bin"
  "$work/$name.c-bin" >"$work/$name.c-out"
  "$work/$name.rs-bin" >"$work/$name.rs-out"
  cmp "$work/$name.c-out" "$work/$name.rs-out"
done

# The generated compatibility boundary must remain local to expressions or
# statements; no generated function may be declared unsafe.
grep -F 'unsafe { counter' "$work/global_scalar.rs" >/dev/null
grep -F 'Ptr::from_ref(&mut values' "$work/global_array.rs" >/dev/null
grep -F 'unsafe {' "$work/global_array.rs" >/dev/null
grep -F 'Ptr::from_raw_parts(&raw mut value, 1)' "$work/global_address.rs" >/dev/null
grep -F 'unsafe {' "$work/union_access.rs" >/dev/null
grep -F 'value.byte.load' "$work/union_access.rs" >/dev/null
if grep -E '(^|[[:space:]])unsafe[[:space:]]+(extern[[:space:]]+"C"[[:space:]]+)?fn' \
    "$work"/global_scalar.rs "$work"/global_array.rs \
    "$work"/global_address.rs "$work"/union_access.rs >/dev/null; then
  echo "generated an unsafe function instead of a local unsafe block" >&2
  exit 1
fi
