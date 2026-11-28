#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
WORK=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-static-split.XXXXXX")
trap 'rm -rf "$WORK"' EXIT HUP INT TERM

for source in "$ROOT"/tests/static_split/*.c; do
  name=$(basename "$source" .c)
  dir="$WORK/$name"
  mkdir -p "$dir"
  cp "$source" "$ROOT"/runtime/*.rs "$dir/"
  (
    cd "$dir"
    gcc -O3 "$name.c" -o c.out -lm
    "$ROOT/ccomp" -drustlight "$name.c" >/dev/null 2>base.err
    rustc -O --cap-lints=allow "$name.rs" -o base.out
    ./c.out >c.stdout
    ./base.out >base.stdout
    cmp c.stdout base.stdout
    "$ROOT/ccomp" -drustlight -fstatic-direct "$name.c" >/dev/null 2>static.err
    rustc -O --cap-lints=allow "$name.rs" -o static.out
    ./static.out >static.stdout
    cmp c.stdout static.stdout
    # No StaticSplit decision is currently issued: fail closed to Ptr runtime.
    ! grep -q 'split_at_mut' "$name.rs"
  )
  echo "$name: conservative fallback PASS"
done
