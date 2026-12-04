#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-runtime-correspondence.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM

rustc --edition=2021 --test "$root/tests/runtime_fused_correspondence.rs" \
  -o "$work/runtime_fused_correspondence"
"$work/runtime_fused_correspondence" --test-threads=1
