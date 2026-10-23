#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/clight2rust-ptr-tests.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM

rustc --edition=2021 --test "$root/tests/runtime_ptr.rs" -o "$work/runtime_ptr_tests"
"$work/runtime_ptr_tests"
