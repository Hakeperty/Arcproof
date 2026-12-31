#!/bin/sh
# `arcproof explain AP0002` states the limits from SPEC.md and docs/errors.md.
set -eu
compiler="${1:-./arcproof}"
out=$("$compiler" explain AP0002)
printf '%s\n' "$out" | grep -F 'One file is larger than 1 MB, all files of the program together are larger than 2,200,000 bytes, or there are more than 1000 of them.' >/dev/null
printf '%s\n' "$out" | grep -F 'more than 100 parts stand inside each other' >/dev/null
if printf '%s\n' "$out" | grep -F 'The file is larger than 1 MB, or has more than 100 parts' >/dev/null; then
  echo 'old AP0002 limit text is still there' >&2
  exit 1
fi
