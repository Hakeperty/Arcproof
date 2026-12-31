#!/usr/bin/env bash
# Check that `arcproof fmt` is idempotent and preserves verdicts on a list of .arcp files.
# Usage: ARCPROOF=bootstrap/arcproof tools/check_fmt_roundtrip.sh file1.arcp [file2.arcp ...]
set -u
AP="${ARCPROOF:-bootstrap/arcproof}"
TMP="${TMPDIR:-$PWD/.tmp-fmt-roundtrip}"
mkdir -p "$TMP"
trap 'rm -rf "$TMP"' EXIT

fail=0
for f in "$@"; do
  name=$(echo "$f" | tr '/' '_')
  f1="$TMP/${name}.1.arcp"
  f2="$TMP/${name}.2.arcp"
  if ! "$AP" fmt "$f" > "$f1" 2>/dev/null; then
    echo "FMT_FAIL $f"
    fail=$((fail + 1))
    continue
  fi
  if ! "$AP" fmt "$f1" > "$f2" 2>/dev/null; then
    echo "FMT2_FAIL $f"
    fail=$((fail + 1))
    continue
  fi
  if ! cmp -s "$f1" "$f2"; then
    echo "NOT_IDEMPOTENT $f"
    fail=$((fail + 1))
    continue
  fi
  c0=$("$AP" check "$f" 2>&1 | grep -o 'AP[0-9]\{4\}' | sort -u | tr '\n' ' ')
  rc0=${PIPESTATUS[0]}
  c1=$("$AP" check "$f1" 2>&1 | grep -o 'AP[0-9]\{4\}' | sort -u | tr '\n' ' ')
  rc1=${PIPESTATUS[0]}
  if [ "$rc0" != "$rc1" ] || [ "$c0" != "$c1" ]; then
    echo "VERDICT_DIFF $f before=(rc=$rc0 $c0) after=(rc=$rc1 $c1)"
    fail=$((fail + 1))
  else
    echo "OK $f"
  fi
done
exit "$fail"
