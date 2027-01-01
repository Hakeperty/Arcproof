#!/usr/bin/env bash
# same.sh <compiler> <work folder> <file.arcp>...
# `--jobs` may change nothing but the time. For each file, in a folder of its own, from the folder of this repository:
#   1. `check f` without a store: what it prints on both outputs, and its exit number;
#   2. `check --jobs 8 f` with an empty store, 3. again with the store that it filled, 4. `check --jobs 1 f` with that store.
# 2, 3 and 4 have to give 1, byte for byte. A `.txt` in tests/programs says what `run` prints; `run --jobs 8` has to print the same.
# With REF=<folder>, 1 is read from there (as the CI step before wrote it: the path with `/` and `.` as `_`).
# Prints one line for each file that differs, and at the end how many were compared. P=4 runs four files at once.
set -u
ap=$(realpath "$1"); work=$(realpath -m "$2"); shift 2
repo=$(pwd); ref_dir=""
if [ -n "${REF:-}" ]; then ref_dir=$(realpath "$REF"); fi
mkdir -p "$work"
said() {  # what a run prints on both outputs, and how it ends
  out=$(timeout 900 "$ap" "$@" 2>&1); rc=$?
  if [ -n "$out" ]; then printf '%s\nends with %s' "$out" "$rc"; else printf 'ends with %s' "$rc"; fi
}
one() {
  f="$1"; m=$(printf '%s' "$f" | tr '/.' '__')
  d="$work/$m"
  rm -rf "$d"; mkdir -p "$d"
  for x in tests library examples compiler; do [ -e "$repo/$x" ] && ln -s "$repo/$x" "$d/$x"; done
  cd "$d" || exit 1
  if [ -n "$ref_dir" ] && [ -f "$ref_dir/$m" ]; then ref=$(cat "$ref_dir/$m"); else ref=$(said check "$f"); fi
  mkdir -p .arcproof/store
  for how in "--jobs 8" "--jobs 8" "--jobs 1"; do
    got=$(said check $how "$f")
    if [ "$got" != "$ref" ]; then echo "DIFFERS check $how $f"; diff <(printf '%s\n' "$ref") <(printf '%s\n' "$got") | head -20; fi
  done
  t="${f%.arcp}.txt"
  case "$f" in tests/programs/*) if [ -f "$t" ]; then
    args=$(sed -n '1s/^inputs: //p' "$t")
    got=$(timeout 900 "$ap" run --jobs 8 "$f" $args 2>&1 | grep -v '^(ends with') || true
    want=$(grep -v '^(ends with' "$t" | grep -v '^inputs: ' | grep -v '^ends with ') || true
    if [ "$got" != "$want" ]; then echo "DIFFERS run --jobs 8 $f"; fi
  fi;; esac
  cd "$repo" && rm -rf "$d"
  echo "compared $f"
}
export -f said one; export ap work repo ref_dir
printf '%s\n' "$@" | xargs -P "${P:-1}" -I{} bash -c 'one "$1"' _ {} > "$work/same.txt"
grep -v '^compared ' "$work/same.txt"
n=$(grep -c '^compared ' "$work/same.txt"); bad=$(grep -c '^DIFFERS ' "$work/same.txt")
echo "of $n programs: $bad give something else with --jobs"
test "$bad" -eq 0
