#!/usr/bin/env bash
# fails.sh <compiler> <work folder>: what `--jobs` must refuse, and a process of `--jobs` that is killed. From the folder of this repository.
# Prints one line for each case that is not right, and at the end how many were right.
set -u
ap=$(realpath "$1"); work=$(realpath -m "$2"); repo=$(pwd)
rm -rf "$work"; mkdir -p "$work"
for x in tests library compiler; do ln -s "$repo/$x" "$work/$x"; done
cd "$work" || exit 1
ok=0; bad=0
want() {  # want <name> <exit number> <text that the output has> <command...>
  name="$1"; code="$2"; text="$3"; shift 3
  out=$(timeout 900 "$@" 2>&1); rc=$?
  if [ "$rc" = "$code" ] && printf '%s' "$out" | grep -qF -- "$text"; then ok=$((ok+1)); else bad=$((bad+1)); echo "WRONG $name: ends with $rc: $(printf '%s' "$out" | head -3)"; fi
}
f=tests/jobs/many_proven.arcp
# Without the folder of the store.
want "no store" 2 "--jobs needs the folder .arcproof/store/" "$ap" check --jobs 8 "$f"
mkdir -p .arcproof/store
# No number from 1 to 8, or a command that does not prove all functions.
for j in 0 9 x 12 ""; do want "--jobs '$j'" 2 "usage: arcproof" "$ap" check "$f" --jobs $j; done
want "--jobs at the end" 2 "usage: arcproof" "$ap" check "$f" --jobs
want "fmt --jobs" 2 "usage: arcproof" "$ap" fmt --jobs 2 "$f"
want "contract --jobs" 2 "usage: arcproof" "$ap" contract --jobs 2 "$f"
want "--jobs twice" 2 "usage: arcproof" "$ap" check --jobs 2 --jobs 2 "$f"
# In any place for check and build, in front of the file for run.
want "check f --jobs 4" 0 "proven" "$ap" check "$f" --jobs 4
want "check --json" 0 '"proven":true' "$ap" check "$f" --json --jobs 4
want "build --jobs" 0 "proven and built" "$ap" build --fast "$f" -o "$work/p1" --jobs 3
want "run --jobs --fast" 0 "" "$ap" run --jobs 5 --fast "$f"
want "--jobs run" 0 "" "$ap" --jobs 2 run "$f"
# A process of --jobs that is killed: the run says nothing about the program and ends with 3. Then it is all proven as before.
rm -rf .arcproof/store; mkdir -p .arcproof/store
"$ap" check --jobs 8 compiler/main.arcp > out.txt 2> err.txt &
p=$!
k=0; while [ -z "$(pgrep -P $p)" ] && [ $k -lt 600 ]; do sleep 0.05; k=$((k+1)); done
sleep 0.5
kill -9 $(pgrep -P $p | head -1) 2>/dev/null
wait $p; rc=$?
if [ "$rc" = 3 ] && grep -q "of --jobs was stopped by signal 9" err.txt && ! grep -q proven out.txt; then ok=$((ok+1)); else bad=$((bad+1)); echo "WRONG killed process: ends with $rc: $(head -3 out.txt err.txt)"; fi
want "after the killed one" 0 "proven" "$ap" check --jobs 8 compiler/main.arcp
cd "$repo" && rm -rf "$work"
echo "of $((ok+bad)) cases with --jobs: $ok right"
test "$bad" -eq 0
