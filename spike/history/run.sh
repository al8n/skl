#!/bin/bash
# Builds and runs every release, one after the other. A release that does not build is left out.
#
# usage: spike/history/run.sh <directory for the results> [release...]
set -uo pipefail
mkdir -p "$1"
out="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
shift
[ $# -gt 0 ] || set -- v0_* x_*
export CARGO_TARGET_DIR="$out/target"
: >"$out/times.tsv"
: >"$out/counts.tsv"
: >"$out/left-out.txt"

instructions() {
  valgrind --tool=callgrind --callgrind-out-file=/dev/null "$@" 2>&1 >/dev/null |
    awk '/Collected :/ {print $4}'
}

for dir in "$@"; do
  echo "::group::$dir"
  if ! (cd "$dir" && cargo build --release); then
    echo "$dir" >>"$out/left-out.txt"
    echo "::endgroup::"
    continue
  fi
  bin="$out/target/release/$dir"
  "$bin" | tee -a "$out/times.tsv"
  for row in "insert_random 2048" "insert_ordered 2048" "get_hit 2048" "get_miss 2048" "scan 2048" \
    "get_hit 65536" "get_miss 65536" "scan 65536"; do
    read -r work entries <<<"$row"
    one="$(instructions "$bin" "$work" "$entries" 1)"
    five="$(instructions "$bin" "$work" "$entries" 5)"
    if [ -n "$one" ] && [ -n "$five" ]; then
      awk -v r="$dir" -v w="$work" -v n="$entries" -v a="$one" -v b="$five" \
        'BEGIN {printf "%s\t%s\t%s\t%.1f\n", r, w, n, (b - a) / 4 / n}' | tee -a "$out/counts.tsv"
    fi
  done
  echo "::endgroup::"
done

echo "=== nanoseconds for each entry, median and least"
cat "$out/times.tsv"
echo "=== instructions for each entry"
cat "$out/counts.tsv"
echo "=== left out"
cat "$out/left-out.txt"
