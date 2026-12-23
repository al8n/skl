#!/bin/bash
# usage: spike/node/run.sh <directory for the results>
#
# times.tsv: nanoseconds for each entry. counts.tsv: for each entry, the instructions, and the misses
# of a first cache of 32 KiB and of a last one of 2 MiB, at 262,144 entries.
set -euo pipefail
mkdir -p "$1"
out="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
CARGO_TARGET_DIR="$out/target" cargo build --release
export NODE_BIN="$out/target/release/node"

"$NODE_BIN" 65536 1048576 | tee "$out/times.tsv"
"$NODE_BIN" 4194304 | tee "$out/times-4m.tsv"

one() {
  IFS=$'\t' read -r list keys work <<<"$1"
  events() {
    valgrind --tool=callgrind --callgrind-out-file=/dev/null --cache-sim=yes \
      --I1=32768,8,64 --D1=32768,8,64 --LL=2097152,16,64 \
      "$NODE_BIN" count "$list" "$keys" "$work" 262144 "$2" 2>&1 >/dev/null |
      awk '/Collected :/ {print $4, $8 + $9, $11 + $12}'
  }
  first="$(events "$1" 1)"
  second="$(events "$1" 2)"
  awk -v row="$1" -v a="$first" -v b="$second" 'BEGIN {
    split(a, x, " "); split(b, y, " "); n = 262144
    printf "%s\t%.1f\t%.2f\t%.2f\n", row, (y[1] - x[1]) / n, (y[2] - x[2]) / n, (y[3] - x[3]) / n
  }'
}
export -f one

"$NODE_BIN" names | while IFS= read -r list; do
  for keys in random16 shared24; do
    [ "$list" = "crossbeam, arrays" ] && [ "$keys" = shared24 ] && continue
    for work in insert hit miss; do
      printf '%s\t%s\t%s\0' "$list" "$keys" "$work"
    done
  done
done | xargs -0 -P "$(nproc)" -n 1 bash -c 'one "$1"' _ | sort | tee "$out/counts.tsv"
