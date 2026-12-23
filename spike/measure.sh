#!/bin/bash
# usage: spike/measure.sh <entries> "<maps>" [arguments for Criterion...]
#
# Measures each map in a process of its own, with a limit on its memory, and writes what memory is
# free every five seconds. A map that fails leaves the others their numbers.
set -uo pipefail

out="${RUNNER_TEMP:?}/out"
entries="$1"
maps="$2"
shift 2

while true; do
  echo "$(date +%T) $(free -m | sed -n 2p)"
  sleep 5
done >>"$out/free.txt" &
sampler=$!

status=0
for map in $maps; do
  echo "== $map at $entries entries" | tee -a "$out/free.txt"
  if ! SKL_BENCH_ENTRIES="$entries" SKL_BENCH_MAPS="$map" prlimit --as=12884901888 \
    cargo bench --bench memtable -- --noplot "$@" 2>&1 | tee -a "$out/measure-$entries.txt"; then
    echo "$map at $entries entries failed" | tee -a "$out/failed.txt"
    status=1
  fi
done

kill "$sampler"
exit "$status"
