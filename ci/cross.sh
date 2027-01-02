#!/usr/bin/env bash
# Build `skl` for a list of targets sequentially in one target directory.
#
# Usage: ci/cross.sh <target>...
#
# Continues after a failure, prints one status line per target, and exits
# non-zero at the end listing every target that failed.
set -uo pipefail

if [ "$#" -lt 1 ]; then
  echo "usage: $0 <target>..." >&2
  exit 2
fi

failed=()
summary=()

for target in "$@"; do
  start_s="$(date +%s)"
  echo "::group::cross ${target}"
  if rustup target add "$target" && cargo build --target "$target" --no-default-features --features std; then
    rc=0
  else
    rc=$?
  fi
  echo "::endgroup::"
  elapsed=$(( $(date +%s) - start_s ))
  if [ "$rc" -eq 0 ]; then
    line="[ok]   ${target} (${elapsed}s)"
  else
    line="[FAIL] ${target} (${elapsed}s, exit ${rc})"
    failed+=("$target")
  fi
  echo "$line"
  summary+=("$line")
done

echo ""
echo "=== cross summary ==="
for line in "${summary[@]}"; do
  echo "  $line"
done

if [ "${#failed[@]}" -gt 0 ]; then
  echo "::error::cross failed for ${#failed[@]} target(s): ${failed[*]}"
  exit 1
fi
