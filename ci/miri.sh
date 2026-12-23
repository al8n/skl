#!/bin/bash
# usage: ci/miri.sh <sb|tb> <target> <part> <parts>
#
# Runs one of `parts` shares of the unit tests under Miri, with one interpreter per core. All shares
# together run every test once under the aliasing model: Stacked Borrows (sb) or Tree Borrows (tb).
# The first share also runs the list's tests with threads many times, each time in another order.
set -euo pipefail

model="${1:?no aliasing model: sb or tb}"
target="${2:?no target}"
part="${3:?no part, from 1 to the number of parts}"
parts="${4:?no number of parts}"

MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-symbolic-alignment-check"
case "$model" in
  sb) ;;
  tb) MIRIFLAGS+=" -Zmiri-tree-borrows" ;;
  *)
    echo "error: unknown aliasing model: $model" >&2
    exit 2
    ;;
esac
export MIRIFLAGS

# Under Miri, a group of tests is compiled only if its cfg is set. One binary gets all of them.
RUSTFLAGS=""
for list in generic dynamic; do
  for group in unsync_map unsync_versioned sync_map sync_versioned \
    sync_{map,multiple_version}_concurrent{,_with_optimistic_freelist,_with_pessimistic_freelist}; do
    RUSTFLAGS+=" --cfg test_${list}_${group}"
  done
done
export RUSTFLAGS

rustup toolchain install nightly --component miri,rust-src
rustup override set nightly
cargo miri setup --target "$target"

args=(miri test --target "$target" --lib --features memmap)
cargo "${args[@]}" --no-run
list="$(cargo "${args[@]}" -- --list --format terse)"
tests=()
while IFS= read -r name; do
  tests+=("$name")
done < <(sed -n 's/: test$//p' <<<"$list" | sort)
echo "${#tests[@]} tests in $parts parts"
if [ "${#tests[@]}" -eq 0 ]; then
  echo "error: no tests found" >&2
  exit 1
fi

workers="$(nproc)"
logs="$(mktemp -d)"
pids=()
counts=()
for ((w = 0; w < workers; w++)); do
  # The variants of a test are neighbours in the list and take equally long, so deal them out.
  share=()
  for ((i = (part - 1) * workers + w; i < ${#tests[@]}; i += parts * workers)); do
    share+=("${tests[i]}")
  done
  counts+=("${#share[@]}")
  if [ "${#share[@]}" -eq 0 ]; then
    pids+=("")
    continue
  fi
  (cargo "${args[@]}" -- --exact "${share[@]}" 2>&1 | tee "$logs/$w" | sed -u "s/^/[$w] /") &
  pids+=("$!")
done

status=0
for ((w = 0; w < workers; w++)); do
  [ -n "${pids[w]}" ] || continue
  if ! wait "${pids[w]}"; then
    echo "error: worker $w failed" >&2
    status=1
  elif ! grep -Eq "^running ${counts[w]} tests?$" "$logs/$w"; then
    echo "error: worker $w did not run its ${counts[w]} tests" >&2
    status=1
  fi
done

if [ "$part" -eq 1 ]; then
  export MIRIFLAGS="$MIRIFLAGS -Zmiri-many-seeds=0..32"
  cargo "${args[@]}" -- list::tests::threads || status=1
fi
exit "$status"
