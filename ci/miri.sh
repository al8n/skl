#!/bin/bash
# usage: ci/miri.sh <sb|tb> <target> <part> <parts>
#
# Runs one of `parts` shares of all unit tests under Miri across all available
# CPU cores. All shares together run every test once under the aliasing model:
# Stacked Borrows (sb) or Tree Borrows (tb).
# The first share also runs the list's tests with threads under many seeds.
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

if [ "$(uname)" = "Linux" ]; then
  case "$target" in
    aarch64-unknown-linux-gnu) pkg="gcc-aarch64-linux-gnu" ;;
    i686-unknown-linux-gnu) pkg="gcc-multilib" ;;
    powerpc64-unknown-linux-gnu) pkg="gcc-powerpc64-linux-gnu" ;;
    s390x-unknown-linux-gnu) pkg="gcc-s390x-linux-gnu" ;;
    riscv64gc-unknown-linux-gnu) pkg="gcc-riscv64-linux-gnu" ;;
    *) pkg="" ;;
  esac
  if [ -n "$pkg" ]; then
    sudo apt-get update && sudo apt-get install -y "$pkg"
  fi
fi

if ! rustup component list --installed --toolchain nightly 2>/dev/null | grep -q '^miri' \
  || ! rustup component list --installed --toolchain nightly 2>/dev/null | grep -q '^rust-src'; then
  rustup toolchain install nightly --no-self-update --component miri --component rust-src
fi
rustup override set nightly

unset RUSTFLAGS
cargo miri setup --target "$target"

export MIRIFLAGS

python3 -B ci/miri_run.py --selftest
python3 -B ci/miri_run.py --package skl --target "$target" --features memmap --part "$part" --parts "$parts"

if [ "$part" -eq 1 ]; then
  export MIRIFLAGS="$MIRIFLAGS -Zmiri-many-seeds=0..32"
  cargo miri test --target "$target" --lib --features memmap -- list::tests::threads
fi
