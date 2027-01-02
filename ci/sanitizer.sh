#!/bin/bash
# usage: ci/sanitizer.sh [all|asan-lsan|msan|tsan]
set -euo pipefail
set -x

pass="${1:-all}"

export ASAN_OPTIONS="detect_odr_violation=0 detect_leaks=0"

run_asan_lsan() {
  # Run address sanitizer
  RUSTFLAGS="--cfg all_skl_tests -Z sanitizer=address" \
  cargo test --lib --all-features --target x86_64-unknown-linux-gnu

  # Run leak sanitizer
  RUSTFLAGS="--cfg all_skl_tests -Zsanitizer=leak" \
  cargo test -Zbuild-std --release --tests --target x86_64-unknown-linux-gnu --features memmap
}

run_msan() {
  # Run memory sanitizer
  RUSTFLAGS="--cfg all_skl_tests -Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  RUSTDOCFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std --release --tests --target x86_64-unknown-linux-gnu --features memmap

  # Verify MSan catches reading an uninitialized arena byte (negative control)
  RUSTFLAGS="--cfg skl_msan_neg -Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std --release --lib --no-run --target x86_64-unknown-linux-gnu --features memmap
  set +e
  msan_neg_out="$(
    RUSTFLAGS="--cfg skl_msan_neg -Zsanitizer=memory -Zsanitizer-memory-track-origins" \
    cargo test -Zbuild-std --release --lib --target x86_64-unknown-linux-gnu --features memmap \
      -- --exact tests::msan_negative_control_reads_uninit_arena_byte 2>&1
  )"
  msan_neg_rc=$?
  set -e
  printf '%s\n' "$msan_neg_out"
  if [ "$msan_neg_rc" -eq 0 ]; then
    echo "error: MSan negative control unexpectedly passed" >&2
    exit 1
  fi
  if ! printf '%s\n' "$msan_neg_out" | grep -q "MemorySanitizer"; then
    echo "error: MSan negative control exited $msan_neg_rc without a MemorySanitizer diagnostic" >&2
    exit 1
  fi
}

run_tsan() {
  # Run thread sanitizer
  RUSTFLAGS="--cfg all_skl_tests -Z sanitizer=thread" \
  cargo -Zbuild-std test --lib --target x86_64-unknown-linux-gnu --features memmap
}

case "$pass" in
  all)
    run_asan_lsan
    run_msan
    run_tsan
    ;;
  asan-lsan)
    run_asan_lsan
    ;;
  msan)
    run_msan
    ;;
  tsan)
    run_tsan
    ;;
  *)
    echo "usage: $0 [all|asan-lsan|msan|tsan]" >&2
    exit 2
    ;;
esac
