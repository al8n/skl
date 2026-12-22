#!/usr/bin/env bash
# Runs Criterion benchmarks on a base revision and the checked-out head in one
# runner job using alternating ABBA rounds, for `.github/workflows/benchmark.yml`.
#
# Usage: ci/ab_bench.sh <base-rev> <work-dir>
#
# Environment variables:
#   AB_ROUNDS           Number of alternating rounds (default: 2 => A B B A).
#   AB_FILTER           Optional Criterion benchmark regex filter (default: empty).
#   AB_TARGET_RUSTFLAGS Per-target rustflags scoped via CARGO_TARGET_<TRIPLE>_RUSTFLAGS
#                       (default: "-C llvm-args=-align-all-functions=6").
#
# When both `base` and `head` declare the `skl_bench` target, builds both trees
# directly in bench profile. When `base` predates `skl_bench`, stages identical
# ephemeral harness crates against `base` and `head` using `head`'s benchmark
# sources so head-to-head ABBA still measures base vs head on the introducing PR.
set -euo pipefail

if [ "$#" -ne 2 ]; then
  echo "usage: $0 <base-rev> <work-dir>" >&2
  exit 2
fi

base_rev="$1"
work="$(python3 -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$2")"
head_tree="$(pwd -P)"
base_tree="$work/base"
criterion_home="$work/criterion"
rounds="${AB_ROUNDS:-2}"
filter="${AB_FILTER:-}"
extra_target_flags="${AB_TARGET_RUSTFLAGS--C llvm-args=-align-all-functions=6}"

if ! [[ "$rounds" =~ ^[1-9][0-9]*$ ]]; then
  echo "::error::AB_ROUNDS must be a positive integer (got: '$rounds')" >&2
  exit 2
fi

if [ -e "$base_tree" ]; then
  echo "::error::base worktree path '$base_tree' already exists; pass a fresh work-dir" >&2
  exit 1
fi
if [ -d "$criterion_home" ] && [ -n "$(ls -A "$criterion_home" 2>/dev/null || true)" ]; then
  echo "::error::criterion home '$criterion_home' is non-empty; pass a fresh work-dir to avoid mixing stale estimates" >&2
  exit 1
fi

host_triple="$(rustc -vV | awk '/^host:/ && !found {print $2; found=1}')"
if [ -z "$host_triple" ]; then
  echo "::error::failed to determine rustc host triple" >&2
  exit 1
fi
target_rustflags_var="CARGO_TARGET_$(printf '%s' "$host_triple" | tr '[:lower:]-' '[:upper:]_')_RUSTFLAGS"
target_flags="${extra_target_flags:+$extra_target_flags }-C symbol-mangling-version=v0"

mkdir -p "$work" "$criterion_home"

created_worktree=0
cleanup() {
  if [ "$created_worktree" -eq 1 ] && [ -e "$base_tree" ]; then
    git -C "$head_tree" worktree remove --force "$base_tree" >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

git -C "$head_tree" worktree add --detach "$base_tree" "$base_rev"
created_worktree=1

has_skl_bench() {
  cargo metadata --no-deps --format-version 1 --manifest-path "$1/Cargo.toml" \
    | python3 -c '
import json, sys
for package in json.load(sys.stdin)["packages"]:
    if package.get("name") != "skl":
        continue
    for target in package["targets"]:
        if "bench" in target["kind"] and target["name"] == "skl_bench":
            sys.exit(0)
sys.exit(1)
'
}

extract_exe() {
  local build_json="$1"
  local expected_name="$2"
  python3 - "$build_json" "$expected_name" <<'PY'
import json, sys

expected = sys.argv[2]
found = None
with open(sys.argv[1], encoding="utf-8") as handle:
    for line in handle:
        line = line.strip()
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact":
            continue
        exe = msg.get("executable")
        target = msg.get("target") or {}
        kinds = target.get("kind") or []
        if exe and target.get("name") == expected and ("bench" in kinds or "bin" in kinds):
            found = exe

if not found:
    raise SystemExit(f"missing built executable for `{expected}` in `{sys.argv[1]}`")
print(found)
PY
}

stage_harness() {
  local harness_dir="$1"
  local skl_tree="$2"
  rm -rf "$harness_dir"
  mkdir -p "$harness_dir"
  cp "$head_tree/benches/skl_bench.rs" "$harness_dir/skl_bench.rs"
  cp -R "$head_tree/benches/common" "$harness_dir/common"
  cat >"$harness_dir/Cargo.toml" <<EOF
[workspace]

[package]
name = "skl-bench-harness"
version = "0.0.0"
edition = "2021"
publish = false

[[bin]]
name = "skl_bench"
path = "skl_bench.rs"

[dependencies]
skl = { path = "${skl_tree}" }
criterion = "0.5"
crossbeam-skiplist = "0.1"
parking_lot = "0.12"

[profile.release]
opt-level = 3
debug = false
codegen-units = 1
lto = "thin"
incremental = false
debug-assertions = false
overflow-checks = false
rpath = false
EOF
}

dump_json_errors() {
  local build_json="$1"
  python3 - "$build_json" <<'PY' >&2
import json, sys
with open(sys.argv[1], encoding="utf-8") as handle:
    for line in handle:
        line = line.strip()
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") == "compiler-message":
            rendered = (msg.get("message") or {}).get("rendered")
            if rendered:
                sys.stderr.write(rendered)
PY
}

build_direct() {
  local side_name="$1"
  local tree="$2"
  local target_dir="$3"
  if ! (
    cd "$tree"
    env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS "${target_rustflags_var}=${target_flags}" \
      CARGO_TARGET_DIR="$target_dir" \
      cargo bench -p skl --target "$host_triple" --bench skl_bench --no-run --message-format=json
  ) >"$work/build-${side_name}.json"; then
    dump_json_errors "$work/build-${side_name}.json"
    exit 1
  fi
  extract_exe "$work/build-${side_name}.json" "skl_bench"
}

build_harness() {
  local side_name="$1"
  local harness_dir="$2"
  local target_dir="$3"
  if ! (
    cd "$harness_dir"
    env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS "${target_rustflags_var}=${target_flags}" \
      CARGO_TARGET_DIR="$target_dir" \
      cargo build --release --target "$host_triple" --bin skl_bench --message-format=json
  ) >"$work/build-${side_name}.json"; then
    dump_json_errors "$work/build-${side_name}.json"
    exit 1
  fi
  extract_exe "$work/build-${side_name}.json" "skl_bench"
}

run_exe() {
  local exe="$1"
  local baseline="$2"
  local args=(--bench --quick --save-baseline "$baseline")
  if [ -n "$filter" ]; then
    args+=("$filter")
  fi
  CRITERION_HOME="$criterion_home" "$exe" "${args[@]}"
}

if ! has_skl_bench "$head_tree"; then
  echo "::error::head does not declare Criterion bench target \`skl_bench\` in package \`skl\`" >&2
  exit 1
fi

echo "host triple: $host_triple"
echo "scoped flags: ${target_rustflags_var}=${target_flags}"
echo "rounds: $rounds | filter: ${filter:-<all>}"

echo "ab" >"$work/mode.txt"

if has_skl_bench "$base_tree"; then
  echo "::group::build both sides directly"
  base_exe="$(build_direct base "$base_tree" "$work/target-base")"
  head_exe="$(build_direct head "$head_tree" "$work/target-head")"
  echo "::endgroup::"
else
  echo "::notice::base revision ${base_rev} predates skl_bench; staging identical harness crates for base and head"
  echo "::group::build both sides via staged harness"
  stage_harness "$work/harness-base" "$base_tree"
  stage_harness "$work/harness-head" "$head_tree"
  base_exe="$(build_harness base "$work/harness-base" "$work/target-base")"
  head_exe="$(build_harness head "$work/harness-head" "$work/target-head")"
  echo "::endgroup::"
fi

echo "::group::verify deterministic checksums on base and head"
"$base_exe" --verify
"$head_exe" --verify
echo "::endgroup::"

for round in $(seq 1 "$rounds"); do
  if [ $((round % 2)) -eq 1 ]; then
    order=(base head)
  else
    order=(head base)
  fi
  for side in "${order[@]}"; do
    echo "::group::skl_bench $side round $round/$rounds"
    if [ "$side" = "base" ]; then
      run_exe "$base_exe" "base_r${round}"
    else
      run_exe "$head_exe" "head_r${round}"
    fi
    echo "::endgroup::"
  done
done
