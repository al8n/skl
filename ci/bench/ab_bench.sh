#!/usr/bin/env bash
# Same-runner Criterion A/B benchmark driver with alternating ABBA scheduling,
# optional A/A control (`base -> head1 -> head2`), optional disassembly/SHA-256
# verification (`--disasm`), and graceful head-only fallback when `base` lacks
# common bench targets.
#
# Usage:
#   ci/bench/ab_bench.sh [options] <base-rev> <work-dir>
#   ci/bench/ab_bench.sh --self [options] <work-dir>
#
# Options:
#   --rounds N            Number of rounds (default: 2 => ABBA, or 2 control triples)
#   --filter REGEX        Optional Criterion regex filter (must not start with '-')
#   --benches "b1 b2"     Explicit space-separated Criterion bench targets
#   --exclude-benches "x" Space-separated bench targets to ignore (default: "icount")
#   --package PKG         Restrict bench discovery and builds to workspace package PKG
#   --control             Run base -> head1 -> head2 per round to calibrate A/A noise band
#   --disasm              Record timed binary SHA-256, verified.txt, llvm-nm, llvm-objdump
#   --self                Compare HEAD against itself (two independent builds of HEAD)
#
# Environment overrides:
#   AB_ROUNDS, AB_FILTER, AB_BENCHES, AB_EXCLUDE_BENCHES, AB_PACKAGE,
#   AB_CONTROL (true/false), AB_DISASM (true/false),
#   AB_CARGO_FEATURES (default: "--all-features"),
#   AB_CRITERION_ARGS (default: "--quick --noplot"),
#   AB_TARGET_RUSTFLAGS (default: "-C llvm-args=-align-all-functions=6").
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=ci/bench/cargo_artifacts.sh
source "$script_dir/cargo_artifacts.sh"

usage() {
  sed -n '/^# Usage:/,/^set -euo/p' "$0" | sed '$d; s/^# \{0,1\}//' >&2
  exit 2
}

rounds="${AB_ROUNDS:-2}"
filter="${AB_FILTER:-}"
explicit_benches="${AB_BENCHES:-}"
exclude_benches="${AB_EXCLUDE_BENCHES:-icount}"
pkg="${AB_PACKAGE:-${BENCH_PACKAGE:-}}"
control="${AB_CONTROL:-false}"
disasm="${AB_DISASM:-false}"
self_mode="false"
cargo_features="${AB_CARGO_FEATURES:---all-features}"
criterion_args_str="${AB_CRITERION_ARGS:---quick --noplot}"
extra_target_flags="${AB_TARGET_RUSTFLAGS--C llvm-args=-align-all-functions=6}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --rounds)
      [ "$#" -ge 2 ] || usage
      rounds="$2"
      shift 2
      ;;
    --filter)
      [ "$#" -ge 2 ] || usage
      filter="$2"
      shift 2
      ;;
    --benches)
      [ "$#" -ge 2 ] || usage
      explicit_benches="$2"
      shift 2
      ;;
    --exclude-benches)
      [ "$#" -ge 2 ] || usage
      exclude_benches="$2"
      shift 2
      ;;
    --package)
      [ "$#" -ge 2 ] || usage
      pkg="$2"
      shift 2
      ;;
    --control)
      control="true"
      shift
      ;;
    --disasm)
      disasm="true"
      shift
      ;;
    --self)
      self_mode="true"
      shift
      ;;
    --help | -h)
      usage
      ;;
    --)
      shift
      break
      ;;
    -*)
      echo "::error::unknown option: $1" >&2
      usage
      ;;
    *)
      break
      ;;
  esac
done

if [ "$self_mode" = "true" ]; then
  if [ "$#" -eq 1 ]; then
    base_arg="HEAD"
    work_arg="$1"
  elif [ "$#" -eq 2 ]; then
    base_arg="$1"
    work_arg="$2"
  else
    usage
  fi
else
  [ "$#" -eq 2 ] || usage
  base_arg="$1"
  work_arg="$2"
fi

if ! [[ "$rounds" =~ ^[1-9][0-9]*$ ]]; then
  echo "::error::--rounds must be a positive integer, got '$rounds'" >&2
  exit 2
fi
if [ -n "$filter" ] && [[ "$filter" == -* ]]; then
  echo "::error::--filter must not start with '-', got '$filter'" >&2
  exit 2
fi
if [ "$control" != "true" ] && [ "$control" != "false" ]; then
  echo "::error::AB_CONTROL must be 'true' or 'false', got '$control'" >&2
  exit 2
fi
if [ "$disasm" != "true" ] && [ "$disasm" != "false" ]; then
  echo "::error::AB_DISASM must be 'true' or 'false', got '$disasm'" >&2
  exit 2
fi

repo_root="$(pwd -P)"
mkdir -p "$work_arg"
work="$(cd "$work_arg" && pwd -P)"
criterion_home="$work/criterion"
base_rev="$(git -C "$repo_root" rev-parse --verify "${base_arg}^{commit}")"
head_rev="$(git -C "$repo_root" rev-parse --verify "HEAD^{commit}")"
if [ "$base_rev" = "$head_rev" ]; then
  self_mode="true"
fi

if [ -d "$criterion_home" ] && [ -n "$(find "$criterion_home" -name 'estimates.json' -print -quit 2>/dev/null || true)" ]; then
  echo "::error::criterion output directory '$criterion_home' already contains estimates; pass a fresh work-dir" >&2
  exit 1
fi
if [ -e "$work/base" ] || [ -e "$work/head" ]; then
  echo "::error::worktree path under '$work' already exists; pass a fresh work-dir" >&2
  exit 1
fi

host_triple="$(rustc -vV | awk '/^host:/ && !found {print $2; found=1}')"
if [ -z "$host_triple" ]; then
  echo "::error::failed to determine rustc host triple" >&2
  exit 1
fi
triple_upper="$(printf '%s' "$host_triple" | tr '[:lower:]-' '[:upper:]_')"
triple_var="CARGO_TARGET_${triple_upper}_RUSTFLAGS"

scoped_flags="${extra_target_flags}"
case " $scoped_flags " in
  *"symbol-mangling-version="*) ;;
  *) scoped_flags="${scoped_flags:+$scoped_flags }-C symbol-mangling-version=v0" ;;
esac
if [ "$disasm" = "true" ] && is_windows_host; then
  case " $scoped_flags " in
    *"-MAP"*) ;;
    *) scoped_flags="${scoped_flags:+$scoped_flags }-C link-arg=-MAP" ;;
  esac
fi

mkdir -p "$work" "$criterion_home"

base_tree="$work/base"
head_tree="$work/head"
base_wt_created=0
head_wt_created=0

cleanup() {
  if [ "$base_wt_created" -eq 1 ] && [ -e "$base_tree" ]; then
    git -C "$repo_root" worktree remove --force "$base_tree" >/dev/null 2>&1 || true
  fi
  if [ "$head_wt_created" -eq 1 ] && [ -e "$head_tree" ]; then
    git -C "$repo_root" worktree remove --force "$head_tree" >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

git -C "$repo_root" worktree add --detach "$base_tree" "$base_rev" >/dev/null
base_wt_created=1

if [ -z "$(git -C "$repo_root" status --porcelain)" ]; then
  git -C "$repo_root" worktree add --detach "$head_tree" "$head_rev" >/dev/null
  head_wt_created=1
else
  head_tree="$repo_root"
fi

is_excluded_bench() {
  local name="$1" ex
  for ex in $exclude_benches; do
    if [ "$name" = "$ex" ]; then
      return 0
    fi
  done
  return 1
}

discover_benches() {
  local tree="$1" out_file="$2" map_file="$3" meta_json="$work/meta-$(basename "$tree").json"
  cargo metadata --no-deps --format-version 1 --manifest-path "$tree/Cargo.toml" >"$meta_json"
  : >"$out_file"
  : >"$map_file"
  local owner b
  while IFS=$'\t' read -r owner b; do
    [ -n "$b" ] || continue
    if [ -n "$explicit_benches" ]; then
      local wanted found=0
      for wanted in $explicit_benches; do
        if [ "$b" = "$wanted" ]; then
          found=1
          break
        fi
      done
      [ "$found" -eq 1 ] || continue
    else
      if is_excluded_bench "$b"; then
        continue
      fi
    fi
    printf '%s\t%s\n' "$owner" "$b" >>"$map_file"
    printf '%s\n' "$b" >>"$out_file"
  done < <(cargo_json "$meta_json" bench_pkgs "$pkg" | LC_ALL=C sort -u)
  LC_ALL=C sort -u "$out_file" -o "$out_file"
}

discover_benches "$base_tree" "$work/benches-base" "$work/bench-map-base"
discover_benches "$head_tree" "$work/benches-head" "$work/bench-map-head"

common=()
while IFS= read -r line; do
  [ -n "$line" ] && common+=("$line")
done < <(LC_ALL=C comm -12 "$work/benches-base" "$work/benches-head")

head_benches=()
while IFS= read -r line; do
  [ -n "$line" ] && head_benches+=("$line")
done <"$work/benches-head"

only_base=()
while IFS= read -r line; do
  [ -n "$line" ] && only_base+=("$line")
done < <(LC_ALL=C comm -23 "$work/benches-base" "$work/benches-head")

only_head=()
while IFS= read -r line; do
  [ -n "$line" ] && only_head+=("$line")
done < <(LC_ALL=C comm -13 "$work/benches-base" "$work/benches-head")

if [ "${#only_base[@]}" -gt 0 ]; then
  echo "ab_bench: only base declares, so not compared: ${only_base[*]}"
fi
if [ "${#only_head[@]}" -gt 0 ]; then
  echo "ab_bench: only head declares: ${only_head[*]}"
fi
if [ "${#head_benches[@]}" -eq 0 ]; then
  echo "::error::head declares no Criterion bench targets" >&2
  exit 1
fi

# Resolve one shared Cargo.lock from head so both sides build identical dependency versions.
if [ -r "$repo_root/Cargo.lock" ] && [ "$head_tree" != "$repo_root" ]; then
  cp "$repo_root/Cargo.lock" "$head_tree/Cargo.lock"
elif [ ! -r "$head_tree/Cargo.lock" ]; then
  (cd "$head_tree" && cargo generate-lockfile --quiet)
fi
(cd "$head_tree" && cargo metadata --format-version 1 --filter-platform "$host_triple" >/dev/null)

mode="ab"
fallback_reason=""
if [ "${#common[@]}" -eq 0 ]; then
  mode="head-only"
  control="false"
  fallback_reason="base ${base_rev} lacks any Criterion bench target declared by head (${head_benches[*]})"
  echo "::notice::${fallback_reason}; running head-only baseline"
else
  if [ "$control" = "true" ]; then
    mode="ab-control"
  fi
  cp "$head_tree/Cargo.lock" "$base_tree/Cargo.lock"
  (cd "$base_tree" && cargo metadata --format-version 1 --filter-platform "$host_triple" >/dev/null)
fi

build_side() {
  local side_name="$1" tree="$2" target_dir="$3"
  shift 3
  local map_file="$work/bench-map-${side_name}"

  local side_flags="$scoped_flags"
  local remap_src="$tree"
  if is_windows_host && command -v cygpath >/dev/null 2>&1; then
    remap_src="$(cygpath -w "$tree")"
  fi
  case "$remap_src" in
    *" "*) ;;
    *) side_flags="${side_flags:+$side_flags }--remap-path-prefix=${remap_src}=/src" ;;
  esac

  # Group selected benches by owning package so workspace members build cleanly with `-p <pkg>`.
  local owners=() owner b matched
  while IFS=$'\t' read -r owner b; do
    [ -n "$owner" ] || continue
    matched=0
    local wanted
    for wanted in "$@"; do
      if [ "$b" = "$wanted" ]; then
        matched=1
        break
      fi
    done
    [ "$matched" -eq 1 ] || continue
    local seen=0 existing
    for existing in "${owners[@]+"${owners[@]}"}"; do
      if [ "$existing" = "$owner" ]; then
        seen=1
        break
      fi
    done
    if [ "$seen" -eq 0 ]; then
      owners+=("$owner")
    fi
  done <"$map_file"

  if [ "${#owners[@]}" -eq 0 ]; then
    echo "::error::failed to resolve owning package(s) for ${side_name} benches: $*" >&2
    exit 1
  fi

  : >"$work/build-${side_name}.jsonl"
  : >"$work/build-${side_name}.log"

  for owner in "${owners[@]}"; do
    local cmd=(cargo bench --locked -p "$owner" --target "$host_triple")
    if [ -n "$cargo_features" ]; then
      # Word-split intentionally so callers may pass e.g. `--all-features` or `--features foo`.
      # shellcheck disable=SC2206
      cmd+=($cargo_features)
    fi
    local pkg_benches=0
    while IFS=$'\t' read -r row_owner b; do
      [ "$row_owner" = "$owner" ] || continue
      for wanted in "$@"; do
        if [ "$b" = "$wanted" ]; then
          cmd+=(--bench "$b")
          pkg_benches=$((pkg_benches + 1))
          break
        fi
      done
    done <"$map_file"
    [ "$pkg_benches" -gt 0 ] || continue
    cmd+=(--no-run --message-format=json-render-diagnostics)

    local status=0
    (
      cd "$tree"
      env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS \
        "${triple_var}=${side_flags}" \
        CARGO_TARGET_DIR="$target_dir" \
        CARGO_INCREMENTAL=0 \
        "${cmd[@]}"
    ) >>"$work/build-${side_name}.jsonl" 2>>"$work/build-${side_name}.log" || status=$?
    if [ "$status" -ne 0 ]; then
      cat "$work/build-${side_name}.log"
      exit "$status"
    fi
  done
  cat "$work/build-${side_name}.log"
}

lookup_exe() {
  local side_name="$1" bench_name="$2" bin
  bin="$(cargo_json "$work/build-${side_name}.jsonl" exe "$bench_name" | tail -n 1)"
  if [ -z "$bin" ]; then
    echo "::error::missing built executable for ${side_name}/${bench_name}" >&2
    exit 1
  fi
  bin="$(normalize_exe_path "$bin")"
  if [ ! -f "$bin" ]; then
    echo "::error::executable path '$bin' for ${side_name}/${bench_name} does not exist" >&2
    exit 1
  fi
  printf '%s\n' "$bin"
}

record_timed_side() {
  local side_name="$1" tree="$2"
  shift 2
  local ext="" b bin
  if is_windows_host; then ext=".exe"; fi
  for b in "$@"; do
    bin="$(timed_collect "$work/build-${side_name}.jsonl" "$tree" "$b" "$work/timed/${side_name}")"
    printf '%s\t%s\t%s\n' "$side_name" "$b" "$bin" >>"$work/timed/paths.txt"
    printf '%s  %s/%s%s\n' "$(sha256_of "$work/timed/${side_name}/$b$ext")" "$side_name" "$b" "$ext" \
      >>"$work/timed/sha256.txt"
  done
}

run_criterion_exe() {
  local bench_name="$1" exe="$2" baseline="$3"
  local bench_home="$criterion_home/$bench_name"
  mkdir -p "$bench_home"
  local args=(--bench)
  if [ -n "$filter" ]; then
    args+=("$filter")
  fi
  # shellcheck disable=SC2206
  args+=($criterion_args_str --save-baseline "$baseline")
  MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*' CRITERION_HOME="$bench_home" "$exe" "${args[@]}"
}

echo "ab_bench: mode=${mode} self=${self_mode} control=${control} disasm=${disasm} rounds=${rounds}"
echo "ab_bench: base=${base_rev} head=${head_rev} triple=${host_triple}"
echo "ab_bench: ${triple_var}=${scoped_flags} filter=${filter:-<all>}"

if [ "$disasm" = "true" ]; then
  mkdir -p "$work/timed"
  : >"$work/timed/paths.txt"
  : >"$work/timed/sha256.txt"
fi

if [ "$mode" = "head-only" ]; then
  echo "::group::build head benches (head-only)"
  build_side head "$head_tree" "$work/target-head" "${head_benches[@]}"
  if [ "$disasm" = "true" ]; then
    record_timed_side head "$head_tree" "${head_benches[@]}"
  fi
  echo "::endgroup::"

  for bench in "${head_benches[@]}"; do
    head_exe="$(lookup_exe head "$bench")"
    for round in $(seq 1 "$rounds"); do
      echo "::group::${bench} head round ${round}/${rounds}"
      run_criterion_exe "$bench" "$head_exe" "head_r${round}"
      echo "::endgroup::"
    done
  done
else
  echo "::group::build both sides"
  build_side base "$base_tree" "$work/target-base" "${common[@]}"
  build_side head "$head_tree" "$work/target-head" "${common[@]}"
  if [ "$disasm" = "true" ]; then
    record_timed_side base "$base_tree" "${common[@]}"
    record_timed_side head "$head_tree" "${common[@]}"
  fi
  echo "::endgroup::"

  bench_idx=0
  for bench in "${common[@]}"; do
    base_exe="$(lookup_exe base "$bench")"
    head_exe="$(lookup_exe head "$bench")"
    for round in $(seq 1 "$rounds"); do
      if [ "$control" = "true" ]; then
        # base -> head1 -> head2 in fresh processes so A/A captures same-job noise beside A/B.
        echo "::group::${bench} round ${round}/${rounds} (base -> head1 -> head2)"
        run_criterion_exe "$bench" "$base_exe" "base_r${round}"
        run_criterion_exe "$bench" "$head_exe" "head1_r${round}"
        run_criterion_exe "$bench" "$head_exe" "head2_r${round}"
        echo "::endgroup::"
      else
        if [ $(((bench_idx + round) % 2)) -eq 1 ]; then
          order=(base head)
        else
          order=(head base)
        fi
        for side in "${order[@]}"; do
          echo "::group::${bench} ${side} round ${round}/${rounds}"
          if [ "$side" = "base" ]; then
            run_criterion_exe "$bench" "$base_exe" "base_r${round}"
          else
            run_criterion_exe "$bench" "$head_exe" "head_r${round}"
          fi
          echo "::endgroup::"
        done
      fi
    done
    bench_idx=$((bench_idx + 1))
  done
fi

if [ "$disasm" = "true" ]; then
  echo "::group::verify timed binaries and capture disassembly"
  if ! rustup component add llvm-tools >/dev/null 2>&1; then
    echo "::warning::llvm-tools is unavailable for this host; disassembly will be skipped"
  fi
  capture_disasm "$work/timed/paths.txt" "$work/timed"
  cat "$work/timed/sha256.txt"
  cat "$work/timed/verified.txt"
  echo "::endgroup::"
fi

# Emit ab-meta.json without requiring Python on runners that only have jq.
write_meta_json() {
  local out_path="$work/ab-meta.json" py=""
  if command -v jq >/dev/null 2>&1; then
    local common_json only_base_json only_head_json
    common_json="$(printf '%s\n' "${common[@]+"${common[@]}"}" | jq -Rsc 'split("\n") | map(select(length > 0))')"
    only_base_json="$(printf '%s\n' "${only_base[@]+"${only_base[@]}"}" | jq -Rsc 'split("\n") | map(select(length > 0))')"
    only_head_json="$(printf '%s\n' "${only_head[@]+"${only_head[@]}"}" | jq -Rsc 'split("\n") | map(select(length > 0))')"
    jq -n \
      --arg mode "$mode" \
      --argjson self_mode "$self_mode" \
      --argjson control "$control" \
      --argjson disasm "$disasm" \
      --arg base_rev "$base_rev" \
      --arg head_rev "$head_rev" \
      --arg host_triple "$host_triple" \
      --arg rustflags_var "$triple_var" \
      --arg rustflags "$scoped_flags" \
      --argjson rounds "$rounds" \
      --arg filter "$filter" \
      --arg fallback_reason "$fallback_reason" \
      --argjson common "$common_json" \
      --argjson only_base "$only_base_json" \
      --argjson only_head "$only_head_json" \
      '{
        mode: $mode,
        self_mode: $self_mode,
        control: $control,
        disasm: $disasm,
        base_rev: $base_rev,
        head_rev: $head_rev,
        host_triple: $host_triple,
        rustflags_var: $rustflags_var,
        rustflags: $rustflags,
        rounds: $rounds,
        filter: $filter,
        fallback_reason: $fallback_reason,
        common: $common,
        only_base: $only_base,
        only_head: $only_head
      }' >"$out_path"
  elif py="$(detect_python)"; then
    "$py" -B - "$out_path" \
      "$mode" "$self_mode" "$control" "$disasm" "$base_rev" "$head_rev" \
      "$host_triple" "$triple_var" "$scoped_flags" "$rounds" "$filter" "$fallback_reason" \
      "$work/benches-base" "$work/benches-head" <<'PY'
import json, sys

(
    out_path, mode, self_mode, control, disasm, base_rev, head_rev,
    host_triple, rustflags_var, rustflags, rounds, user_filter,
    fallback_reason, base_file, head_file,
) = sys.argv[1:]

def read_lines(path):
    with open(path, encoding="utf-8") as handle:
        return [line.strip() for line in handle if line.strip()]

base_set = set(read_lines(base_file))
head_set = set(read_lines(head_file))
payload = {
    "mode": mode,
    "self_mode": self_mode == "true",
    "control": control == "true",
    "disasm": disasm == "true",
    "base_rev": base_rev,
    "head_rev": head_rev,
    "host_triple": host_triple,
    "rustflags_var": rustflags_var,
    "rustflags": rustflags,
    "rounds": int(rounds),
    "filter": user_filter,
    "fallback_reason": fallback_reason,
    "common": sorted(base_set & head_set),
    "only_base": sorted(base_set - head_set),
    "only_head": sorted(head_set - base_set),
}
with open(out_path, "w", encoding="utf-8") as handle:
    json.dump(payload, handle, indent=2)
    handle.write("\n")
PY
  else
    echo "::error::neither jq nor Python 3.9+ available to write ab-meta.json" >&2
    exit 1
  fi
}

write_meta_json
echo "$mode" >"$work/mode.txt"
