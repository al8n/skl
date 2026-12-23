#!/usr/bin/env bash
# Helper library for inspecting Cargo JSON messages, hashing/verifying timed bench binaries,
# and capturing `llvm-nm` / `llvm-objdump` disassembly across Linux, macOS, and Windows.
#
# Source from bash (`source ci/bench/cargo_artifacts.sh`), or execute directly with `--selftest`.
#
# Functions:
#   detect_python                      print usable Python 3.9+ executable (`python3` or `python`)
#   is_windows_host                    return 0 on Windows / MSYS / Cygwin hosts
#   cargo_json FILE MODE [ARG]         query Cargo JSON lines (`exe`, `pid`, `cfgs`) or
#                                      `cargo metadata` JSON (`benches [PKG]`)
#   sha256_of FILE                     print bare lowercase SHA-256 hex digest
#   timed_collect JSONL ROOT NAME OUT  copy bench executable (+ .pdb/.map) into OUT, print original path
#   llvm_tools_dir                     locate rustup's `llvm-objdump` / `llvm-nm` directory
#   capture_disasm PATHS_FILE OUT_DIR  verify post-run SHA-256 and emit `.nm.gz` / `.dis.gz`

is_windows_host() {
  if [ "${RUNNER_OS:-}" = "Windows" ]; then
    return 0
  fi
  case "$(uname -s 2>/dev/null || true)" in
    MINGW* | MSYS* | CYGWIN*) return 0 ;;
    *) return 1 ;;
  esac
}

detect_python() {
  local py
  for py in python3 python; do
    if command -v "$py" >/dev/null 2>&1 \
      && "$py" -B -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 9) else 1)' >/dev/null 2>&1; then
      printf '%s\n' "$py"
      return 0
    fi
  done
  return 1
}

_cj_jq_exe='fromjson? | select(.reason == "compiler-artifact" and .target.name == $name and any(.target.kind[]; . == "bench") and .executable != null) | .executable'
_cj_jq_pid='fromjson? | select(.reason == "compiler-artifact" and .target.name == $name and any(.target.kind[]; . == "bench")) | .package_id'
_cj_jq_cfgs='[split("\n")[] | fromjson?] as $m | ($m | map(select(.reason == "compiler-artifact" and .target.name == $name and any(.target.kind[]; . == "bench"))) | (first | .package_id)) as $pid | $m[] | select(.reason == "build-script-executed" and .package_id == $pid) | "msg", (.cfgs[]? | "cfg:" + .)'
_cj_jq_benches='.packages[] | select($pkg == "" or .name == $pkg) | .targets[] | select((.kind | index("bench")) != null) | .name'
_cj_jq_bench_pkgs='.packages[] | select($pkg == "" or .name == $pkg) | .name as $p | .targets[] | select((.kind | index("bench")) != null) | "\($p)\t\(.name)"'

_cj_py_query() {
  local py="$1" file="$2" mode="$3" arg="${4:-}"
  "$py" -B - "$file" "$mode" "$arg" <<'PY'
import json
import sys

path, mode, arg = sys.argv[1], sys.argv[2], sys.argv[3]

if mode in ("benches", "bench_pkgs"):
    with open(path, encoding="utf-8", errors="replace") as handle:
        meta = json.load(handle)
    for pkg in meta.get("packages") or []:
        if arg and pkg.get("name") != arg:
            continue
        for target in pkg.get("targets") or []:
            if "bench" in (target.get("kind") or []):
                if mode == "bench_pkgs":
                    print(f"{pkg['name']}\t{target['name']}")
                else:
                    print(target["name"])
    sys.exit(0)

def messages():
    with open(path, encoding="utf-8", errors="replace") as handle:
        for line in handle:
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if isinstance(msg, dict):
                yield msg

def bench_artifacts(name):
    for msg in messages():
        target = msg.get("target") or {}
        if (
            msg.get("reason") == "compiler-artifact"
            and target.get("name") == name
            and "bench" in (target.get("kind") or [])
        ):
            yield msg

if mode == "exe":
    for msg in bench_artifacts(arg):
        if msg.get("executable"):
            print(msg["executable"])
elif mode == "pid":
    for msg in bench_artifacts(arg):
        print(msg.get("package_id", ""))
elif mode == "cfgs":
    owners = [msg.get("package_id") for msg in bench_artifacts(arg)]
    if owners:
        for msg in messages():
            if msg.get("reason") == "build-script-executed" and msg.get("package_id") == owners[0]:
                print("msg")
                for cfg in msg.get("cfgs") or []:
                    print("cfg:" + cfg)
else:
    sys.stderr.write(f"cargo_json: unknown mode {mode}\n")
    sys.exit(2)
PY
}

cargo_json() {
  local file=$1 mode=$2 arg="${3:-}" out="" py=""
  if command -v jq >/dev/null 2>&1; then
    case "$mode" in
      exe) out=$(jq -rR --arg name "$arg" "$_cj_jq_exe" "$file") || return $? ;;
      pid) out=$(jq -rR --arg name "$arg" "$_cj_jq_pid" "$file") || return $? ;;
      cfgs) out=$(jq -rRs --arg name "$arg" "$_cj_jq_cfgs" "$file") || return $? ;;
      benches) out=$(jq -r --arg pkg "$arg" "$_cj_jq_benches" "$file") || return $? ;;
      bench_pkgs) out=$(jq -r --arg pkg "$arg" "$_cj_jq_bench_pkgs" "$file") || return $? ;;
      *)
        echo "cargo_json: unknown mode $mode" >&2
        return 2
        ;;
    esac
  elif py=$(detect_python); then
    out=$(_cj_py_query "$py" "$file" "$mode" "$arg") || return $?
  else
    echo "cargo_json: neither jq nor Python 3.9+ is available" >&2
    return 1
  fi
  out=${out//$'\r'/}
  if [ -n "$out" ]; then
    printf '%s\n' "$out"
  fi
}

sha256_of() {
  local target=$1 py=""
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$target" | awk '{print tolower($1)}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$target" | awk '{print tolower($1)}'
  elif py=$(detect_python); then
    "$py" -B - "$target" <<'PY'
import hashlib, sys
h = hashlib.sha256()
with open(sys.argv[1], "rb") as handle:
    for chunk in iter(lambda: handle.read(65536), b""):
        h.update(chunk)
print(h.hexdigest())
PY
  else
    echo "sha256_of: no SHA-256 tool available" >&2
    return 1
  fi
}

normalize_exe_path() {
  local p=$1
  if is_windows_host && command -v cygpath >/dev/null 2>&1; then
    cygpath -u "$p"
  else
    printf '%s\n' "$p"
  fi
}

timed_collect() {
  local jsonl=$1 root=$2 name=$3 out=$4 bin stem dir ext="" f
  bin=$(cargo_json "$jsonl" exe "$name" | tail -n 1) || return $?
  if [ -z "$bin" ]; then
    return 3
  fi
  bin=$(normalize_exe_path "$bin")
  if is_windows_host; then
    ext=".exe"
  fi
  case "$bin" in
    /*) ;;
    *) bin="$root/$bin" ;;
  esac
  if [ ! -f "$bin" ]; then
    echo "timed_collect: cargo named $bin for $name, which is not a file" >&2
    return 1
  fi
  mkdir -p "$out"
  cp "$bin" "$out/$name$ext"
  stem=${bin%.exe}
  dir=$(dirname "$bin")
  for f in "$stem.pdb" "$dir/$name"*.pdb; do
    if [ -f "$f" ]; then
      cp "$f" "$out/$name.pdb"
      break
    fi
  done
  for f in "$stem.map" "$dir/$name"*.map "$root/$(basename "$stem").map" "./$(basename "$stem").map"; do
    if [ -f "$f" ]; then
      cp "$f" "$out/$name.map"
      break
    fi
  done
  printf '%s\n' "$bin"
}

llvm_tools_dir() {
  local sysroot host tools ext="" found
  sysroot=$(rustc --print sysroot)
  if is_windows_host; then
    sysroot=$(normalize_exe_path "$sysroot")
    ext=".exe"
  fi
  host=$(rustc -vV | sed -n 's/^host: //p')
  tools="$sysroot/lib/rustlib/$host/bin"
  if [ ! -f "$tools/llvm-objdump$ext" ]; then
    found=$(find "$sysroot/lib/rustlib" -name "llvm-objdump$ext" -type f 2>/dev/null | tail -n 1 || true)
    if [ -n "$found" ]; then
      tools=$(dirname "$found")
    fi
  fi
  printf '%s\n' "$tools"
}

capture_disasm() {
  local paths_file=$1 timed_dir=$2 ext="" tools="" failed=0 side b bin copy was now
  if [ ! -s "$paths_file" ]; then
    echo "capture_disasm: no timed binary recorded in $paths_file" >&2
    return 1
  fi
  if is_windows_host; then
    ext=".exe"
  fi
  tools=$(llvm_tools_dir || true)
  : >"$timed_dir/verified.txt"
  while IFS=$'\t' read -r side b bin; do
    [ -n "$side" ] || continue
    copy="$timed_dir/$side/$b$ext"
    was=$(sha256_of "$copy")
    now=$(sha256_of "$bin")
    if [ "$was" = "$now" ]; then
      printf 'same     %s/%s %s\n' "$side" "$b" "$was" >>"$timed_dir/verified.txt"
    else
      printf 'CHANGED  %s/%s was %s now %s\n' "$side" "$b" "$was" "$now" >>"$timed_dir/verified.txt"
      echo "::error::timed binary $side/$b changed after pre-run copy (was $was, now $now)" >&2
      failed=1
    fi
    if [ -n "$tools" ] && [ -f "$tools/llvm-objdump$ext" ] && [ -f "$tools/llvm-nm$ext" ]; then
      if ! "$tools/llvm-nm$ext" -C "$copy" </dev/null | gzip -9 >"$timed_dir/$side/$b.nm.gz"; then
        echo "::warning::llvm-nm failed on $side/$b" >&2
      fi
      if ! "$tools/llvm-objdump$ext" -d --demangle "$copy" </dev/null | gzip -9 >"$timed_dir/$side/$b.dis.gz"; then
        echo "::warning::llvm-objdump failed on $side/$b" >&2
      fi
    else
      echo "llvm-tools missing under ${tools:-<unknown>}; no disassembly for $side/$b" \
        >>"$timed_dir/disasm-skipped.txt"
    fi
  done <"$paths_file"
  return "$failed"
}

_cargo_artifacts_selftest() {
  local dir fake_bin got hash1 hash2
  dir=$(mktemp -d)
  # shellcheck disable=SC2064
  trap "rm -rf \"$dir\"" EXIT

  fake_bin="$dir/foo-bin"
  printf 'synthetic-bench-binary\n' >"$fake_bin"

  cat >"$dir/build.jsonl" <<EOF
not-json-warning-line
{"reason":"build-script-executed","package_id":"path+file:///repo#0.0.0","cfgs":["has_avx2","custom_cfg"]}
{"reason":"compiler-artifact","package_id":"path+file:///repo#0.0.0","target":{"name":"foo","kind":["bench"]},"executable":"$fake_bin"}
{"reason":"compiler-artifact","package_id":"path+file:///repo#0.0.0","target":{"name":"lib","kind":["lib"]},"executable":null}
EOF

  cat >"$dir/meta.json" <<'EOF'
{"packages":[{"name":"template-rs","targets":[{"name":"template_rs","kind":["lib"]},{"name":"foo","kind":["bench"]},{"name":"icount","kind":["bench"]}]}]}
EOF

  got=$(cargo_json "$dir/build.jsonl" exe foo)
  [ "$got" = "$fake_bin" ] || { echo "selftest: exe mismatch: '$got'" >&2; return 1; }

  got=$(cargo_json "$dir/build.jsonl" pid foo)
  [ "$got" = "path+file:///repo#0.0.0" ] || { echo "selftest: pid mismatch: '$got'" >&2; return 1; }

  got=$(cargo_json "$dir/build.jsonl" cfgs foo | tr '\n' ' ')
  [ "$got" = "msg cfg:has_avx2 cfg:custom_cfg " ] || { echo "selftest: cfgs mismatch: '$got'" >&2; return 1; }

  got=$(cargo_json "$dir/meta.json" benches template-rs | sort | tr '\n' ' ')
  [ "$got" = "foo icount " ] || { echo "selftest: benches mismatch: '$got'" >&2; return 1; }

  got=$(cargo_json "$dir/meta.json" bench_pkgs "" | sort | tr '\n' ';')
  [ "$got" = $'template-rs\tfoo;template-rs\ticount;' ] || { echo "selftest: bench_pkgs mismatch: '$got'" >&2; return 1; }

  printf 'synthetic-map\n' >"$dir/foo-bin.map"
  hash1=$(sha256_of "$fake_bin")
  [ "${#hash1}" -eq 64 ] || { echo "selftest: bad sha256 length: '$hash1'" >&2; return 1; }

  got=$(timed_collect "$dir/build.jsonl" "$dir" foo "$dir/out")
  [ "$got" = "$fake_bin" ] || { echo "selftest: timed_collect mismatch: '$got'" >&2; return 1; }
  [ -f "$dir/out/foo.map" ] || { echo "selftest: timed_collect did not collect .map from root" >&2; return 1; }
  local ext=""
  if is_windows_host; then ext=".exe"; fi
  hash2=$(sha256_of "$dir/out/foo$ext")
  [ "$hash1" = "$hash2" ] || { echo "selftest: copied binary hash mismatch" >&2; return 1; }

  echo "selftest: cargo_artifacts.sh ok"
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  set -euo pipefail
  if [ "${1:-}" = "--selftest" ]; then
    _cargo_artifacts_selftest
  else
    echo "usage: source ci/bench/cargo_artifacts.sh | bash ci/bench/cargo_artifacts.sh --selftest" >&2
    exit 2
  fi
fi
