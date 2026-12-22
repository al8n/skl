#!/usr/bin/env bash
# Resolve the base commit SHA for same-runner A/B and Callgrind comparisons.
#
# Usage: ci/bench/resolve_base_rev.sh [base-input] [base-ref]
#
# - When `base-input` is `--self` or `HEAD`, resolves `HEAD^{commit}`.
# - When `base-input` is non-empty, validates it is a safe revision token and resolves:
#   1. `<input>^{commit}` locally, else
#   2. `refs/remotes/origin/<input>^{commit}`, else
#   3. fetches `<input>` from `origin` (`--no-tags`) and resolves `FETCH_HEAD^{commit}`.
# - When `base-input` is empty, ensures `refs/remotes/origin/<base-ref>` exists
#   (default `main`) and returns `git merge-base HEAD refs/remotes/origin/<base-ref>`.
set -euo pipefail

base_input="${1:-}"
base_ref="${2:-main}"

if [ "$base_input" = "--self" ] || [ "$base_input" = "HEAD" ]; then
  git rev-parse --verify "HEAD^{commit}"
  exit 0
fi

if [ -n "$base_input" ]; then
  case "$base_input" in
    -* | *[!A-Za-z0-9._/@^~{}+-]*)
      echo "::error::invalid base revision token: '$base_input'" >&2
      exit 2
      ;;
  esac

  if git rev-parse --verify --quiet "${base_input}^{commit}" >/dev/null 2>&1; then
    git rev-parse --verify "${base_input}^{commit}"
  elif git rev-parse --verify --quiet "refs/remotes/origin/${base_input}^{commit}" >/dev/null 2>&1; then
    git rev-parse --verify "refs/remotes/origin/${base_input}^{commit}"
  else
    fetch_spec="${base_input#origin/}"
    case "$fetch_spec" in
      '' | -* | +*)
        echo "::error::invalid fetch refspec derived from base revision: '$base_input'" >&2
        exit 2
        ;;
    esac
    git fetch --no-tags origin -- "$fetch_spec" >&2
    git rev-parse --verify "FETCH_HEAD^{commit}"
  fi
else
  case "$base_ref" in
    '' | -* | +* | *[!A-Za-z0-9._/@^~{}+-]*)
      echo "::error::invalid base branch ref: '$base_ref'" >&2
      exit 2
      ;;
  esac

  if ! git rev-parse --verify --quiet "refs/remotes/origin/${base_ref}^{commit}" >/dev/null 2>&1; then
    git fetch --no-tags origin -- "refs/heads/${base_ref}:refs/remotes/origin/${base_ref}" >&2
  fi
  git merge-base HEAD "refs/remotes/origin/${base_ref}"
fi
