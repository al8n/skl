#!/usr/bin/env bash
# Resolve the base commit SHA for A/B benchmark and Callgrind comparisons.
#
# Usage: ci/resolve_base_rev.sh [base-input] [base-ref]
#
# - When `base-input` is non-empty, resolves:
#   1. an existing local commit expression (`<input>^{commit}`), else
#   2. an existing remote-tracking ref (`origin/<input>^{commit}`), else
#   3. fetches `<input>` from `origin` and resolves `FETCH_HEAD^{commit}`.
# - When `base-input` is empty, ensures `origin/<base-ref>` exists (default
#   `main`) and returns `git merge-base HEAD origin/<base-ref>`.
set -euo pipefail

base_input="${1:-}"
base_ref="${2:-main}"

if [ -n "$base_input" ]; then
  if git rev-parse --verify --quiet "${base_input}^{commit}" >/dev/null 2>&1; then
    git rev-parse --verify "${base_input}^{commit}"
  elif git rev-parse --verify --quiet "origin/${base_input}^{commit}" >/dev/null 2>&1; then
    git rev-parse --verify "origin/${base_input}^{commit}"
  else
    git fetch --no-tags origin "$base_input" >&2
    git rev-parse --verify "FETCH_HEAD^{commit}"
  fi
else
  if ! git rev-parse --verify --quiet "origin/${base_ref}^{commit}" >/dev/null 2>&1; then
    git fetch --no-tags origin "${base_ref}:refs/remotes/origin/${base_ref}" >&2
  fi
  git merge-base HEAD "origin/${base_ref}"
fi
