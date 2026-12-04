#!/usr/bin/env bash
# Research runner only. Never invokes a submission, dispatch, or local installation.
set -euo pipefail

digest() {
  if command -v sha256sum >/dev/null; then
    sha256sum -- "$1" | cut -d ' ' -f 1
  else
    shasum -a 256 -- "$1" | cut -d ' ' -f 1
  fi
}

verify_manifest() {
  local script=$1 key=$2 pin=$3 manifest=$4 elan=$5 lake=$6
  local node_bin=${VERIFIER_NODE:-node}
  [[ "$pin" =~ ^[a-f0-9]{64}$ && -f "$manifest" && ! -L "$manifest" ]] || return 1
  [[ "$(digest "$manifest")" == "$pin" ]] || return 1
  "$node_bin" "$script" verify "$key" "$manifest" "$elan" "$lake"
}

if [[ "${1:-}" == verify-manifest ]]; then
  shift
  [[ "$#" == 6 ]]
  verify_manifest "$@"
  exit
fi

# The operational modes write only on the dedicated disposable Linux research branch.
[[ "${RUNNER_OS:-}" == Linux &&
   "${GITHUB_REF:-}" == refs/heads/co-lab-prepared-base-r51-20261204 &&
   "${GITHUB_REPOSITORY:-}" == Great-Leader-of-ISLAND/pequalnp-proofs ]]
[[ "$PWD" == /opt/pnp && "${W:-}" == /opt/pnp && "${ELAN_HOME:-}" == /opt/pnp/elan ]]
readonly PROJECT="$W/base"
readonly LEAN="$PROJECT/lean"
readonly LAKE="$LEAN/.lake" MANIFEST="$W/pnp-base.manifest"
readonly PLAN="$W/source/research/lab-plan.json" REF=/opt/pnp-prepared-r51-ref
readonly SCRIPT="$PROJECT/.github/scripts/base-verify.mjs"
readonly BASE_VERIFY_SHA=7fdeb2235735d6f9e029bae0d82ef8611905dc6e6159d791ec92186db9d89b45
readonly AUTHORITY_SHA=489d74eb4b9da56eb139d5c3881cb0e122ffd5c351f9911be1d5ff7619b310df

log_phase() {
  printf 'LAB_PHASE %s %s\n' "$1" "$(date -u +%FT%T.%3NZ)"
}

clean_roots() {
  local p
  for p in "$ELAN_HOME" "$LAKE" "$MANIFEST"; do
    [[ ! -e "$p" && ! -L "$p" ]] || return 1
  done
}

check_reference() {
  [[ "$(stat -c '%U %a' "$REF")" == 'root 755' ]]
  (cd "$REF" && sha256sum -c --quiet --strict references.sha256)
}

toolchain_bin() {
  local lake tc
  lake=$(cd "$LEAN" && "$ELAN_HOME/bin/elan" which lake) || return 1
  tc=$(dirname "$(readlink -f "$lake")")
  [[ "$tc" == "$ELAN_HOME"/toolchains/*/bin && -x "$tc/lake" && -x "$tc/lean" ]] || return 1
  printf '%s\n' "$tc"
}

key_phase() {
  local key mode
  clean_roots
  [[ "$(digest "$SCRIPT")" == "$BASE_VERIFY_SHA" ]]
  [[ "$(digest "$PROJECT/.github/workflows/authoritative.yml")" == "$AUTHORITY_SHA" ]]
  node "$SCRIPT" key "$PROJECT" > "$RUNNER_TEMP/lab-key.txt"
  key=$(tail -n 1 "$RUNNER_TEMP/lab-key.txt")
  [[ "$key" =~ ^pnp-base-v1-[a-f0-9]{64}$ ]]
  printf 'base_key=%s\ncache_key=pnp-r51-%s\n' "$key" "$key" >> "$GITHUB_OUTPUT"

  mode=$(jq -er '.mode' "$PLAN")
  if [[ "$mode" == cache ]]; then
    [[ ! -e "$REF" && ! -L "$REF" ]]
    sudo install -d -o root -g root -m 0755 "$REF"
    sudo install -o root -g root -m 0555 "$(readlink -f "$(command -v node)")" "$REF/node"
    sudo install -o root -g root -m 0555 "$(readlink -f "$(command -v bash)")" "$REF/bash"
    sudo install -o root -g root -m 0444 "$SCRIPT" "$REF/base-verify.mjs"
    sudo install -o root -g root -m 0444 "$0" "$REF/lab-cache.sh"
    jq -er '.cache_manifest_sha256 | select(test("^[a-f0-9]{64}$"))' "$PLAN" > "$RUNNER_TEMP/lab-pin"
    sudo install -o root -g root -m 0444 "$RUNNER_TEMP/lab-pin" "$REF/pin"
    printf '%s\n' "$key" > "$RUNNER_TEMP/lab-base-key"
    sudo install -o root -g root -m 0444 "$RUNNER_TEMP/lab-base-key" "$REF/key"
    "$REF/node" "$REF/base-verify.mjs" snapshot "$RUNNER_TEMP/lab-before" "$W" "$ELAN_HOME" "$LAKE" "$MANIFEST"
    sudo install -o root -g root -m 0444 "$RUNNER_TEMP/lab-before" "$REF/before"
    (cd "$REF" && sha256sum node bash base-verify.mjs lab-cache.sh pin key before) > "$RUNNER_TEMP/lab-references"
    sudo install -o root -g root -m 0444 "$RUNNER_TEMP/lab-references" "$REF/references.sha256"
    local file
    for file in node bash base-verify.mjs lab-cache.sh pin key before references.sha256; do
      [[ ! -w "$REF/$file" ]]
    done
    [[ ! -w "$REF" ]]
    check_reference
    log_phase cache_restore_start
  fi
}

reuse_phase() {
  local key pin tc ready=false
  check_reference
  "$REF/node" "$REF/base-verify.mjs" snapshot "$RUNNER_TEMP/lab-after" "$W" "$ELAN_HOME" "$LAKE" "$MANIFEST"
  # Scope damage is fatal even on a miss. There is no cold run in a tainted workspace.
  cmp -s "$REF/before" "$RUNNER_TEMP/lab-after" || {
    echo 'LAB FAULT: cache wrote outside the allowed roots' >&2
    return 1
  }
  key=$(cat "$REF/key")
  pin=$(cat "$REF/pin")
  if [[ "${LAB_CACHE_HIT:-}" == true ]] &&
     VERIFIER_NODE="$REF/node" verify_manifest "$REF/base-verify.mjs" "$key" "$pin" "$MANIFEST" "$ELAN_HOME" "$LAKE" &&
     "$REF/node" "$REF/base-verify.mjs" project-only "$LEAN" &&
     [[ ! -e "$LAKE/check.lock" && ! -L "$LAKE/check.lock" ]] &&
     tc=$(toolchain_bin) &&
     (cd "$LEAN" && PATH="$tc:$PATH" LAKE_ARTIFACT_CACHE=false GIT_TERMINAL_PROMPT=0 \
        timeout 45 "$tc/lake" build --no-build checklemma +Mathlib +PEqualNP.Defs); then
    rm -f -- "$MANIFEST"
    ready=true
  else
    rm -rf -- "$ELAN_HOME" "$LAKE" "$MANIFEST"
  fi
  printf 'ready=%s\n' "$ready" >> "$GITHUB_OUTPUT"
  printf 'LAB_CACHE ready=%s requested_hit=%s\n' "$ready" "${LAB_CACHE_HIT:-unknown}"
  log_phase cache_checked
}

seed_phase() {
  local tc key="$1" pin
  [[ "$key" =~ ^pnp-base-v1-[a-f0-9]{64}$ ]]
  [[ ! -e "$PROJECT/lean/PEqualNP/Outside" && ! -L "$PROJECT/lean/PEqualNP/Outside" ]]
  tc=$(toolchain_bin)
  (
    cd "$LEAN"
    export PATH="$tc:$PATH" PEQUALNP_REAL_LAKE="$tc/lake" PEQUALNP_HOME="$RUNNER_TEMP/lab-queue"
    export LAKE_ARTIFACT_CACHE=false
    ../tools/bin/lake build checklemma +Mathlib +PEqualNP.Defs
    [[ ! -e PEqualNP/Outside && ! -L PEqualNP/Outside ]]
    node "$SCRIPT" project-only "$PWD"
    [[ ! -e .lake/check.lock && ! -L .lake/check.lock ]]
    "$tc/lake" build --no-build checklemma +Mathlib +PEqualNP.Defs
  )
  chmod -R a+rX,go-w "$ELAN_HOME" "$LAKE"
  node "$SCRIPT" manifest "$key" "$MANIFEST" "$ELAN_HOME" "$LAKE"
  node "$SCRIPT" verify "$key" "$MANIFEST" "$ELAN_HOME" "$LAKE"
  pin=$(digest "$MANIFEST")
  printf 'LAB_SEED key=%s manifest_sha256=%s upstream=%s\n' \
    "$key" "$pin" "$(git -C "$PROJECT" rev-parse HEAD)"
  du -sh "$ELAN_HOME" "$LAKE" "$MANIFEST"
  bytes=$(du -sb "$ELAN_HOME" "$LAKE" "$MANIFEST" | awk '{ sum += $1 } END { printf "%.0f", sum }')
  entries=$(wc -l < "$MANIFEST")
  printf 'LAB_STORAGE raw_bytes=%s manifest_lines=%s\n' "$bytes" "$entries"
  test "$bytes" -le 12000000000
  test "$entries" -le 180000
  packed=$(tar -C "$W" -cf - "${ELAN_HOME#"$W/"}" "${LAKE#"$W/"}" "${MANIFEST#"$W/"}" | zstd -q -1 -T0 -c | wc -c)
  printf 'LAB_STORAGE packed_probe_bytes=%s\n' "$packed"
  test "$packed" -le 3600000000
}

case "${1:-}" in
  key) key_phase ;;
  reuse) reuse_phase ;;
  seal-seed) seed_phase "$2" ;;
  toolchain-bin) toolchain_bin ;;
  *) exit 2 ;;
esac

