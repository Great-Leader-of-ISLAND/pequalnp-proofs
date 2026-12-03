#!/usr/bin/env bash
# Research-only: one pinned checkout, a single runner, three sequential original checks.
set -euo pipefail
assets="$PWD/source/research"
project="$PWD/project"
guard="$project/.github/scripts/outside-guard.mjs"
checker="$project/tools/check-lean.mjs"

run_case() {
  local label="$1" id="$2" name="$3" ctl="$4" start_ms="$5"
  local file="lean/PEqualNP/Outside/$name" source="$assets/$label/$name"
  local sha status remaining verdict=failed
  sha=$(sha256sum "$source" | cut -c1-64)
  test ! -e "$project/$file"
  node "$guard" gap "$assets/$label/row.json" "$id" "$file" "$ctl" check
  node "$guard" imports "$source" "$ctl/imports.json" "$file" check
  node "$guard" closure "$project" "$ctl/imports.json" "$file" "$ctl" check
  test "$(cat "$ctl/checker.kind")" = check
  test ! -s "$ctl/outside-imports.txt"
  cp "$source" "$project/$file"
  test "$(sha256sum "$project/$file" | cut -c1-64)" = "$sha"
  printf 'GUARDS_COMPLETE sample=%s utc=%s source_sha=%s row_sha=%s statement_sha=%s guard_ms=%s\n' \
    "$label" "$(date -u +%FT%T.%3NZ)" "$sha" "$(sha256sum "$assets/$label/row.json" | cut -c1-64)" \
    "$(sha256sum "$ctl/statement.txt" | cut -c1-64)" "$(( $(date -u +%s%3N) - start_ms ))"
  # Keep the checker and its descendants under a second deadline within the outer whole-case limit.
  remaining=$(( 170 - ( $(date -u +%s%3N) - start_ms + 999 ) / 1000 ))
  test "$remaining" -gt 0
  status=0
  (
    cd "$project"
    sudo systemd-run --scope --quiet --collect -p MemoryMax=12700M -p RuntimeMaxSec=175s setpriv \
      --reuid="$(id -u)" --regid="$(id -g)" --clear-groups \
      env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS=3 \
      /usr/bin/time -f 'CHECKER_TIMING seconds=%e peak_kib=%M' timeout -k 3 "$remaining" \
      node tools/check-lean.mjs "$file" "$ctl/statement.txt" check
  ) >"$ctl/checker.log" 2>&1 || status=$?
  grep -E 'checker stage:|^CHECKER_TIMING|^ACCEPTED|^REJECTED|CHECKER FAULT|error:' "$ctl/checker.log" | tail -24 | cut -c1-700 || true
  if [[ "$status" == 0 ]] && grep -q '^ACCEPTED (check):' "$ctl/checker.log"; then
    verdict=accepted
  fi
  printf 'ORIGINAL_VERDICT sample=%s checker_exit=%s verdict=%s utc=%s\n' "$label" "$status" "$verdict" "$(date -u +%FT%T.%3NZ)"
  [[ "$verdict" == accepted ]]
}

if [[ "${1:-}" == '--case' ]]; then
  shift
  run_case "$@"
  exit
fi

printf '%s  %s\n' f17e30df06d1fd650c8807a98b5509d922d8a4dff58d998b8fd9657cad3a5ed3 "$guard" \
  353334396ecc2c5ca2dca07f00d26b771834c2a686490dbe87b55072f5c02b1d "$checker" | sha256sum -c -
(cd "$assets" && sha256sum -c manifest.sha256)
test "$(git -C "$project" rev-parse HEAD)" = 7e49158f75430c02205d2c404b18227560ebc4fb
git -C "$project" remote remove origin
git -C "$project" config --unset extensions.partialclone || true
test -z "$(git -C "$project" remote)"
test -z "$(git -C "$project" config --get extensions.partialclone || true)"
mkdir -p "$project/lean/PEqualNP/Outside"
tempdata=$(mktemp -d)
setup_start=$(cat "$RUNNER_TEMP/burst-start-ms")
setup_end=$(date -u +%s%3N)
printf 'ENV_READY utc=%s setup_ms=%s\n' "$(date -u +%FT%T.%3NZ)" "$((setup_end - setup_start))"
serial_case() {
  local label="$1" unit="$2" name="$3" ctl="$tempdata/$1"
  local start_ms end_ms code=0
  mkdir "$ctl"
  start_ms=$(date -u +%s%3N)
  printf 'CASE_BEGIN label=%s unit=%s utc=%s since_setup_ms=%s row_sha=%s source_sha=%s\n' \
    "$label" "$unit" "$(date -u +%FT%T.%3NZ)" "$((start_ms - setup_start))" \
    "$(sha256sum "$assets/$label/row.json" | cut -c1-64)" "$(sha256sum "$assets/$label/$name" | cut -c1-64)"
  timeout --kill-after=4s 175s bash "$assets/measure.sh" --case "$label" "$unit" "$name" "$ctl" "$start_ms" || code=$?
  end_ms=$(date -u +%s%3N)
  printf 'CASE_END label=%s unit=%s exit=%s utc=%s case_ms=%s since_job_setup_ms=%s\n' \
    "$label" "$unit" "$code" "$(date -u +%FT%T.%3NZ)" "$((end_ms - start_ms))" "$((end_ms - setup_start))"
  # If an earlier case fails or times out, the following pair no longer represents the intended warm sequence.
  return "$code"
}
serial_case cold-upper L-meta-131758 L_meta_131758.lean
serial_case warm-lower-1 L-meta-131765 L_meta_131765.lean
serial_case warm-lower-2 L-meta-131759 L_meta_131759.lean
