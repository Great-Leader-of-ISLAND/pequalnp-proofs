#!/usr/bin/env bash
set -euo pipefail
assets="$PWD/source/research"
project="$PWD/project"
guard="$project/.github/scripts/outside-guard.mjs"
checker="$project/tools/check-lean.mjs"

ms() { perl -MTime::HiRes=clock_gettime,CLOCK_MONOTONIC -e 'printf "%d\n", 1000 * clock_gettime(CLOCK_MONOTONIC)'; }
utc() { date -u +%FT%T.%3NZ; }
hash_file() { sha256sum "$1" | cut -c1-64; }

diagnostics() {
  local log="$1"
  if [[ -s "$log" ]]; then
    printf 'CHECKER_DIAGNOSTICS_BEGIN\n'
    grep -EA7 'error:|REJECTED|CHECKER FAULT|CHECKER MEMORY|unexpected token' "$log" | head -70 | cut -c1-800 || true
    tail -25 "$log" | cut -c1-800
    printf 'CHECKER_DIAGNOSTICS_END\n'
  fi
}

case_body() {
  local label="$1" flavor="$2" prev="$3" id="$4" number="$5" ctl="$6" start="$7"
  local stem="L_meta_${number}" file="lean/PEqualNP/Outside/L_meta_${number}.lean" row="$assets/rows/$id.json"
  local src="$assets/$flavor/$stem.lean" dst="$project/$file" build="$project/lean/.lake/build"
  local olean="$build/lib/lean/PEqualNP/Outside/$stem.olean" source_hash previous_hash artifact removed=0
  local guard_start guard_end checker_start checker_end remaining code=0
  source_hash=$(hash_file "$src")
  if [[ "$prev" == absent ]]; then
    test ! -e "$dst" && test ! -L "$dst" || return 1
    previous_hash=absent
  else
    test -f "$dst" && test ! -L "$dst" || return 1
    previous_hash=$(hash_file "$assets/$prev/$stem.lean")
    test "$(hash_file "$dst")" = "$previous_hash"
    test "$previous_hash" != "$source_hash"
  fi
  test -d "$build"
  # A same-name target can have .trace, .olean, .olean.private, .ilean, .c, and build sidecars.
  # Only files of this exact Outside module in the fresh worker's project build directory are removed.
  find "$build" -path "*/PEqualNP/Outside/$stem.*" \( -type f -o -type l \) -print0 > "$ctl/prior.artifacts"
  while IFS= read -r -d '' artifact; do
    rm -- "$artifact"
    removed=$((removed + 1))
  done < "$ctl/prior.artifacts"
  test -z "$(find "$build" -path "*/PEqualNP/Outside/$stem.*" -print -quit)"
  if [[ "$prev" != absent ]]; then test "$removed" -gt 0; fi
  printf 'TARGET_RESET sample=%s previous_sha=%s removed=%s preexisting_olean=0\n' "$label" "$previous_hash" "$removed"
  guard_start=$(ms)
  node "$guard" gap "$row" "$id" "$file" "$ctl" check
  node "$guard" imports "$src" "$ctl/imports.json" "$file" check
  node "$guard" closure "$project" "$ctl/imports.json" "$file" "$ctl" check
  test "$(cat "$ctl/checker.kind")" = check
  test ! -s "$ctl/outside-imports.txt"
  install -m 0644 "$src" "$dst.incoming"
  mv -fT -- "$dst.incoming" "$dst"
  test "$(hash_file "$dst")" = "$source_hash"
  test ! -e "$olean" && test ! -L "$olean" || return 1
  guard_end=$(ms)
  printf 'GUARDS_COMPLETE sample=%s utc=%s row_sha=%s statement_sha=%s source_sha=%s guard_install_ms=%d\n' \
    "$label" "$(utc)" "$(hash_file "$row")" "$(hash_file "$ctl/statement.txt")" "$source_hash" "$((guard_end - guard_start))"
  checker_start=$(ms)
  remaining=$((170 - (checker_start - start + 999) / 1000))
  test "$remaining" -gt 0
  (
    cd "$project"
    sudo systemd-run --scope --quiet --collect -p MemoryMax=12700M -p RuntimeMaxSec=175s setpriv \
      --reuid="$(id -u)" --regid="$(id -g)" --clear-groups \
      env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS=3 \
      /usr/bin/time -f 'CHECKER_TIMING seconds=%e peak_kib=%M' timeout -k 3 "$remaining" \
      node tools/check-lean.mjs "$file" "$ctl/statement.txt" check
  ) > "$ctl/checker.log" 2>&1 || code=$?
  checker_end=$(ms)
  grep -E '^checker stage:|^CHECKER_TIMING|^ACCEPTED|^REJECTED|^CHECKER (FAULT|MEMORY)' "$ctl/checker.log" | tail -18 | cut -c1-750 || true
  printf 'CHECKER_END sample=%s exit=%s elapsed_ms=%d utc=%s\n' "$label" "$code" "$((checker_end - checker_start))" "$(utc)"
  if [[ "$code" != 0 ]]; then
    if grep -q '^REJECTED (does-not-compile)' "$ctl/checker.log"; then
      (cd "$project/lean" && sudo systemd-run --scope --quiet --collect -p MemoryMax=12700M -p RuntimeMaxSec=30s setpriv \
        --reuid="$(id -u)" --regid="$(id -g)" --clear-groups env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS=3 \
        timeout -k 3 25 lake env lean "PEqualNP/Outside/$stem.lean") >"$ctl/lean-diagnostic.log" 2>&1 || true
      printf 'DIAGNOSTIC_ONLY sample=%s\n' "$label"
      head -40 "$ctl/lean-diagnostic.log" | cut -c1-600
    fi
    return "$code"
  fi
  grep -Fq 'checker stage: verifier reading the built file' "$ctl/checker.log"
  grep -Fq "ACCEPTED (check): PEqualNP.Outside.$stem;" "$ctl/checker.log"
  # Bind the checker’s own compiled-module readback manifest to the installed source.
  sed -n 's/^MANIFEST //p' "$ctl/checker.log" | jq -es --arg m "PEqualNP.Outside.$stem" --arg h "$source_hash" \
    'length == 1 and ([.[0].rests_on[] | select(.module == $m) | .sha256] == [$h])' >/dev/null
  test -s "$olean" && test ! -L "$olean" || return 1
  test "$(hash_file "$dst")" = "$source_hash"
  printf 'ORIGINAL_ACCEPTED sample=%s source_sha=%s rebuilt_olean_sha=%s bytes=%s\n' \
    "$label" "$source_hash" "$(hash_file "$olean")" "$(stat -c %s "$olean")"
}

if [[ "${1:-}" == --case ]]; then
  shift
  case_body "$@"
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
mkdir -p "$project/lean/PEqualNP/Outside" "$project/lean/.lake/build"
tmp=$(mktemp -d)
job_start=$(cat "$RUNNER_TEMP/rank-start-ms")
env_ready=$(ms)
printf 'ENV_READY utc=%s setup_ms=%d\n' "$(utc)" "$((env_ready - job_start))"

serial_case() {
  local label="$1" flavor="$2" prev="$3" number="$4" ctl="$tmp/$1"
  local start end code=0
  mkdir "$ctl"
  start=$(ms)
  printf 'CASE_BEGIN sample=%s unit=L-meta-%s utc=%s since_setup_ms=%d\n' "$label" "$number" "$(utc)" "$((start - job_start))"
  timeout --kill-after=4s 175s bash "$assets/measure.sh" --case "$label" "$flavor" "$prev" "L-meta-$number" "$number" "$ctl" "$start" || code=$?
  end=$(ms)
  printf 'CASE_END sample=%s exit=%s utc=%s case_ms=%d since_setup_ms=%d\n' "$label" "$code" "$(utc)" "$((end - start))" "$((end - job_start))"
  if [[ "$code" != 0 ]]; then diagnostics "$ctl/checker.log"; return "$code"; fi
}
serial_case direct_cold candidate absent 131758
serial_case old_t27 baseline absent 131189
serial_case direct_t27 candidate baseline 131189
serial_case old_w5 baseline candidate 131758
serial_case direct_w5 candidate baseline 131758
