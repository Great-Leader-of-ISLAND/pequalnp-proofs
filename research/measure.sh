#!/usr/bin/env bash
# Isolated, sequential research comparison. All inputs are frozen and the repository is disposable.
set -euo pipefail
assets="$PWD/source/research"
project="$PWD/project"
tmpdata="$(mktemp -d)"
guard="$project/.github/scripts/outside-guard.mjs"
printf '%s  %s\n' f17e30df06d1fd650c8807a98b5509d922d8a4dff58d998b8fd9657cad3a5ed3 "$guard" | sha256sum -c -
(cd "$assets" && sha256sum -c manifest.sha256)
git -C "$project" remote remove origin
git -C "$project" config --unset extensions.partialclone || true
test -z "$(git -C "$project" remote)"
test -z "$(git -C "$project" config --get extensions.partialclone || true)"
mkdir -p "$project/lean/PEqualNP/Outside"
failed=0

run_case() {
  local sample="$1" pass="$2" id="$3" filename="$4"
  local folder="$assets/$sample" ctl="$tmpdata/$sample-$pass"
  local file="lean/PEqualNP/Outside/$filename" code=0
  if ! (mkdir -p "$ctl" &&
        node "$guard" gap "$folder/row.json" "$id" "$file" "$ctl" check &&
        node "$guard" imports "$folder/$filename" "$ctl/imports.json" "$file" check &&
        node "$guard" closure "$project" "$ctl/imports.json" "$file" "$ctl" check &&
        test "$(cat "$ctl/checker.kind")" = check &&
        test ! -s "$ctl/outside-imports.txt" &&
        cp "$folder/$filename" "$project/$file"); then
    failed=1
    return 1
  fi
  (
    cd "$project"
    sudo systemd-run --scope --quiet --collect -p MemoryMax=12700M setpriv \
      --reuid="$(id -u)" --regid="$(id -g)" --clear-groups \
      env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS=3 \
      /usr/bin/time -f 'TIMING seconds=%e peak_kib=%M' timeout -k 15 310 \
      node tools/check-lean.mjs "$file" "$ctl/statement.txt" check
  ) >"$ctl/output.log" 2>&1 || code=$?
  printf 'CASE %s %s sha=%s exit=%s\n' "$sample" "$pass" "$(sha256sum "$project/$file" | cut -c1-64)" "$code"
  grep -E 'checker stage:|^TIMING |ACCEPTED|REJECTED|CHECKER FAULT|error:|error\(' "$ctl/output.log" | tail -16 | cut -c1-700 || true
  if [[ "$code" != 0 ]] || ! grep -Eq '^ACCEPTED \(check\):' "$ctl/output.log"; then
    printf '%s\n' '--- original verdict and Lean diagnostics ---'
    tail -45 "$ctl/output.log" | cut -c1-1000
    if grep -q '^REJECTED (does-not-compile)' "$ctl/output.log"; then
      (
        cd "$project/lean"
        sudo systemd-run --scope --quiet --collect -p MemoryMax=12700M setpriv \
          --reuid="$(id -u)" --regid="$(id -g)" --clear-groups \
          env HOME="$HOME" PATH="$PATH" LEAN_NUM_THREADS=3 \
          timeout -k 5 40 lake env lean "${file#lean/}"
      ) >"$ctl/diagnostics-only.log" 2>&1 || true
      printf '%s\n' '--- diagnostics only, separate from official verdict ---'
      head -80 "$ctl/diagnostics-only.log" | cut -c1-1000
    fi
    printf 'CASE-FAILED %s %s\n' "$sample" "$pass"
    failed=1
    return 1
  fi
}

run_case warm 0 L-meta-131189 L_meta_131189.lean || exit 1
run_case baseline 1 L-meta-129416 V_meta_129416__k12.lean || exit 1
if run_case adapted 1 L-meta-129416 V_meta_129416__k12.lean; then
  run_case baseline 2 L-meta-129416 V_meta_129416__k12.lean || exit 1
  run_case adapted 2 L-meta-129416 V_meta_129416__k12.lean || true
fi
run_case library 1 L-lib-7523 L_lib_7523.lean || true
exit "$failed"
