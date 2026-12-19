#!/usr/bin/env bash
# Build the proof and audit its dependencies. Challenge is a separate statement.
set -euo pipefail
cd "$(dirname "$0")/.."
sources=(Wilf.lean Wilf)
if [[ -f Solution.lean ]]; then sources+=(Solution.lean); fi
if grep -rnE '\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|ofReduceBool|ofReduceNat)\b' --include='*.lean' "${sources[@]}"; then
  echo "Unexpected proof shortcut found" >&2
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi

lake build
theorems=(
  Wilf.NumSgp.wilf_five_bound
  Wilf.NumSgp.wilf_five
  Wilf.NumSgp.wilf_five_strict
  Wilf.NumSgp.wilf_le_five
  Wilf.wilf_five_plain
)
{
  echo 'import Wilf'
  printf '#print axioms %s\n' "${theorems[@]}"
} > .lake/audit.lean
out="$(lake env lean .lake/audit.lean)" || { echo "$out" >&2; exit 1; }
echo "$out"
for thm in "${theorems[@]}"; do
  grep -Fxq "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$out" ||
    { echo "Unexpected axioms for $thm" >&2; exit 1; }
done
echo "All five axiom checks passed."
