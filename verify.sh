#!/usr/bin/env bash
# Verifies: no sorry/admit/axiom words, clean build, axioms limited to propext/Classical.choice/Quot.sound.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here="$(dirname "$(readlink -f "$0")")"
cd "$here"
if grep -rnwE 'sorry|admit|axiom' --include=*.lean ShimerSmithAssortativeSearch ShimerSmithAssortativeSearch.lean; then
  echo "FAIL: forbidden word found"; exit 1
fi
flock /tmp/lean-build.lock lake build
mods=$(ls ShimerSmithAssortativeSearch/*.lean | sed 's#/#.#g; s#\.lean$##')
tmp="$(mktemp --suffix=.lean)"
trap 'rm -f "$tmp" "$tmp.out"' EXIT
{ echo "import ShimerSmithAssortativeSearch"; echo "open Lean Elab Command in"
  echo "elab \"#audit_all\" : command => do"
  echo "  let env ← getEnv"
  echo "  for (n, _) in env.constants.map₁.toList do"
  echo "    if (\`ShimerSmithAssortativeSearch).isPrefixOf n then"
  echo "      let (_, s) := (CollectAxioms.collect n).run env |>.run {}"
  echo "      for a in s.axioms do"
  echo "        unless a == \`propext || a == \`Classical.choice || a == \`Quot.sound do"
  echo "          logError m!\"{n} uses {a}\""
  echo "#audit_all"
} > "$tmp"
lake env lean "$tmp" > "$tmp.out" 2>&1 || true
if [ -s "$tmp.out" ]; then cat "$tmp.out"; echo "FAIL: axiom audit"; exit 1; fi
echo "OK: verify passed (no sorry/admit/axiom; axioms ⊆ {propext, Classical.choice, Quot.sound})"
