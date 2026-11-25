#!/usr/bin/env bash
# Build the ideal models of MKTD1 and MKTD2:
#   1. the Lean 4 formalisation formal/lean (lake build; fails on any error or `sorry`),
#   2. the two LaTeX articles docs/models/mktd{1,2}_model.tex,
#   3. copy the PDFs to ../obeliskproofassistant.github.io/articles/ (with --publish).
# Lean is expected at ~/.local/opt/lean-4.36.0-linux (official release archive) or on PATH.
# Usage: bash tools/build_models.sh [--publish]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_HOME="${LEAN_HOME:-$HOME/.local/opt/lean-4.36.0-linux}"
[ -x "$LEAN_HOME/bin/lake" ] && export PATH="$LEAN_HOME/bin:$PATH"

echo "== Lean: formal/lean"
cd "$ROOT/formal/lean"
out="$(timeout 300 lake build 2>&1)" || { echo "$out"; exit 1; }
if echo "$out" | grep -qE "declaration uses 'sorry'|declaration uses \`sorry\`|^warning"; then
  echo "$out" | grep -E "sorry|^warning"; echo "FAIL: warnings or sorry in Lean build"; exit 1
fi
echo "$out" | tail -1

echo "== LaTeX: docs/models"
cd "$ROOT/docs/models"
for m in mktd1_model mktd2_model; do
  for _ in 1 2; do
    timeout 100 pdflatex -interaction=nonstopmode -halt-on-error "$m.tex" >/dev/null \
      || { tail -30 "$m.log"; exit 1; }
  done
  echo "built $m.pdf"
done
rm -f ./*.aux ./*.log ./*.out

if [ "${1:-}" = "--publish" ]; then
  SITE="$ROOT/../obeliskproofassistant.github.io/articles"
  cp mktd1_model.pdf mktd2_model.pdf "$SITE/"
  echo "copied PDFs to $SITE"
fi
