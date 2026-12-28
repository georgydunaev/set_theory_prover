#!/usr/bin/env bash
# Build the papers on the syntaxes (docs/reference/syntaxes/*_syntax.tex: the terms of a system; *_file_syntax.tex:
# a source format, with its grammar from grammars/*.peg), derivation
# rules (docs/reference/rules/*_rules.tex; and the axioms of ZFCT, zfct_axioms.tex), semantic models (docs/reference/models/*_model.tex) and categorical
# semantics notes (docs/reference/models/*_categorical_semantics.tex) of ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, ISABELLE and Metamath (MKTDS has no note on categorical semantics).
# With --papers: the papers docs/explain/papers/<part>/*.tex instead.
#   --publish  copy the PDFs to ../obeliskproofassistant.github.io/{syntaxes,rules,models,catmodels}/
#              and remove the retired ../obeliskproofassistant.github.io/articles/ copies (the PDF lane,
#              tools/publish_pdfs_detached.sh, commits these directories)
#   --lean     also build the Lean development aid formal/lean (fails on any warning or `sorry`);
#              Lean is expected at ~/.local/opt/lean-4.36.0-linux, ~/.elan/bin or on PATH.
#   --rocq     also build the Rocq development aid formal/rocq with coqc.
#   With --lean or --rocq, formal/gen_typetheory.py --check first compares the generated
#   TypeTheory model with the constructors of program/mktd1/pedestal/typetheory.ML.
#   --papers   build the papers docs/explain/papers/<part>/*.tex and nothing else (every file with a \documentclass; new papers
#              need no registration here). A paper that fails does not stop the others: the exit
#              code is 3 and --publish still publishes the rest, with a generated papers/index.html.
# Usage: bash tools/build_models.sh [--papers] [--publish] [--lean] [--rocq]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_HOME="${LEAN_HOME:-$HOME/.local/opt/lean-4.36.0-linux}"
[ -x "$LEAN_HOME/bin/lake" ] && export PATH="$LEAN_HOME/bin:$PATH"
[ -x "$HOME/.elan/bin/lake" ] && export PATH="$HOME/.elan/bin:$PATH"

PUBLISH=0; LEAN=0; ROCQ=0; PAPERS=0
for a in "$@"; do case "$a" in --publish) PUBLISH=1;; --lean) LEAN=1;; --rocq) ROCQ=1;; --papers) PAPERS=1;; *) echo "unknown option $a"; exit 2;; esac; done

if [ "$LEAN" = 1 ] || [ "$ROCQ" = 1 ]; then
echo "== formal/gen_typetheory.py --check"
python3 "$ROOT/formal/gen_typetheory.py" --check
fi

if [ "$ROCQ" = 1 ]; then
echo "== Rocq: formal/rocq"
(cd "$ROOT/formal/rocq" && timeout 300 coqc TypeTheory.v && rm -f .*.aux *.glob *.vo *.vok *.vos)
echo "Rocq build completed"
fi

if [ "$LEAN" = 1 ]; then
echo "== Lean: formal/lean"
cd "$ROOT/formal/lean"
out="$(timeout 300 lake build 2>&1)" || { echo "$out"; exit 1; }
if echo "$out" | grep -qE "declaration uses 'sorry'|declaration uses \`sorry\`|^warning"; then
  echo "$out" | grep -E "sorry|^warning"; echo "FAIL: warnings or sorry in Lean build"; exit 1
fi
echo "$out" | tail -1
fi

# [WHY] The stamp "describes the code at commit X, date D" is generated here, never typed into
# the .tex files, so it cannot go stale. The .tex files read it as \modelcommit and \modeldate.
COMMIT="$(git -C "$ROOT" rev-parse --short HEAD)"
CDATE="$(git -C "$ROOT" log -1 --format=%cs HEAD)"
if [ -n "$(git -C "$ROOT" status --porcelain -- docs/reference/references.bib docs/reference/syntaxes docs/reference/rules docs/reference/models docs/explain/papers program)" ]; then COMMIT="$COMMIT+"; fi

# The sources that the documents cite: docs/reference/references.bib.
export BIBINPUTS="$ROOT/docs/reference:${BIBINPUTS:-}"
# One document: the first pass collects the citations for BibTeX, the other three settle the list and the numbers.
build_pdf() {
  local pass
  for pass in 1 2 3 4; do
    timeout 100 pdflatex -interaction=nonstopmode -halt-on-error -jobname="$1" \
      "\\def\\modelcommit{$COMMIT}\\def\\modeldate{$CDATE}\\input{$1.tex}" >/dev/null || return 1
    [ "$pass" != 1 ] || timeout 100 bibtex "$1" >>"$1.log" || return 1
  done
}
build_dir() {
  local dir="$1" m; shift
  echo "== LaTeX: $dir"
  cd "$ROOT/$dir"
  for m in "$@"; do
    build_pdf "$m" || { tail -30 "$m.log"; exit 1; }
    echo "built $dir/$m.pdf"
  done
  rm -f ./*.aux ./*.log ./*.out ./*.bbl ./*.blg
}

# A paper is docs/explain/papers/<part>/<name>.tex (the parts: tools/site_sections.py); common.tex and the
# other shared files stay in docs/explain/papers, which TEXINPUTS adds to the search path.
build_papers() {
  local dir m failed=""
  export TEXINPUTS="$ROOT/docs/explain/papers:${TEXINPUTS:-}"
  for dir in "$ROOT"/docs/explain/papers/*/; do
    cd "$dir"; dir="docs/explain/papers/$(basename "$dir")"
    echo "== LaTeX: $dir"
    for m in $(grep -ls '^\\documentclass' ./*.tex | sed 's|^\./||; s|\.tex$||' | sort); do
      rm -f "$m.pdf"
      if build_pdf "$m"; then echo "built $dir/$m.pdf"
      else echo "FAILED $dir/$m.tex"; tail -25 "$m.log"; rm -f "$m.pdf"; failed="$failed $dir/$m"; fi
    done
    rm -f ./*.aux ./*.log ./*.out ./*.toc ./*.bbl ./*.blg
  done
  python3 "$ROOT/tools/math_entries.py" --check "$ROOT/docs/explain/papers" || true   # a report, never a gate
  if [ "$PUBLISH" = 1 ]; then
    python3 "$ROOT/tools/papers_index.py" "$ROOT/docs/explain/papers" "$ROOT/../obeliskproofassistant.github.io/papers"
    python3 "$ROOT/tools/math_entries.py" "$ROOT/docs/explain/papers" "$ROOT/../obeliskproofassistant.github.io"
  fi
  [ -z "$failed" ] || { echo "papers that failed:$failed"; return 3; }
}
if [ "$PAPERS" = 1 ]; then
  rc=0; build_papers || rc=$?
  exit "$rc"
fi

build_dir docs/reference/syntaxes nbgt_syntax mktds_syntax base_syntax mktd1_syntax mktd2_syntax mktd3_syntax zfct_syntax rocq_syntax lean3_syntax lean4_syntax isabelle_syntax \
  metamath_syntax \
  obt_file_syntax mktd1_file_syntax mktd2_file_syntax mktd3_file_syntax nbgt_file_syntax mktds_file_syntax zfct_file_syntax
build_dir docs/reference/rules nbgt_rules mktds_rules base_rules mktd1_rules mktd2_rules mktd3_rules zfct_axioms rocq_rules lean3_rules lean4_rules hott_rules dihott_rules antt_rules hiobtt_rules cuagda_rules simplextt_rules \
  isabelle_rules \
  metamath_rules
build_dir docs/reference/models nbgt_model mktds_model base_model mktd1_model mktd2_model mktd3_model zfct_model rocq_model lean3_model lean4_model isabelle_model \
  metamath_model metamath_categorical_semantics \
  categorical_definitions nbgt_categorical_semantics base_categorical_semantics mktd1_categorical_semantics mktd2_categorical_semantics mktd3_categorical_semantics zfct_categorical_semantics rocq_categorical_semantics lean3_categorical_semantics lean4_categorical_semantics \
  isabelle_categorical_semantics

if [ "$PUBLISH" = 1 ]; then
  SITE="$ROOT/../obeliskproofassistant.github.io"
  mkdir -p "$SITE/syntaxes" "$SITE/rules" "$SITE/models" "$SITE/catmodels"
  cp "$ROOT"/docs/reference/syntaxes/mktd{1,2,3}_syntax.pdf "$ROOT"/docs/reference/syntaxes/{nbgt,mktds,base,zfct,rocq,lean3,lean4,isabelle,metamath}_syntax.pdf \
    "$ROOT"/docs/reference/syntaxes/{obt,mktd1,mktd2,mktd3,nbgt,mktds,zfct}_file_syntax.pdf "$SITE/syntaxes/"
  cp "$ROOT"/docs/reference/rules/mktd{1,2,3}_rules.pdf "$ROOT"/docs/reference/rules/{nbgt,mktds,base,rocq,lean3,lean4,hott,dihott,antt,hiobtt,cuagda,simplextt,isabelle,metamath}_rules.pdf \
    "$ROOT"/docs/reference/rules/zfct_axioms.pdf "$SITE/rules/"
  cp "$ROOT"/docs/reference/models/mktd{1,2,3}_model.pdf "$ROOT"/docs/reference/models/{nbgt,mktds,base,zfct,rocq,lean3,lean4,isabelle,metamath}_model.pdf "$SITE/models/"
  cp "$ROOT"/docs/reference/models/mktd{1,2,3}_categorical_semantics.pdf \
    "$ROOT"/docs/reference/models/{nbgt,base,zfct,rocq,lean3,lean4,isabelle,metamath}_categorical_semantics.pdf "$ROOT"/docs/reference/models/categorical_definitions.pdf "$SITE/catmodels/"
  rm -f "$SITE"/articles/mktd{1,2,3}_model.pdf
  rmdir "$SITE/articles" 2>/dev/null || true
  # [WHY] #31: the index pages may link the articles on MKTDS only when their PDFs are there. When the patch is on the site, it
  # no longer applies and nothing happens; delete it then, with this step and its mention in docs/want/plans/CLOUD_HANDOVER.md.
  SITE_PATCH="$ROOT/docs/want/plans/mktds_articles_site.patch"
  if [ -f "$SITE_PATCH" ] && git -C "$SITE" apply --check "$SITE_PATCH" 2>/dev/null; then git -C "$SITE" apply "$SITE_PATCH"; fi
  echo "copied PDFs to $SITE/{syntaxes,rules,models,catmodels}"
fi
