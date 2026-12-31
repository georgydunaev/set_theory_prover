#!/usr/bin/env bash
# set_theory_prover/tools/build_tutorials.sh -- build docs/explain/tutorials/{nbgt,base,mktd1_proofs,mktd1,mktd2,mktd3,obt,compiler}_tutorial.pdf
# and mktd1_reader_sheet.pdf.
#
#   bash tools/build_tutorials.sh            # run the examples, then typeset the PDFs
#   bash tools/build_tutorials.sh --no-run   # typeset only, with the outputs captured last time
#
# [WHY] Define, then generate: the command outputs printed in the
# tutorials are not typed by hand. This script runs each example command and writes its output
# (and exit code) to docs/explain/tutorials/out_*.tex, which the tutorials \input. A tutorial therefore
# shows what the tools print at build time, and a wrong example shows up as a wrong output.
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
T="${REPO}/docs/explain/tutorials"

# capture NAME COMMAND...: run COMMAND in the repository, keep its output as a listing
capture() {
  local name="$1"; shift
  local raw rc
  raw="$(cd "${REPO}" && "$@" 2>&1)"; rc=$?
  {
    echo '\begin{lstlisting}[style=output]'
    # ASCII only (pdflatex listings): strip colour codes, transliterate the rest
    printf '%s\n' "${raw}" | sed 's/\x1b\[[0-9;]*m//g' | python3 -c '
import sys, unicodedata
rep = {"✓": "ok", "✗": "x", "→": "->", "—": "--", "–": "-", "⊢": "|-", "⟶": "->", "⟷": "<->", "∀": "all ",
       "∃": "ex ", "∧": "&", "∨": "|", "¬": "~", "∈": "in", "∉": "notin", "⊥": "False", "↔": "<->",
       "ε": "eps", "ω": "omega", "∅": "empty", "⊆": "c=", "∩": "^", "∁": "compl ", "⋃": "Union ",
       "×": "x", "⟨": "<", "⟩": ">"}
for line in sys.stdin:
    line = "".join(rep.get(c, c) for c in line)
    line = unicodedata.normalize("NFKD", line).encode("ascii", "replace").decode()
    print(line.rstrip()[:96])' | head -n 30
    echo "(exit code ${rc})"
    echo '\end{lstlisting}'
  } > "${T}/out_${name}.tex"
  echo "captured ${name}: exit ${rc}"
}

if [ "${1:-}" != --no-run ]; then
  capture mktd3_pass ./obelisk compile examples/tutorial/mktd3_first_steps.mktd3
  capture mktd2_pass ./obelisk compile --strict examples/tutorial/mktd3_first_steps.mktd3
  capture mktd2_records grep -E "thm_(natws_induction|d01|natw_induction|small_identity_by_large):" docs/generated/MKTD2_STRICT_REPORT.txt
  capture mktd3_fail ./obelisk compile examples/tutorial/mktd3_wrong_proof.mktd3
  capture obt_pass ./obelisk compile examples/tutorial/obt_first_steps.obt
  capture obt_fail ./obelisk compile examples/tutorial/obt_wrong_proof.obt
  capture obt_generated ./obelisk obt examples/tutorial/mktd3_first_steps.mktd3 -o build/first_steps.obt
  capture program_hello ./obelisk run examples/obt/hello.obt
  capture program_calculator bash -c "printf '12 + 30\\n6 * 8\\n\\n' | ./obelisk run examples/obt/calculator.obt"
  capture program_value ./obelisk extract examples/tutorial/obt_first_program.obt letter
  capture program_first bash -c "echo 'Hello, reader' | ./obelisk run examples/tutorial/obt_first_program.obt"
  capture program_wrong bash -o pipefail -c "./obelisk compile examples/tutorial/obt_wrong_program.obt 2>&1 | grep capitals"
  # [WHY] The first check after a change of program/ saves a heap and prints its progress, so run it once before.
  (cd "${REPO}" && bash tools/mktd1_check.sh examples/tutorial/mktd1_first_steps.ML) >/dev/null 2>&1
  capture mktd1_pass bash tools/mktd1_check.sh examples/tutorial/mktd1_first_steps.ML
  capture mktd1_proofs_pass ./obelisk check examples/tutorial/mktd1_first_proofs.mktd1
  capture mktd1_proofs_fail ./obelisk check examples/tutorial/mktd1_wrong_step.mktd1
  capture mktd1_session bash -c './obelisk session < examples/tutorial/mktd1_session_steps.txt'
  capture mktd1_fail bash tools/mktd1_check.sh examples/tutorial/mktd1_wrong_proof.ML
  for s in nbgt base; do
    capture ${s}_session bash -o pipefail -c "cd program && timeout 100 poly -q --use ../examples/tutorial/${s}_first_steps.ML </dev/null | sed -n '/^=====BEGIN/,/^=====END/p' | sed '1d;\$d'"
  done
fi

status=0
for m in nbgt_tutorial base_tutorial mktd1_proofs_tutorial mktd1_tutorial mktd2_tutorial mktd3_tutorial obt_tutorial compiler_tutorial; do
  (cd "${T}" && for pass in 1 2 3 4; do
     timeout 100 pdflatex -interaction=nonstopmode -halt-on-error "${m}.tex" > "${m}.build.log" 2>&1 || exit 1
     [ "${pass}" != 1 ] || BIBINPUTS="${REPO}/docs/reference:" timeout 100 bibtex "${m}" > "${m}.build.log" 2>&1 || exit 1
   done) && echo "built docs/explain/tutorials/${m}.pdf ($(pdfinfo "${T}/${m}.pdf" 2>/dev/null | sed -n 's/^Pages: *//p') pages)" \
        || { echo "FAILED ${m}: see docs/explain/tutorials/${m}.build.log"; status=1; }
  rm -f "${T}/${m}.aux" "${T}/${m}.out" "${T}/${m}.toc" "${T}/${m}.bbl" "${T}/${m}.blg"
done
# the sheet cites nothing, so it needs no bibtex
(cd "${T}" && timeout 100 pdflatex -interaction=nonstopmode -halt-on-error mktd1_reader_sheet.tex > mktd1_reader_sheet.build.log 2>&1) \
  && echo "built docs/explain/tutorials/mktd1_reader_sheet.pdf ($(pdfinfo "${T}/mktd1_reader_sheet.pdf" 2>/dev/null | sed -n 's/^Pages: *//p') page)" \
  || { echo "FAILED mktd1_reader_sheet: see docs/explain/tutorials/mktd1_reader_sheet.build.log"; status=1; }
rm -f "${T}/mktd1_reader_sheet.aux" "${T}/mktd1_reader_sheet.out"
exit "${status}"
