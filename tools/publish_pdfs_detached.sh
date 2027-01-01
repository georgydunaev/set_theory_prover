#!/usr/bin/env bash
# set_theory_prover/tools/publish_pdfs_detached.sh -- the PDF lane: rebuild and publish the PDFs
# of the site from the latest gitlab/main, detached, without waiting for any test.
#
#   bash tools/publish_pdfs_detached.sh            # start (returns at once)
#   bash tools/publish_pdfs_detached.sh --force    # rebuild all PDFs even if no source changed
#   bash tools/publish_pdfs_detached.sh --outlines # the PDFs of the outlines too (the full site run does this)
#
# Builds, in its own clones under /botworkspace/testing/pdf/ (never edit there):
#   set_theory_prover/docs/reference/{syntaxes,rules,models}/*.tex -> site syntaxes/, rules/, models/, catmodels/ (tools/build_models.sh)
#   set_theory_prover/docs/explain/papers/<part>/*.tex        -> site papers/       (tools/build_models.sh --papers)
#   set_theory_prover/docs/explain/papers/math/*.tex          -> site mathematics/  (tools/math_entries.py: outline, entries, JSON)
#   docs/reference/{formalised,textbooks}.tsv, texts/ -> labels [.mktd3] in papers/ and mathematics/; site texts/
#   texts/, program/mktds/, docs/reference/library_outlines.txt -> the outlines of the libraries (site Analysis/, FunctionalAnalysis/, DifferentialGeometry/, SelectorProofs/)
#   docs/explain/tutorials/{nbgt,base,mktd{1,2,3},obt,compiler}_tutorial.tex -> site tutorials/    (tools/build_tutorials.sh --no-run)
#   theory files that are programs                    -> site compiler/ and the list in about.html (tools/compiler_pages.py)
#   foundations/001_foundations.tex                   -> site foundations.pdf (pdflatex, biber)
#   site <SYSTEM>/<SYSTEM>_outline.html, css/         -> site outlines/<SYSTEM>.pdf (tools/outline_pdfs.py)
#   site <SYSTEM>/<SYSTEM>_outline.html, css/, js/    -> site outlines/<SYSTEM>.html (tools/outline_standalone.py, every run)
# only when its sources changed since the last published build (testing/pdf/stamps), then
# commits and pushes the PDFs to obeliskproofassistant.github.io on gitlab. A file over GitHub's limit of 100 MB is left
# out, its last published version stays, and the run ends with FAIL and its name. The status also names each file over 50 MB.
# Runs: testing/runs/<time>-pdf/{status.txt,log.txt}; progress page testing/progress_pdf.html.
# Started by tools/regen_site_detached.sh on every launch and after it published the pages, so PDFs follow each push.
#
# [WHY] PDFs and generated pages must appear as fast as possible,
# regardless of the tests. LaTeX needs no Poly/ML, so this lane never takes testing/poly.lock
# and runs alongside the site run; it has its own lock (testing/pdf.lock).
set -u
export OBELISK_WS="${OBELISK_WS:-$(python3 "$(dirname "$0")/workspace_paths.py")}"   # as in tools/regen_site_detached.sh
WS="${OBELISK_WS}"
T="${WS}/testing"
P="${T}/pdf"
RUNS="${T}/runs"
REPOS=(set_theory_prover foundations obeliskproofassistant.github.io)
SITE_NAME=obeliskproofassistant.github.io

if [ "${1:-}" != "--worker" ]; then
  OPTION="${1:-}"
  for r in "${REPOS[@]}"; do
    git -C "${WS}/${r}" remote get-url gitlab >/dev/null 2>&1 \
      || { echo "publish_pdfs_detached: ${WS}/${r} has no gitlab remote; nothing started" >&2; exit 1; }
  done
  mkdir -p "${RUNS}" "${P}"
  # [WHY] At most one run waits, as in tools/regen_site_detached.sh; one with an option is never dropped.
  for st in $(grep -lE "^(QUEUED|WAITING)" "${RUNS}"/*-pdf/status.txt 2>/dev/null); do
    [ -z "${OPTION}" ] && pgrep -f "worker.sh --worker $(dirname "${st}")( |\$)" >/dev/null || continue
    echo "PDF lane: a run waits already and will take this commit"; exit 0
  done
  RUN="${RUNS}/$(date +%Y%m%d-%H%M%S)-pdf"
  mkdir -p "${RUN}"
  cp "$0" "${RUN}/worker.sh"
  cp "$(dirname "$0")/run_progress.py" "${RUN}/run_progress.py" 2>/dev/null
  echo "QUEUED pdf" > "${RUN}/status.txt"
  echo "${RUN}" > "${RUNS}/LATEST_PDF"
  setsid nohup bash "${RUN}/worker.sh" --worker "${RUN}" "${OPTION}" > "${RUN}/log.txt" 2>&1 < /dev/null &
  echo "PDF lane started (${RUN}); page: ${T}/progress_pdf.html"
  exit 0
fi

RUN="$2"; FORCE=""; OUTLINES=""
case "${3:-}" in --force) FORCE=1; OUTLINES=1 ;; --outlines) OUTLINES=1 ;; esac
cd "${P}" || exit 1
status() { echo "$*" > "${RUN}/status.txt"; echo "[$(date +%H:%M:%S)] $*"; }
finish() {
  status "$1"
  echo "$(date -Is) - pdf $1 ${RUN}" >> "${RUNS}/history.log"
  [ -n "${PROGRESS_PID:-}" ] && kill "${PROGRESS_PID}" 2>/dev/null
  python3 "${RUN}/run_progress.py" "${RUN}" >/dev/null 2>&1
  exit "$2"
}
PROGRESS_PID=""
if [ -f "${RUN}/run_progress.py" ]; then
  ( while kill -0 $$ 2>/dev/null; do
      python3 "${RUN}/run_progress.py" "${RUN}" >/dev/null 2>&1; sleep 5
    done ) &
  PROGRESS_PID=$!
fi

exec 7>"${T}/pdf.lock"
status "WAITING for the previous PDF run"
flock 7

status "RUNNING sync with gitlab/main"
for r in "${REPOS[@]}"; do
  d="${P}/${r}"
  if [ ! -d "${d}/.git" ]; then
    url="$(git -C "${WS}/${r}" remote get-url gitlab)"
    # [WHY] The site repository is large (~260 MB); borrow objects from the site run's clone.
    timeout 600 git clone -q --origin gitlab --reference-if-able "${T}/${r}" "${url}" "${d}" \
      || finish "FAIL clone ${r}" 1
    for k in user.name user.email; do
      git -C "${d}" config "${k}" "$(git -C "${WS}/${r}" config --get "${k}")"
    done
  fi
  git -C "${d}" config merge.generated.name "generated output: take the new version"
  git -C "${d}" config merge.generated.driver "cp %B %A"
  timeout 120 git -C "${d}" fetch -q gitlab main || finish "FAIL fetch ${r}" 1
  git -C "${d}" checkout -q -f -B main gitlab/main && git -C "${d}" reset -q --hard gitlab/main \
    && git -C "${d}" clean -q -fdx -e build || finish "FAIL reset ${r}" 1
done

STAMPS="${P}/stamps"; touch "${STAMPS}"
stamp() { awk -v k="$1" '$1==k{print $2}' "${STAMPS}"; }
changed() {   # <key> <repo> <paths...>: true if <paths> changed since the stamped commit
  local key="$1" repo="$2"; shift 2
  local old; old="$(stamp "${key}")"
  [ -n "${FORCE}" ] || [ -z "${old}" ] && return 0
  git -C "${P}/${repo}" cat-file -e "${old}^{commit}" 2>/dev/null || return 0
  ! git -C "${P}/${repo}" diff --quiet "${old}" HEAD -- "$@"
}
S_SHA="$(git -C "${P}/set_theory_prover" rev-parse --short HEAD)"
F_SHA="$(git -C "${P}/foundations" rev-parse --short HEAD)"
SITE="${P}/${SITE_NAME}"
BUILT=""; NEW_STAMPS=(); FAILED=""
FOLDERS="foundations.pdf syntaxes rules models catmodels papers mathematics texts words tutorials outlines compiler about.html
  $(python3 "${P}/set_theory_prover/tools/library_outlines.py" --folders)"

# The files of this lane with more than <MB> megabytes, as GitHub counts them: a line "<MB> <path>" for each.
files_over() {
  # shellcheck disable=SC2086
  (cd "${SITE}" && find ${FOLDERS} -type f -size +"$(($1 * 1024 * 1024))c" -printf '%s %p\n' 2>/dev/null) \
    | sort -k2 | awk '{ size = $1; sub(/^[0-9]+ /, ""); printf "%d %s\n", size / 1048576, $0 }'
}

# The end of the last status: the large files of the site, for which GitHub only warns.
large_note() {
  files_over 50 | awk '{ size = $1; sub(/^[0-9]+ /, ""); printf "%s%s (%d MB)", (NR > 1 ? ", " : "; over 50 MB: "), $0, size }'
}

# Puts the last published version back in place of each file that GitHub refuses.
# [WHY] (2026-12-31) GitHub refuses the whole push for one file over 100 MB, so FunctionalAnalysis.pdf with 136 MB held back all PDFs.
leave_out_too_large() {
  local size file
  while read -r size file; do
    if git -C "${SITE}" cat-file -e "HEAD:${file}" 2>/dev/null; then
      git -C "${SITE}" checkout -q HEAD -- "${file}" || finish "FAIL commit PDFs" 1
    else
      rm -f "${SITE:?}/${file}"
    fi
    FAILED="${FAILED} ${file}(${size}MB,over-the-limit-of-GitHub)"
    NEW_STAMPS=()      # the next run tries again
  done < <(files_over 100)
}

# Commits and pushes the PDFs built so far and records their stamps.
push_site() {
  status "RUNNING commit PDFs"
  local msg="PDFs rebuilt:${BUILT} (PDF lane)" ok d s k
  leave_out_too_large
  # [WHY] catmodels/ was missing here: build_models.sh copied the categorical semantics notes but
  # they were never committed (mktd2_categorical_semantics.pdf, linked from catmodels/index.html).
  for d in ${FOLDERS}; do
    [ ! -e "${SITE}/${d}" ] || git -C "${SITE}" add -A -- "${d}" || finish "FAIL commit PDFs" 1
  done
  git -C "${SITE}" rm -rf --ignore-unmatch --quiet articles >/dev/null 2>&1 || true
  if ! git -C "${SITE}" diff --cached --quiet; then
    git -c commit.gpgsign=false -C "${SITE}" commit -q -m "${msg}" || finish "FAIL commit PDFs" 1
    ok=""
    for _ in 1 2 3; do
      timeout 120 git -C "${SITE}" push -q gitlab HEAD:main && { ok=1; break; }
      # [WHY] The site run may have pushed generated files meanwhile; our commit touches only PDFs.
      timeout 120 git -c commit.gpgsign=false -C "${SITE}" pull -q --rebase gitlab main \
        || { git -C "${SITE}" rebase --abort >/dev/null 2>&1; break; }
    done
    [ -n "${ok}" ] || finish "FAIL push PDFs${FAILED:+; also failed:${FAILED}}" 1
  fi
  for s in ${NEW_STAMPS[@]+"${NEW_STAMPS[@]}"}; do
    k="${s%% *}"; grep -v "^${k} " "${STAMPS}" > "${STAMPS}.tmp"; echo "${s}" >> "${STAMPS}.tmp"; mv "${STAMPS}.tmp" "${STAMPS}"
  done
}

# [WHY] Nothing that fails may hold back the rest (the papers matter most).
# The papers come first and are pushed before the other documents are built; inside the papers,
# tools/build_models.sh --papers goes on after a paper that does not build and leaves the last
# published PDF of that paper in place.
if changed papers set_theory_prover docs/explain/papers docs/reference/references.bib tools/build_models.sh tools/papers_index.py tools/math_entries.py tools/site_sections.py; then
  status "RUNNING build papers (set_theory_prover ${S_SHA})"
  timeout 900 bash "${P}/set_theory_prover/tools/build_models.sh" --papers --publish; rc=$?
  case "${rc}" in
    0) NEW_STAMPS+=("papers ${S_SHA}");;
    *) FAILED="${FAILED} papers";;      # no stamp: the next run tries again
  esac
  BUILT="${BUILT} papers@${S_SHA}"
  push_site
fi

# The labels beside the links to the papers, and the formalised texts: the same pages, without LaTeX.
if changed formalised set_theory_prover docs/reference/formalised.tsv docs/reference/textbooks.tsv texts tools/formalised.py tools/view_obt.py tools/obt_places.py; then
  status "RUNNING formalised texts (set_theory_prover ${S_SHA})"
  if timeout 100 python3 "${P}/set_theory_prover/tools/papers_index.py" "${P}/set_theory_prover/docs/explain/papers" "${SITE}/papers" \
    && timeout 100 python3 "${P}/set_theory_prover/tools/math_entries.py" "${P}/set_theory_prover/docs/explain/papers" "${SITE}"; then
    NEW_STAMPS+=("formalised ${S_SHA}")
  else
    FAILED="${FAILED} formalised"
  fi
  BUILT="${BUILT} formalised@${S_SHA}"
fi

# The pages of the words of the proof languages, which each displayed proof links; their examples link pages of the texts.
if changed words set_theory_prover docs/reference/proof_words.txt tools/proof_words.py tools/obt_places.py tools/view_obt.py; then
  status "RUNNING pages of the proof words (set_theory_prover ${S_SHA})"
  if timeout 100 python3 "${P}/set_theory_prover/tools/proof_words.py" "${SITE}"; then
    NEW_STAMPS+=("words ${S_SHA}")
  else
    FAILED="${FAILED} words"
  fi
  BUILT="${BUILT} words@${S_SHA}"
fi

# The outlines of the libraries of texts/, after the pages of the texts that their rows link. They link rows of the outlines of MKTD3 and MKTDS.
# [WHY] The only step here that runs Poly/ML: it prints the statements of texts/, some 15 seconds, and those of
# the library over MKTDS, half a minute if tools/libraries.py has checked it as it is now; else it is checked first, about 15 minutes.
M_SHA="$(git -C "${SITE}" rev-parse --short HEAD)"
if changed libraries set_theory_prover texts docs/reference/library_outlines.txt tools/library_outlines.py tools/outline_parts.py program/obt program/mktds program/base program/shared \
    || changed librarylinks "${SITE_NAME}" 'MKTD3/MKTD3_outline*.html' 'MKTDS/MKTDS_outline*.html'; then
  status "RUNNING outlines of the libraries (set_theory_prover ${S_SHA})"
  if timeout 2100 python3 "${P}/set_theory_prover/tools/library_outlines.py" "${SITE}"; then
    NEW_STAMPS+=("libraries ${S_SHA}" "librarylinks ${M_SHA}")
  else
    FAILED="${FAILED} libraries"
  fi
  BUILT="${BUILT} libraries@${S_SHA}"
fi

if changed models set_theory_prover docs/reference/syntaxes docs/reference/rules docs/reference/models docs/reference/references.bib tools/build_models.sh \
    tools/rule_names_tex.ML program/obt program/mktd3/theories/mktd3_types.obt; then
  status "RUNNING build syntax, rule and model articles (set_theory_prover ${S_SHA})"
  timeout 900 bash "${P}/set_theory_prover/tools/build_models.sh" --publish || finish "FAIL build syntax, rule and model articles" 1
  BUILT="${BUILT} models@${S_SHA}"; NEW_STAMPS+=("models ${S_SHA}")
fi

# [WHY] The tutorials are published on the site (tutorials/). They are
# typeset from the outputs captured by tools/build_tutorials.sh (docs/explain/tutorials/out_*.tex,
# committed); this lane does not run Poly/ML.
if changed tutorials set_theory_prover docs/explain/tutorials docs/reference/references.bib examples/tutorial tools/build_tutorials.sh; then
  status "RUNNING build tutorials (set_theory_prover ${S_SHA})"
  timeout 900 bash "${P}/set_theory_prover/tools/build_tutorials.sh" --no-run || finish "FAIL build tutorials" 1
  mkdir -p "${SITE}/tutorials"
  cp "${P}/set_theory_prover/docs/explain/tutorials/mktd1_tutorial.pdf" "${P}/set_theory_prover/docs/explain/tutorials/mktd2_tutorial.pdf" \
     "${P}/set_theory_prover/docs/explain/tutorials/mktd3_tutorial.pdf" \
     "${P}/set_theory_prover/docs/explain/tutorials/nbgt_tutorial.pdf" "${P}/set_theory_prover/docs/explain/tutorials/base_tutorial.pdf" \
     "${P}/set_theory_prover/docs/explain/tutorials/obt_tutorial.pdf" \
     "${P}/set_theory_prover/docs/explain/tutorials/compiler_tutorial.pdf" \
     "${SITE}/tutorials/" || finish "FAIL copy tutorials" 1
  BUILT="${BUILT} tutorials@${S_SHA}"; NEW_STAMPS+=("tutorials ${S_SHA}")
fi

# The pages of the programs written as theory files: Python only, as the PDFs need no Poly/ML.
if changed compiler set_theory_prover examples/obt examples/tutorial program/obt tools/compiler_pages.py tools/view_obt.py tools/obt_places.py; then
  status "RUNNING compiler pages (set_theory_prover ${S_SHA})"
  if timeout 100 python3 "${P}/set_theory_prover/tools/compiler_pages.py" "${SITE}"; then
    NEW_STAMPS+=("compiler ${S_SHA}")
  else
    FAILED="${FAILED} compiler"
  fi
  BUILT="${BUILT} compiler@${S_SHA}"
fi

# [WHY] (operator, 2026-12-18) the outlines are downloadable as PDF ("[mktd3|obt|html|pdf]"): the
# outline pages of the site with their colours and with links inside the PDF (operator, 2026-12-19). The site run
# publishes the pages and then starts this lane again. Only in the full run (operator, 2026-12-28): they were half of all PDF builds.
O_SHA="$(git -C "${SITE}" rev-parse --short HEAD)"
if [ -n "${OUTLINES}" ] && { changed outlines "${SITE_NAME}" '*_outline*.html' 'generated/*.obt' css \
    || changed outlinetool set_theory_prover tools/outline_pdfs.py tools/outline_parts.py tools/view_obt.py; }; then
  status "RUNNING build outline PDFs (${SITE_NAME} ${O_SHA})"
  # [WHY] (2026-12-31) with a limit of 600 s the systems from MKTD3 on were not built. FunctionalAnalysis alone takes some minutes.
  if timeout 3000 python3 "${P}/set_theory_prover/tools/outline_pdfs.py" "${SITE}"; then
    NEW_STAMPS+=("outlines ${O_SHA}" "outlinetool ${S_SHA}")
  else
    FAILED="${FAILED} outlines"
  fi
  BUILT="${BUILT} outlines@${O_SHA}"
fi
# [WHY] (operator, 2026-12-20) the html download of an outline is one file named after the system
# (outlines/MKTD3.html) that keeps its look offline; a second one, FunctionalAnalysis-2.html, where one is above 2 MB.
# All take half a minute (2026-12-31) and an unchanged file is no change to commit, so they are built on every run, after mathematics/outline.html above.
status "RUNNING build outline HTML files (${SITE_NAME} ${O_SHA})"
timeout 600 python3 "${P}/set_theory_prover/tools/outline_standalone.py" "${SITE}" || FAILED="${FAILED} outlinehtml"
# [WHY] The book reads some of the generated statements only, and no test, document or script. Everything else counts as
# an input, so a new kind of source is not missed.
BOOK_STATEMENTS="$(cd "${P}/foundations" && grep -ohE '\\pedestalstmt\{[a-z][^}]*\}' ./*.tex | sed -E 's/.*\{(.*)\}/generated\/latex\/\1.tex/' | sort -u)"
# shellcheck disable=SC2086
if changed book foundations . ':!generated/latex' ':!tests' ':!docs' ':!*.md' ':!GOALS*.txt' ':!foundations' ':!*.py' \
    || changed book foundations ${BOOK_STATEMENTS:-generated/latex}; then
  status "RUNNING build foundations book (foundations ${F_SHA})"
  OUT="${RUN}/book"; mkdir -p "${OUT}"
  pass() { (cd "${P}/foundations" && timeout 300 pdflatex -interaction=nonstopmode \
             -output-directory="${OUT}" 001_foundations.tex >/dev/null) || true; echo "  pdflatex pass done"; }
  pass
  (cd "${OUT}" && BIBINPUTS="${P}/foundations" timeout 120 biber -q 001_foundations) || echo "  biber failed"
  pass; pass
  [ -s "${OUT}/001_foundations.pdf" ] || { tail -30 "${OUT}/001_foundations.log"; finish "FAIL build foundations book" 1; }
  grep -E "^! " "${OUT}/001_foundations.log" | sort | uniq -c | head -10
  cp "${OUT}/001_foundations.pdf" "${SITE}/foundations.pdf"
  rm -rf "${OUT}"
  BUILT="${BUILT} book@${F_SHA}"; NEW_STAMPS+=("book ${F_SHA}")
fi

[ -n "${BUILT}" ] || finish "SKIP PDFs: sources unchanged (set_theory_prover ${S_SHA}, foundations ${F_SHA})" 0

push_site
[ -z "${FAILED}" ] || finish "FAIL${FAILED} (the others are published), PDFs:${BUILT} -> ${SITE_NAME}@$(git -C "${SITE}" rev-parse --short HEAD)$(large_note)" 1
finish "PASS PDFs:${BUILT} -> ${SITE_NAME}@$(git -C "${SITE}" rev-parse --short HEAD)$(large_note)" 0
