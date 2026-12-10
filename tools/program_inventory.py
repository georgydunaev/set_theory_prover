#!/usr/bin/env python3
"""Inventory of program/*.ML and program/experiments/*.ML: the role of each file and what actually loads it (#8119).

Roles are stated once in ROLES below; "loaded by" is computed by following `use "..."`
statements (comments skipped) from the real entry points: the gate (tools/verify_kernels.sh),
the site exports (program/export_MKTD{1,2,3}.ML), the master loader all_obelisk_modules.ML, and
the Python tests that load a file directly.

  python3 tools/program_inventory.py           # write docs/PROGRAM_FILES.md
  python3 tools/program_inventory.py --check   # exit 1 if a file has no role or no loader
"""
import glob
import os
import re
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROG = os.path.join(REPO, "program")
OUT = os.path.join(REPO, "docs", "PROGRAM_FILES.md")

# [WHY] One place for the role of every top-level program file; the table is generated.
ROLES = {
    # MKTD3 kernel (trusted base, FACTBOOK section 13)
    "dependent_syntax.ML": ("kernel", "MKTD3 kernel: terms and contexts"),
    "dependent_eval.ML": ("kernel", "MKTD3 kernel: substitution, normalization, definitional equality"),
    "dependent_typechecker.ML": ("kernel", "MKTD3 kernel: the type checker"),
    "newchecker.ML": ("kernel", "loads the MKTD1 kernel and library in program/newchecker/"),
    # libraries: statements and proofs, checked when loaded
    "verified_theorems.ML": ("library", "MKTD3 theorem library, every record checked at load time"),
    "demo_types.ML": ("library", "MKTD3 demonstration statements as types (gate step m2)"),
    "ordinal_theorems.ML": ("library", "MKTD3 ordinal theorems (own ordinalContext with extra axioms)"),
    "nbg_set_algebra.ML": ("library", "NBGCompiler library: set and class algebra"),
    "nbg_relational_algebra.ML": ("library", "NBGCompiler library: relations, pair operations"),
    "nbg_functions.ML": ("library", "NBGCompiler library: functions and injections"),
    "nbg_function_spaces.ML": ("library", "NBGCompiler library: function spaces, bijections"),
    "nbg_orders.ML": ("library", "NBGCompiler library: orders and bounds"),
    "nbg_quotients.ML": ("library", "NBGCompiler library: equivalence relations, quotients"),
    "nbg_ordinals.ML": ("library", "NBGCompiler library: ordinals"),
    "nbg_ordinal_properties.ML": ("library", "NBGCompiler library: empty class, omega"),
    "nbg_power_theorems.ML": ("library", "NBGCompiler library: power class"),
    "nbg_regularity.ML": ("library", "NBGCompiler library: regularity, no self-membership"),
    "nbg_choice_theorems.ML": ("library", "NBGCompiler library: global choice, description"),
    "nbg_limitation_of_size.ML": ("library", "NBGCompiler library: limitation of size"),
    "nbg_quat_ext.ML": ("library", "NBGCompiler library: quotation schemas"),
    "nbg_quat_stage3.ML": ("library", "NBGCompiler library: quotation and antiquotation stage III"),
    "peano_inductive_recursion.ML": ("library", "MKTD3 checks of arithmetic over a primitive Nat"),
    "incompleteness.ML": ("library", "functor IncompletenessMKTD1KernelFn: MKTD1 Thm values of 4.01 axm_meta_instantiation-4.06 axm_meta_class_comprehension and 5.01 thm_loeb-5.02 thm_second_incompleteness"),
    # untrusted front ends: their output is checked by a kernel
    "nbg_compiler.ML": ("front end", "NBGCompiler: untrusted; terms are checked by the MKTD3 kernel"),
    "nbg_surface_compiler.ML": ("front end", "surface language of .nbg programs"),
    "nbg_kernel_bridge.ML": ("front end", "elaborates NBG proofs into the MKTD3 kernel"),
    "nbg_tactics.ML": ("front end", "tactic combinators on NBGCompiler"),
    "variant_bridge.ML": ("front end", "translation between MKTD1 and MKTD3 displays (moves no proofs)"),
    "dependent_lexer.ML": ("front end", "ODL lexer"),
    "dependent_parser.ML": ("front end", "ODL parser"),
    "dependent_computation.ML": ("front end", "inspection of computational normal forms (ODL bootstrap, paused)"),
    "odl_module.ML": ("front end", "Checked ODL module loader, entry inspection and numeric interpretation"),
    "obelisk_compiler.ML": ("front end", "ODL declaration reports and Standard ML extraction"),
    # generators: read the libraries, write HTML / JSON / text
    "export_common.ML": ("generator", "kernel-pass gate and timer of the three site exports"),
    "export_MKTD1.ML": ("generator", "MKTD1 site export entry point (tools/export_site.sh)"),
    "export_MKTD2.ML": ("generator", "MKTD2 site export entry point (tools/export_site.sh)"),
    "export_MKTD3.ML": ("generator", "MKTD3 site export entry point (tools/export_site.sh)"),
    "MKTD1_html_generator.ML": ("generator", "MKTD1 pages"),
    "MKTD2_html_generator.ML": ("generator", "MKTD2 pages"),
    "MKTD3_html_generator.ML": ("generator", "MKTD3 pages"),
    "dependent_html_common.ML": ("generator", "rendering shared by the MKTD2 and MKTD3 pages"),
    "mktd3_symbol_references.ML": ("generator", "MKTD3 declaration and symbol pages; names of record pages"),
    "symbol_systems.ML": ("generator", "the system (MKTD1, MKTD3, both) of each symbol page"),
    "mktd2_classification.ML": ("front end", "MKTD2 membership of records and constants (strict pass of the shared kernel)"),
    "html_common.ML": ("generator", "shared escaping and file helpers"),
    "htmltags.ML": ("generator", "the only file that spells HTML tags"),
    "glossary_page.ML": ("generator", "glossary.html from docs/glossary.txt"),
    "symbol_pages.ML": ("generator", "generated/symbols/*.html"),
    "symbol_ontology_registry.ML": ("generator", "symbol specifications for the symbol pages"),
    "ast_linked_printer.ML": ("generator", "AST-to-linked-text printer"),
    "export_certificates_and_bundles.ML": ("generator", "proof certificates and bundles"),
    "certificate_exporter.ML": ("generator", "certificate exporter loader"),
    "export_dedukti.ML": ("generator", "Dedukti export of MKTD3 terms"),
    "nbg_dedukti_exporter.ML": ("generator", "Dedukti export of NBGCompiler terms"),
    # loaders and tools
    "all_obelisk_modules.ML": ("tool", "master loader (tools/run_ml_safe.py); compiles the listed modules"),
    "ansii_parser.ML": ("tool", "ASCII formula parser and formatter"),
    # experiments: kept, not part of the kernels or the site
    "lcf.ML": ("experiment", "a separate LCF-style kernel"),
    "nat_prover.ML": ("experiment", "automated prover for natural numbers"),
    "resolution_prover.ML": ("experiment", "resolution prover"),
    "tableaux_prover.ML": ("experiment", "tableaux prover"),
    "tptp_translator.ML": ("experiment", "TPTP exporter"),
    "unification.ML": ("experiment", "first-order unification"),
    "subsumption.ML": ("experiment", "clause subsumption"),
    "hol_definitions.ML": ("experiment", "HOL-style definitional extension"),
    "hol_universe_definitions.ML": ("experiment", "HOL-style universe definitions"),
}

USE = re.compile(r'(?:CheckSelection\.useIfNeeded|PolyML\.use|\buse)\s*\(?\s*"([^"]+\.ML)"')


def strip_comments(s):
    out, depth, i, in_str = [], 0, 0, False
    while i < len(s):
        c = s[i]
        if in_str:
            out.append(c)
            if c == "\\":
                out.append(s[i + 1:i + 2])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if s.startswith("(*", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("*)", i):
            depth -= 1
            i += 2
            continue
        if not depth:
            out.append(c)
            if c == '"':
                in_str = True
        i += 1
    return "".join(out)


def deps(path):
    try:
        text = strip_comments(open(path, errors="replace").read())
    except OSError:
        return []
    names = USE.findall(text)
    if path.endswith("all_obelisk_modules.ML"):
        names += re.findall(r'"([^"]+\.ML)"', text)
    found = []
    for name in names:
        for base in (os.path.dirname(path), PROG, REPO):
            cand = os.path.normpath(os.path.join(base, name))
            if os.path.exists(cand):
                found.append(cand)
                break
    return found


def closure(roots):
    seen, stack = set(), list(roots)
    while stack:
        f = stack.pop()
        if f not in seen:
            seen.add(f)
            stack += deps(f)
    return seen


def entry_points():
    gate_text = open(os.path.join(REPO, "tools", "verify_kernels.sh")).read()
    gate = [os.path.join(PROG, "newchecker", os.path.basename(p))
            for p in sorted(glob.glob(os.path.join(PROG, "newchecker", "0[0-7]_*.ML")))]
    gate += [os.path.join(PROG, n) for n in re.findall(r'use "([a-z_/]+\.ML)"', gate_text)
             if os.path.exists(os.path.join(PROG, n))]
    gate += [os.path.join(REPO, p) for p in
             re.findall(r"((?:tests/sml_slices|tools|variants/[a-z0-9_]+)/[A-Za-z0-9_/]+\.ML)", gate_text)
             if os.path.exists(os.path.join(REPO, p))]
    roots = {
        "gate": gate,
        "full gate": [os.path.join(PROG, "newchecker", "all.ML")],
        "site export": [os.path.join(PROG, "export_MKTD%d.ML" % n) for n in (1, 2, 3)],
        "all_obelisk_modules": [os.path.join(PROG, "all_obelisk_modules.ML")],
    }
    # [WHY] export_certificates_and_bundles.ML reads (not `use`s) the files of its list
    # ordered_unfolded_modules and concatenates them into the SML'97 bundle obelisk_unfolded.ML.
    bundle_src = strip_comments(open(os.path.join(PROG, "export_certificates_and_bundles.ML")).read())
    m = re.search(r"ordered_unfolded_modules\s*:\s*string list\s*=\s*\[(.*?)\]", bundle_src, re.S)
    roots["SML bundle (export_certificates_and_bundles.ML)"] = [
        os.path.join(PROG, n) for n in re.findall(r'"([^"]+\.ML)"', m.group(1) if m else "")
        if os.path.exists(os.path.join(PROG, n))]
    for t in sorted(glob.glob(os.path.join(REPO, "tests", "*.py"))):
        names = re.findall(r"""['"/]((?:experiments/)?[A-Za-z0-9_]+\.ML)['"]""", open(t, errors="replace").read())
        files = [os.path.join(PROG, n) for n in names if os.path.exists(os.path.join(PROG, n))]
        if files:
            roots["tests/" + os.path.basename(t)] = files
    return roots


def main():
    tracked = subprocess.run(["git", "-C", REPO, "ls-files", "program/*.ML"],
                             capture_output=True, text=True, check=True).stdout.split()
    files = sorted(os.path.join(REPO, f) for f in tracked
                   if f.count("/") == 1 or f.startswith("program/experiments/"))
    roots = entry_points()
    reach = {k: (set(v) if k.startswith("SML bundle") else closure(v)) for k, v in roots.items()}
    rows, problems = [], []
    for f in files:
        name = os.path.relpath(f, PROG)
        by = [k for k in roots if f in reach[k] and not k.startswith("tests/")]
        tests = [k for k in roots if k.startswith("tests/") and f in reach[k]]
        if tests:
            by.append(", ".join(tests[:3]) + (" and %d more tests" % (len(tests) - 3) if len(tests) > 3 else ""))
        role, what = ROLES.get(os.path.basename(name), ("?", ""))
        if role == "experiment" and not name.startswith("experiments/"):
            problems.append(name + ": an experiment outside program/experiments/")
        if role == "?":
            problems.append(name + ": no role in ROLES")
        if not by:
            problems.append(name + ": loaded by nothing")
        rows.append("| `%s` | %s | %s | %s |" % (name, role, what, "; ".join(by) or "nothing"))
    if "--check" in sys.argv:
        print("\n".join(problems) or "OK: %d files, each with a role and a loader" % len(files))
        return 1 if problems else 0
    head = ("# Files in program/ and program/experiments/: role and what loads them\n\n"
            "Generated by `python3 tools/program_inventory.py` (roles in its `ROLES` table; "
            "do not edit by hand). Roles: **kernel** (trusted base, FACTBOOK section 13), "
            "**library** (statements and proofs checked when loaded), **front end** (untrusted; "
            "its output is checked by a kernel), **generator** (writes the site), **tool**, "
            "**experiment** (kept, not part of the kernels or the site). \"Loaded by\" follows "
            "`use` statements from the gate (`tools/verify_kernels.sh`), the full gate "
            "(`newchecker/all.ML`), the site exports (`export_MKTD1.ML`, `export_MKTD2.ML`, `export_MKTD3.ML`), the master loader "
            "and the Python tests; \"SML bundle\" means the file is copied into the single-file "
            "bundle `obelisk_unfolded.ML`. The MKTD1 kernel itself is in `program/newchecker/` "
            "(`README.md` there).\n\n"
            "| File | Role | What it is | Loaded by |\n|---|---|---|---|\n")
    with open(OUT, "w") as fh:
        fh.write(head + "\n".join(rows) + "\n")
    print("wrote %s (%d files)" % (os.path.relpath(OUT, REPO), len(files)))
    if problems:
        print("\n".join(problems))
    return 0


if __name__ == "__main__":
    sys.exit(main())
