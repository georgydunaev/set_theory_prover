#!/usr/bin/env python3
"""Step 4 of the reorganization of the folders (operator, 2026-12-30): to be run ONCE, when no other branch changes these files.

    python3 tools/move_folders.py --check     # only says whether every file has a place
    python3 tools/move_folders.py             # moves the files of this checkout, and corrects every text that names them

What moves:
- program/mktd1/ -> program/mktd1a/
- the libraries of program/mktds/ -> folders by subject (MKTDS below); the pedestal to pedestal/
- program/experiments/cakeml/ -> program/cakeml/
- the programs of tools/ -> folders by purpose (TOOLS below). What the project's rules, CLAUDE.md, the GitHub check or a schedule
  starts by its path stays directly in tools/
- comments that name an archived plan get its new path

It changes the working files and the index of git, and commits nothing. In the repositories beside this one it corrects the texts written by
hand, if they are there. The pages of the site come with the next site run. A file that is new since this was written and has no place, or
a text of BY_HAND that has changed, stops it before the first change. Then it deletes itself.

[WHY] A program and not a branch: a branch with these moves would conflict with every other branch while it waits.
"""
import ast
import os
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[1]
SELF = "tools/move_folders.py"

# The first pattern that fits the name, without mktds_ and .ML, decides.
MKTDS = [
    ("pedestal", r"pedestal"),
    ("", r"all|theorems"),
    ("basis", r"deduction|print|schemes|base_proofs|base_recorder|from_base|set_facts|side_conditions|reader|prover|axioms_used"),
    ("provability", r"listed_(provability|selector)|theory_listings|(tower|set_theory)_program|arithmetic_extensions|(open_|true_|set_)?provability(_conditions)?|diagonal_.*|.*consistency.*|explicit_selectors|operator_with_axiom"),
    ("arithmetic", r"arithmetic.*|named_sets"),
    ("extensions", r"(complete_)?extensions?(_.*)?|fresh_names|partial_truth|contentual_proofs|truth_definitions"),
    ("programs", r".*_programs|proof_contexts|bounded_quantifiers|table_.*|truth_tables|truth_sentences|numeral_sentences|quotation_sizes|proof_notions|least_proofs?(_search)?|listed_proof_notion"
                 r"|recursive_selector|refuted_steps|closed_instances|program_steps"),
    ("trees", r"tree_.*|judgements?(_rules)?|rule_formulas|true_numbers|true_number_formula|proof_(rules|formula|predicate|number_pairs)"),
    ("coded", r"proof_codes|proof_steps|selector_proofs|truth_classes|metalemma_verifier|substitution_values|theory_towers|coded_mktds|quoted_language"
              r"|added_axioms?|set_theory|set_induction|iteration"),
]
TOOLS = {
    "": "verify_pedestals.sh check_selected.sh check_changes.py changed_checks.py check_texts.py libraries.py file_commands.py export_site.sh "
        "regen_site_detached.sh publish_pdfs_detached.sh full_run_cloud.sh push_branches_detached.sh heap_debug.sh run_progress.py workspace_paths.py",
    "checks": "check_base_in_obt.py check_base_in_rocq.py check_cakeml_subset.py check_document_paths.py check_gate_coverage.py check_mktd1a_in_obt.py "
              "check_mktd2_in_obt.py check_mktd3_in_obt.py check_mktds_in_obt.py check_nbgt_in_obt.py check_notation_links.py check_references.py check_statement_sizes.py check_symbol_ctors.py "
              "entry_numbers.py entry_numbers_ignore.txt gate_progress.py mktd1_check.sh obt_checkers.py pedestal_pass.py skipped_tests.py "
              "sml_escapes.py step_memory.py",
    "website": "book_pictures.py build_models.sh build_tutorials.sh compiler_pages.py constructor_notation.py cost_page.py derivation_reuse.py formalised.py "
               "library_outlines.py math_entries.py outline_parts.py outline_pdfs.py outline_standalone.py papers_index.py publish_pages.py rule_names_tex.ML "
               "render_inputs.py render_proof_constructors.py site_sections.py snapshot.py",
    "reports": "definition_examples.py evidence_register.py library_uses.py long_proofs.py mktd1_source_sizes.py mktd1_statements.ML mktd2_strict_report.ML mktd3_axiom_footprint.ML "
               "non_defining_axioms.py program_inventory.py repeated_statements.py repetitions.py theorem_lookup.py theorem_size_median.py unused_names.ML unused_names.py write_reports.py",
    "theories": "generate_obt_examples.py mktd3_library_to_obt.py mktd3_theory_export.sh peg.py proofs_in_l.py proved_category.py set_proofs.py "
                "theory_algebra.py theory_check.py theory_factory.py theory_files.py theory_notation.py view_obt.py",
    "sml": "gen_codec.py gen_proof_passes.py install_cakeml.sh polyml.py run_ml_safe.py run_ml_safe.sh run_odl.ML run_odl.sh run_odl_bytecode.py "
           "run_odl_proof.py sml_utils.py",
}
FOLDER = {name: folder for folder, names in TOOLS.items() for name in names.split()}
MKTD1 = r"(?=(?:pedestal|tactics|library|main|site|theories|outline\.txt|ansii_parser|mktd1a_proof_words|README)\b)"
TEXT = {".ML", ".py", ".sh", ".md", ".txt", ".tex", ".tsv", ".yml", ".obt", ".mktd1", ".mktd3", ".mktds", ".cml", ".v", ".lean", ".steps", ".json", ".js",
        ".html", ".odl", ".peg", ".cat", ".cls", ""}
# Written by programs, or a text that keeps the words of its time.
LEFT = re.compile(r"^(docs/generated/|external/|generated/|outlines/|docs/decided/|(ZFCT|NBGT|MKTDS|MKTD\w+|BASE|ROCQ|LEAN\d|HoTT|DIHoTT|AnTT|HiObTT|CuAgda|SimplexTT|"
                  r"ISABELLE|Metamath|mathematics|glossary|decisions|texts|Analysis|\w+Analysis|\w*Geometry|SelectorProofs|costs|papers|models|rules|syntaxes)/.*\.html|"
                  r".*CHANGELOG|.*REMOVED_)")


NEXT = """  ./obelisk check --base HEAD      the checks that this change needs
  git diff in foundations and obeliskproofassistant.github.io, which this program has corrected too
  Commit and merge the three repositories in one step, and tell the other agents (issue 291).
  Checks that remember results by path start again once; only the next complete run by schedule replaces what is remembered."""


def git(repo, *arguments):
    return subprocess.run(["git", "-C", str(repo), *arguments], capture_output=True, text=True, check=True).stdout


def tracked(repo):
    return [n for n in git(repo, "ls-files", "-z").split("\0") if n]


def moves(files):
    """old path -> new path, and the files without a place."""
    new, lost = {}, []
    for name in files:
        parts = name.split("/")
        if name.startswith("program/mktd1/"):
            new[name] = "program/mktd1a/" + name[len("program/mktd1/"):]
        elif name.startswith("program/experiments/cakeml/"):
            new[name] = "program/cakeml/" + parts[-1]
        elif parts[:2] == ["program", "mktds"] and len(parts) == 3 and parts[2].startswith("mktds_"):
            stem = parts[2][len("mktds_"):].split(".")[0]
            place = next((folder for folder, pattern in MKTDS if re.fullmatch(pattern, stem)), None)
            if place is None:
                lost.append(name)
            elif place:
                new[name] = f"program/mktds/{place}/{parts[2]}"
        elif parts[0] == "tools" and len(parts) == 2 and name != SELF:
            if parts[1] not in FOLDER:
                lost.append(name)
            elif FOLDER[parts[1]]:
                new[name] = f"tools/{FOLDER[parts[1]]}/{parts[1]}"
    return new, lost


def patterns(new):
    """The replacements that hold in every text."""
    mktds = {Path(o).name.split(".")[0]: Path(n).parent.name for o, n in new.items() if o.startswith("program/mktds/")}
    tools = {Path(o).name: Path(n).parent.name for o, n in new.items() if o.startswith("tools/")}
    names = "|".join(re.escape(n) for n in sorted(tools, key=len, reverse=True))
    plans = "|".join(p.name for p in (REPO / "docs/want/plans/archive").glob("PLAN_*.md"))
    return [
        # [WHY] `mktd1/pedestal` is also a name in the glossary; there it stands alone, in quotation marks, brackets or after `@ `.
        (re.compile(r'(?<![\w.\-:])(?<!\[\[)(?<!^@ )(?<!")mktd1/' + MKTD1, re.M), "mktd1a/"),
        (re.compile(r'(?<=")mktd1/(?!pedestal")' + MKTD1), "mktd1a/"),
        (re.compile(r'(?<=")mktd1/(?=")'), "mktd1a/"),    # the beginning of a path, compared by a program
        (re.compile(r"(?<=program/)mktd1(?![\w.\-])"), "mktd1a"),
        (re.compile(r'((?:program"?|\bPROG|\bprog|\bPROGRAM|\bPROGRAM_DIR|HERE, "\.\.", "program")\)?\s*[,/]\s*)"mktd1"'), r'\1"mktd1a"'),
        (re.compile(r"(?<![\w.\-])mktds/(mktds_\w+)"), lambda m: f"mktds/{mktds[m[1]]}/{m[1]}" if m[1] in mktds else m[0]),
        (re.compile(r"experiments/cakeml\b"), "cakeml"),
        (re.compile(r'"experiments", "cakeml"'), '"cakeml"'),
        (re.compile(rf"(?<!github\.io/)(?<![\w.\-])tools/({names})\b"), lambda m: f"tools/{tools[m[1]]}/{m[1]}"),
        (re.compile(rf'"tools", "({names})"'), lambda m: f'"tools", "{tools[m[1]]}", "{m[1]}"'),
        (re.compile(rf"docs/want/plans/(?={plans})"), "docs/want/plans/archive/"),
    ]


def imports(text, name, new):
    """A Python file: `import x` and `from x import y` of a program of tools/ with its folder; the root of the repository is on the path."""
    modules = {n[:-3]: f for n, f in FOLDER.items() if n.endswith(".py")}
    lines, tree = text.split("\n"), ast.parse(text)
    package = lambda m: "tools." + modules[m] if modules[m] else "tools"
    changes, first = {}, None
    for node in ast.walk(tree):
        found = None
        if isinstance(node, ast.Import) and any(a.name in modules for a in node.names):
            found = [f"from {package(a.name)} import {a.name}" + (f" as {a.asname}" if a.asname else "") if a.name in modules else
                     f"import {a.name}" + (f" as {a.asname}" if a.asname else "") for a in node.names]
        elif isinstance(node, ast.ImportFrom) and node.module == "tools":
            groups = {}
            for a in node.names:
                groups.setdefault(package(a.name), []).append(a.name + (f" as {a.asname}" if a.asname else ""))
            found = [f"from {p} import {', '.join(names)}" for p, names in groups.items()]
        elif isinstance(node, ast.ImportFrom) and node.module and node.module.split(".")[-1] in modules and node.module.split(".")[0] in ("tools", node.module):
            module = node.module.split(".")[-1]
            names = ", ".join(a.name + (f" as {a.asname}" if a.asname else "") for a in node.names)
            found = [f"from {package(module)}.{module} import {names}"]
        if found:
            indent = " " * node.col_offset
            changes[node.lineno] = (node.end_lineno, [f"{indent}{f}  # noqa: E402" for f in found])
            if first is None or node.lineno < first[0]:
                first = (node.lineno, indent)
    if not changes:
        return text
    # [WHY] A program is started by its path, so Python looks for modules in the folder of the program, not in the root.
    up = "/".join([".."] * (new.count("/")))
    root = f'sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "{up}")))'
    old = [node for node in tree.body if node.lineno < first[0] and "sys.path.insert(0" in lines[node.lineno - 1] and "HERE" not in lines[node.lineno - 1]]
    head = [root] if not first[1] or not old else []
    imported = {a.name for node in tree.body if isinstance(node, ast.Import) and node.lineno < first[0] for a in node.names}
    head = [f"import {m}  # noqa: E402" for m in ("os", "sys") if m not in imported] + head
    for node in old:
        changes[node.lineno] = (node.end_lineno, [])
    out, number = [], 1
    while number <= len(lines):
        if number == first[0]:
            out += [first[1] + h for h in head]
        if number in changes:
            end, instead = changes[number]
            out += instead
            number = end + 1
        else:
            out.append(lines[number - 1])
            number += 1
    return "\n".join(out)


def deeper(text, name):
    """A program that is now one folder deeper finds the root of the repository one step higher."""
    if name.endswith(".py"):
        text = re.sub(r"(Path\(__file__\)\.resolve\(\))\.parents\[1\]", r"\1.parents[2]", text)
        text = re.sub(r"(Path\(__file__\)\.resolve\(\))\.parent\.parent\b", r"\1.parents[2]", text)
        text = text.replace("os.path.dirname(os.path.dirname(os.path.abspath(__file__)))", "os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))")
        text = text.replace('os.path.join(os.path.dirname(__file__), "..")', 'os.path.join(os.path.dirname(__file__), "../..")')
        return text.replace('os.path.dirname(os.path.abspath(__file__)), "../docs', 'os.path.dirname(os.path.abspath(__file__)), "../../docs')
    return re.sub(r'(\$\(dirname (?:-- )?"\$(?:0|\{BASH_SOURCE\[0\]\})"\))/\.\."', r'\1/../.."', text)


# What no pattern says: file (its old path) -> (old text, new text), each once.
BY_HAND = {
    "tests/test_program_layout.py": [('"mktd1": {"shared"},', '"mktd1a": {"shared"},'), ('"base", "mktd1", "mktd2"', '"base", "mktd1a", "mktd2"'),
                                     ('    "": None, ', '    "cakeml": {"shared", "obt", "experiments"},\n    "": None, ')],
    "tests/test_defining_axioms.py": [('{"MKTD1A": ["mktd1"]', '{"MKTD1A": ["mktd1a"]')],
    # The published site may still come from a commit before the move.
    "tests/test_cakeml_compatibility.py": [('commit, "program/mktd1/library/")',
                                            'commit, *("program/" + system + "/library/" for system in ("mktd1", "mktd1a")))')],
    "tests/test_check_changes.py": [('slices(["mktd1"])', 'slices(["mktd1a"])')],
    "tests/test_codec.py": [('os.path.join(ROOT, "tools", tool)', 'os.path.join(ROOT, "tools", "sml", tool)')],
    "tests/test_cakeml_subset.py": [('os.path.join(TOOLS_DIR, "check_cakeml_subset.py")', 'os.path.join(TOOLS_DIR, "checks", "check_cakeml_subset.py")')],
    "tests/test_theorem_lookup.py": [('shutil.copyfile(TOOL.with_name("workspace_paths.py"), self.tool.with_name("workspace_paths.py"))',
                                      'shutil.copyfile(TOOL.parents[1] / "workspace_paths.py", self.tool.parents[1] / "workspace_paths.py")')],
    "tests/test_export_pedestal_gate.py": [
        ('        (self.repo / "tools").mkdir()\n', '        for folder in ("checks", "theories"):\n            (self.repo / "tools" / folder).mkdir(parents=True)\n'),
        ('shutil.copy(ROOT / "tools/pedestal_pass.py", self.repo / "tools")', 'shutil.copy(ROOT / "tools/pedestal_pass.py", self.repo / "tools/checks")')],
    "program/experiments/cakeml/cakeml_program.py": [("os.path.dirname(os.path.dirname(os.path.dirname(HERE)))", "os.path.dirname(os.path.dirname(HERE))")],
    "tools/evidence_register.py": [("if __package__:\n    from .sml_escapes import tokens\nelse:\n    from sml_escapes import tokens\n", "from sml_escapes import tokens\n")],
    "tools/run_ml_safe.py": [("if __package__:\n    from .sml_utils import sml_string\nelse:\n    from sml_utils import sml_string\n", "from sml_utils import sml_string\n")],
    "tools/changed_checks.py": [('["check_gate_coverage.py"], ["check_document_paths.py"], ["check_symbol_ctors.py"]',
                                 '["checks/check_gate_coverage.py"], ["checks/check_document_paths.py"], ["checks/check_symbol_ctors.py"]'),
                                ('["evidence_register.py", "--check"], ["program_inventory.py", "--check"]',
                                 '["reports/evidence_register.py", "--check"], ["reports/program_inventory.py", "--check"]')],
    "tools/check_changes.py": [('PROVERS = {"mktd1": "mktd1/"', 'PROVERS = {"mktd1a": "mktd1a/"'), ("shared/libs/|mktd[13]/", "shared/libs/|mktd(1a|3)/"),
                               ("(?:mktd1|mktd3)/", "(?:mktd1a|mktd3)/"), ('{"mktd1", "shared"} & set(changed) else []', '{"mktd1a", "shared"} & set(changed) else []'),
                               ('for system in ("mktd1", "mktds") if {system, "shared"}', 'for system, folder in (("mktd1", "mktd1a"), ("mktds", "mktds")) if {folder, "shared"}')],
    "tools/export_site.sh": [('"${system,,}"; [ "${system}" != MKTD1A ] || folder=mktd1   # program/mktd1/ (decision mktd1/two-outlines)', '"${system,,}"')],
    "PROJECT.dev.md": [("Two folder names mislead: `program/mktd1/` holds MKTD1A, and `program/mktd1b/` the pages of another system, MKTD1B.",
                        "`program/mktd1a/` holds MKTD1A, and `program/mktd1b/` the pages of another system, MKTD1B.")],
    "README.md": [("`mktd1/`, `mktd2/`, `mktd3/`), plus", "`mktd1a/`, `mktd2/`, `mktd3/`), plus"),
                  ("and `experiments/`; layout", "`cakeml/` (the checker compiled by CakeML) and `experiments/`; layout")],
    "program/README.md": [
        ("mktds/         MKTDS: pedestal, theorem schemes, proofs of side conditions, site/; loads proofs of base/\n",
         "mktds/         MKTDS: pedestal/ (trusted base) basis/ (reader, schemes, sets) provability/ arithmetic/ extensions/ programs/ trees/\n"
         "               coded/ (MKTDS inside MKTDS) site/; mktds_theorems.ML loads all; loads proofs of base/\n"),
        ("mktd1/         MKTD1A:", "mktd1a/        MKTD1A:"), ("`base/`, `mktd1/` |", "`base/`, `mktd1a/` |"),
        ("experiments/   kept", "cakeml/        the checkers compiled by CakeML: cakeml.dev.md\nexperiments/   kept"),
        ("| `experiments/` | `shared/`", "| `cakeml/` | `shared/`, `obt/`, `experiments/` |\n| `experiments/` | `shared/`")],
    "tools/heap_debug.sh": [("(nbgt|base|mktd1|mktd1b", "(nbgt|base|mktd1a|mktd1b")],
    "tools/program_inventory.py": [('"mktd1" if s == "MKTD1A"', '"mktd1a" if s == "MKTD1A"'),
                                   ('("experiments/", "experiment"), ("/examples/", "tool")', '("experiments/", "experiment"), ("cakeml/", "tool"), ("/examples/", "tool")')],
    "tools/library_outlines.py": [('(REPO / SML).glob("mktds_*.ML")', '(REPO / SML).rglob("mktds_*.ML")')],
}


def in_latex(text, rules):
    """The paths in a LaTeX text, where `_` is written `\\_`."""
    def path(m):
        plain = m[0].replace("\\_", "_")
        for pattern, instead in rules:
            plain = pattern.sub(instead, plain)
        return plain.replace("_", "\\_")
    return re.sub(r"(?<![\w./\\])(?:tools|program|mktds|mktd1)/(?:[\w./]|\\_)*\\_(?:[\w./]|\\_)*", path, text)


def write(path, text, old):
    if text != old:
        path.write_text(text, encoding="utf-8")


def main():
    files = tracked(REPO)
    new, lost = moves(files)
    if lost:
        print("These files have no place yet; give them one in MKTDS or TOOLS:\n  " + "\n  ".join(lost))
        return 1
    changed = [f"{name}: {(REPO / name).read_text(encoding='utf-8').count(a) if (REPO / name).is_file() else 0} times {a!r}"
               for name, pairs in BY_HAND.items() for a, _ in pairs
               if not (REPO / name).is_file() or (REPO / name).read_text(encoding="utf-8").count(a) != 1]
    if changed:
        print("These texts of BY_HAND must stand once in their file; correct them here:\n  " + "\n  ".join(changed))
        return 1
    if "--check" in sys.argv:
        print(f"{len(new)} files would move; every file has a place")
        return 0
    if git(REPO, "status", "--porcelain", "-uno").strip():
        print("There are changes that are not committed.")
        return 1

    rules = patterns(new)
    for name in files:
        path = REPO / name
        if name == SELF or LEFT.match(name) or path.is_symlink() or path.suffix not in TEXT:
            continue
        try:
            old = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        text = old
        for a, b in BY_HAND.get(name, []):
            text = text.replace(a, b)
        for pattern, instead in rules:
            text = pattern.sub(instead, text)
        if name.endswith(".tex"):
            text = in_latex(text, rules)
        if name in new and name.startswith("tools/"):
            text = deeper(text, name)
        if name.endswith(".py"):
            text = imports(text, name, new.get(name, name))
        write(path, text, old)
    for old, target in new.items():
        (REPO / target).parent.mkdir(parents=True, exist_ok=True)
    folders = {}
    for old, target in new.items():
        folders.setdefault(str(Path(target).parent), []).append(old)
    for folder, names in folders.items():
        git(REPO, "mv", *names, folder)
    for folder in ("program/mktd1", "program/experiments/cakeml"):    # git leaves the empty folders
        for path in sorted((REPO / folder).rglob("*"), reverse=True):
            if path.is_dir() and not any(path.iterdir()):
                path.rmdir()
        if (REPO / folder).is_dir() and not any((REPO / folder).iterdir()):
            (REPO / folder).rmdir()
    for beside in ("foundations", "obeliskproofassistant.github.io"):
        repo = REPO.parent / beside
        for name in tracked(repo) if (repo / ".git").exists() else []:
            path = repo / name
            if LEFT.match(name) or path.is_symlink() or path.suffix not in TEXT or not path.is_file():
                continue
            try:
                old = path.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            if "set_theory_prover" in old or "program/" in old:
                text = old
                for pattern, instead in rules:
                    text = pattern.sub(instead, text)
                write(path, in_latex(text, rules) if name.endswith(".tex") else text, old)
    git(REPO, "rm", "-qf", SELF)
    git(REPO, "add", "-A")
    for register in ("evidence_register", "program_inventory"):    # they list the files by path, and prove nothing
        subprocess.run([sys.executable, "-B", f"tools/reports/{register}.py"], cwd=REPO, check=True, stdout=subprocess.DEVNULL)
    git(REPO, "add", "-A")
    print(f"{len(new)} files moved. Next, before the commit:\n" + NEXT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
