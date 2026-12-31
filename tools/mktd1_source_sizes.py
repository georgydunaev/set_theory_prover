#!/usr/bin/env python3
"""Write docs/generated/MKTD1A_SOURCE_SIZES.txt: for each .mktd1 file of program/mktd1/theories/, its size
and the size of the SML library file it translates (program/mktd1/library/<same stem>.ML), PLAN 12.

[WHY] The budget of PLAN 12: a .mktd1 text is not longer than the SML file it replaces; a file over it is a
sign of unfolding (docs/want/plans/archive/PLAN_12_MKTD1A_SOURCE.md). Sizes come only from this generator.
[WHY] A translated SML file is deleted once its .mktd1 file is loaded in its place; its size at the
deletion, in DELETED_SML, stays the budget of the .mktd1 file. A shared file of general lemmas has no SML
file and no budget of its own (decision mktd1/shared-lemmas): it is counted in the total, with the files
that cite its lemmas.
Usage: python3 tools/mktd1_source_sizes.py [--check]   (--check: exit 1 if a file is over budget)"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
OUT = os.path.join(ROOT, "docs", "generated", "MKTD1A_SOURCE_SIZES.txt")

# bytes of the SML library files when they were deleted (each deletion approved by the operator),
# or of the SML proof block moved out of a larger file (MOVED_FROM below)
DELETED_SML = {"w_type_recursion": 25407, "m_type_bisimulation": 25286, "m_type_corecursion": 42905, "function_types": 67743, "union_from_tightness": 10328, "context_members": 3847,
               "list_derivations": 7180, "list_conjunction": 9188, "list_disjunction": 10637, "pure_graphs": 0, "single_valued_graphs": 0,
               "dependent_sums": 0, "w_types": 0, "m_types": 0, "recursion_uniqueness": 0, "family_extensionality": 0,
               "set_images": 19460, "closed_class_stages": 9128,
               "type_conditionals": 4821, "unordered_set_pair": 1703, "universal_class_tightness": 2458,
               "kuratowski_injectivity": 3235, "universal_class_cardinality": 4819,
               "universal_class_size": 3293, "cardinal_bounds": 4565, "empty_recursion_approximation": 2381,
               "projection_sets": 4241, "proper_universe": 2928, "regularity": 3967,
               "family_models": 5103, "class_preuniverses": 4864,
               "universe_height": 6585, "cardinal_aleph_powers": 4966, "cardinal_induction_cases": 5821,
               "cardinal_successor": 10760, "cardinal_cofinality": 3169, "cardinal_regular": 6472,
               "ordinal_comparison": 8366 + 547,
               "proper_classes": 4690,
               "class_induction": 6902,
               "universal_class_not_cardinal": 7664,
               "universal_class_inductive": 2599,
               "universe_ordinals": 31115,
               "universe_is_a_stage": 20699,
               "empty_set": 4055,
               "binary_intersection": 5350,
               "class_of_ordinals": 6150,
               "ordinal_successor": 26776,
               "intensionality": 2168,
               "omega_inductive": 3184,
               "ordinals_inductive": 2771,
               "recursion_coherence": 21674 + 11705,
               "von_neumann_hierarchy": 16382,
               "union_closure": 13636,
               "omega_ordinal": 10362,
               "stage_equations": 10764,
               "stage_functions": 17439,
               "set_rank": 16844,
               "dependent_products": 19708,
               "omega_cardinal": 37458,
               "recursion_approximations": 11202 + 22173,
               "ordinal_sums": 17067 + 11451,
               "ordinal_products": 9974 + 16597,
               "ordinal_powers": 16698,
               "ordinal_limits": 6816,
               "alephs": 12006 + 1173,
               "class_injection_bounds": 10126,
               "cardinal_cantor": 9380,
               "cardinal_products": 12201,
               "cardinal_sums": 20298,
               "exhaustion_by_rank": 11069,
               "cardinal_infinite_squares": 17476,
               "cardinal_powers": 23149,
               "cardinal_power_laws": 17448,
               "cardinal_hausdorff": 12123,
               "cardinal_cofinality_laws": 19580,
               "size_induction": 17171,
               "closed_classes": 13150 + 16907,
               "inaccessible_cardinals": 22388,
               "sizes_by_global_choice": 35295,
               "universal_class_closure": 4428,
               "power_and_union_members": 3948,
               "union_from_tarski": 3680,
               "family_evaluation": 3182}
# [WHY] Files that share one budget: the SML files of ordinal arithmetic had their common steps in the files on sums and products,
# which the files on powers and limits opened, so only the four together can be compared.
# cardinal_powers.ML had the steps on classes of functions and the inequality of Koenig, now function_classes.mktd1 and koenig_inequality.mktd1,
# and lemmas on squares and cofinality that these files share moved to the files on squares and cofinality.
ONE_BUDGET = [("ordinal_sums", "ordinal_products", "ordinal_powers", "ordinal_limits"),
              ("function_classes", "cardinal_powers", "koenig_inequality", "cardinal_power_laws", "cardinal_hausdorff",
               "cardinal_infinite_squares", "cardinal_cofinality", "cardinal_cofinality_laws"),
              # one SML file on the order of sizes and induction on it
              ("cardinal_order", "size_induction"),
              # type_former_models.ML; its size stands under function_types
              ("pure_graphs", "single_valued_graphs", "dependent_sums", "function_types", "w_types", "m_types",
               "recursion_uniqueness", "family_extensionality"),
              ("context_members", "list_derivations", "list_conjunction", "list_disjunction")]
MOVED_FROM = {"universal_class_cardinality": "universe_definitions.ML"}


def text(name):
    with open(os.path.join(THEORIES, name), encoding="utf-8") as f:
        return f.read()


def citing(name):
    """The other .mktd1 files that cite a lemma of the file name."""
    lemmas = re.findall(r"^lemma\s+([A-Za-z0-9_']+)\s*:", text(name), re.M)
    return [other for other in sorted(os.listdir(THEORIES)) if other.endswith(".mktd1") and other != name
            and any(re.search(r"\b%s\b" % re.escape(lemma), text(other)) for lemma in lemmas)]


def size(name):
    """[WHY] The lines that name the used libraries do not count: the budget is about the proofs, and the SML files had none."""
    with open(os.path.join(THEORIES, name), "rb") as f:
        return sum(len(line) for line in f if not line.startswith(b'use "'))


def within_budget(name, budget):
    """The file is not longer than its budget, or the files that share a budget with it are together not longer than theirs."""
    stem = name[: -len(".mktd1")]
    together = next((group for group in ONE_BUDGET if stem in group), None)
    if together:
        return sum(size(f + ".mktd1") for f in together) <= sum(DELETED_SML.get(f, 0) for f in together)
    return size(name) <= budget


def rows():
    for name in sorted(os.listdir(THEORIES)):
        if name.endswith(".mktd1"):
            stem = name[: -len(".mktd1")]
            sml = os.path.join(LIBRARY, stem + ".ML")
            src = size(name)
            if os.path.exists(sml):
                yield name, src, os.path.getsize(sml), ""
            else:
                note = f" (moved from {MOVED_FROM[stem]})" if stem in MOVED_FROM else " (SML file deleted)"
                yield name, src, DELETED_SML.get(stem), note


def main():
    lines = ["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd1_source_sizes.py",
             "The .mktd1 files of program/mktd1/theories/ and the SML library files they translate, in bytes (PLAN 12).",
             "Budget: the .mktd1 file is not longer than the SML file; for a deleted SML file, its size at the deletion.",
             "The files " + "; ".join(", ".join(group) for group in ONE_BUDGET) + " share one budget.",
             "A shared file of general lemmas has no budget of its own; it is counted in the total, with the files citing it.", ""]
    over = []
    total_src = total_sml = 0
    for name, src, sml, note in rows():
        if sml is None:
            total_src += src
            lines.append(f"{name:40} {src:7}   shared, cited by {', '.join(citing(name)) or 'no file'}")
            continue
        total_src += src
        total_sml += sml
        verdict = "OVER BUDGET" if not within_budget(name, sml) else "within budget" if src <= sml else "within a shared budget"
        if not within_budget(name, sml):
            over.append(name)
        percent = f"({100 * src // sml:3}%)" if sml else " " * 6   # 0: the size of the SML file stands under another file
        lines.append(f"{name:40} {src:7} of {sml:7} {percent}  {verdict}{note}")
    if total_sml:
        lines += ["", f"{'total':40} {total_src:7} of {total_sml:7} ({100 * total_src // total_sml:3}%)"]
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
    if "--check" in sys.argv and over:
        sys.exit(1)


if __name__ == "__main__":
    main()
