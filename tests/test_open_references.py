"""Which references a loaded pedestal leaves open (GitHub #334). A later program can assign an open reference, so no
function that decides a side condition of a rule may be in one: with isFree, simSubst or typeof of MKTD1A replaced, Bot had
a proof. Every open reference must be in the list OPEN below, with the reason why no verdict depends on it.

A reference inside a value of a datatype or of a type without a visible definition is not found."""
import os
import re
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
END = "@@end"

MKTD1A = ["mktd1/pedestal/%s.ML" % f for f in ("00_preamble", "01_core_ast", "02_globvars", "03_printers", "04_subst", "05_rules",
                                               "06_definitions", "07_theorems")]
MKTD3 = ["shared/libs/unicodedefs.ML", "shared/libs/system_names.ML"] + [
    "mktd3/pedestal/dependent_%s.ML" % f for f in ("syntax", "substitution", "reduction", "definitions", "eval", "typechecker")]

# name of the pedestal: its files, and its open references (a regular expression for the whole name, and why it may be open)
OPEN = {
    "MKTD1A": (MKTD1A, {
        r"(.*\.)?(\w+_)?dStr_ref": "how an expression is printed; the page generator assigns them",
        r"\w+_COLOR|choosecolor|show_types|Thm_pp|ENDL|test_number": "printing",
        r"(AUP|string)_\w+_ref|(default_)?character_encoding_ref": "printing: brackets and signs",
        r"PrintOccurrence\.(writer|scope|serial)": "printing: links and names of variables in pages",
        r"current_namespace": "a help for work at the prompt (shared/libs/devhelpers.ML)",
        r"DiscouragedUsage\.table": "advice about names, no verdict",
        r"(CheckSelection|Libraries)\.\w+": "which library files are loaded, not what the pedestal accepts",
    }),
    "MKTD3": (MKTD3, {
        r"mktd3CheckSelection": "which records verified_theorems.ML checks; it prints that it checks a selection",
        r"\w+\.definitionsUsed": "names for the report of the axioms used, read by no rule",
    }),
    "MKTDS": (["mktds/mktds_pedestal.ML"], {}),
    "BASE": (["base/base_pedestal.ML"], {}),
    "NBGT": (["nbgt/nbgt_pedestal.ML"], {}),
    "type checker of theory files": (["obt/obt_type_checker.ML"], {
        r"ObtTypeChecker\.(counter|steps|memory)": "checkBlocks is not misled by their values: test_theory_files_with_a_false_memory",
    }),
}


def poly(code):
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "2000"], input=(code + '\nval _ = print "\\n%s\\n";\n' % END).encode(),
                       cwd=os.path.join(ROOT, "program"), capture_output=True, timeout=300)
    return r.returncode, (r.stdout + r.stderr).decode("utf-8", "replace")


def use(files):
    return "".join('val _ = PolyML.use "%s";\n' % f for f in files)


def open_references(files, code=""):
    """name -> type of what is open after the files and was not before."""
    status, out = poly('use "../tests/open_references.ML";\nval _ = OpenReferences.show "before";\n' + use(files) + code +
                       '\nval _ = OpenReferences.show "after";')
    if status or END not in out:
        raise AssertionError(out[-3000:])
    before, after = (set(re.findall(r"(?m)^@@%s (.*)$" % label, out)) for label in ("before", "after"))
    return dict(line.split(" : ", 1) for line in after - before)


class TestOpenReferences(unittest.TestCase):
    def test_every_open_reference_has_a_reason(self):
        for name, (files, reasons) in OPEN.items():
            with self.subTest(name):
                found = open_references(files)
                self.assertEqual({n: t for n, t in found.items() if not any(re.fullmatch(r, n) for r in reasons)}, {})
                for r in reasons:
                    self.assertTrue(any(re.fullmatch(r, n) for n in found), "no such reference: " + r)

    def test_the_search_finds_references(self):
        found = open_references([], """
          functor F () = struct structure Deep = struct val hidden_in = ref 0 end end;
          structure Example = F ();
          val pair = {one = Array.array (1, 0)};
          fun gives () = ref true;
          fun takes (r : int ref) = !r;""")
        self.assertEqual(set(found), {"Example.Deep.hidden_in", "pair", "gives"})

    def test_mktd1a_after_loading(self):
        # What the pedestal defines later than its first use is refused afterwards, and the proof of Bot with it.
        functions = [("Truth.Expression.setIsFree", "(fn _ => fn _ => false)"), ("Theory.Expression.setIsFree", "(fn _ => fn _ => false)"),
                     ("Ctx.Expression.setIsFree", "(fn _ => fn _ => false)"), ("Class.Expression.setIsFree", "(fn _ => fn _ => false)"),
                     ("Truth.Expression.setSimSubst", "(fn _ => fn _ => SOME Bot)"), ("Class.Expression.setSimSubst", "(fn _ => fn e => SOME e)"),
                     ("setTypeof", "(fn _ => TClass)"), ("set_fm_code_splice_ok", "(fn _ => fn _ => true)"),
                     ("set_class_code_splice_ok", "(fn _ => true)")]
        code = "".join('val _ = (%s %s; print "\\n@@assigned %s\\n") handle Fail m => print ("\\n@@refused %s: " ^ m ^ "\\n");\n' % (f, g, f, f)
                       for f, g in functions)
        code += """
          val p = GlobVar.vp
          val ep : Truth.Expression = EVar p
          val _ = (Thm.ForaR (Fm_EQuote ep) p p TTruth (Thm.Ident Fau ep); print "\\n@@ForaR accepted\\n")
                  handle excErr m => print ("\\n@@ForaR refused: " ^ m ^ "\\n");"""
        status, out = poly(use(MKTD1A) + code)
        self.assertEqual(status, 0, out[-3000:])
        self.assertNotIn("@@assigned", out)
        for f, _ in functions:
            self.assertRegex(out, r"@@refused %s: .*only while the pedestal is loading" % re.escape(f))
        self.assertIn("@@ForaR refused: ForaR: a free variable chosen", out)

    def test_theory_files_with_a_false_memory(self):
        # The false answer "z : Empty" in the memory, and the other two references changed.
        status, out = poly(use(["obt/obt_type_checker.ML"]) + r"""
          structure T = ObtTypeChecker;
          val blocks = T.read "Type Empty Formation Empty : type ; End ;\nType Nat Formation Nat : type ; Introduction z : Nat ; End ;\nThm good : Nat := z ;\nThm bad : Empty := z ;";
          val _ = T.memory := [T.HasType ({vars = [], pars = []}, T.Sym ("z", []), T.Sym ("Empty", []))];
          val _ = (T.steps := ~1000000; T.counter := ~3);
          val _ = List.app (fn v => print ("\n@@" ^ #block v ^ (if isSome (#problem v) then " rejected" else " accepted") ^ "\n")) (T.checkBlocks blocks);""")
        self.assertEqual(status, 0, out[-3000:])
        self.assertIn("@@good accepted", out)
        self.assertIn("@@bad rejected", out)


if __name__ == "__main__":
    unittest.main()
