#!/usr/bin/env python3
"""
Unit and Round-Trip Test Suite for Colorless ANSII Formula Lexer and Parser (Issue #59)
Tests `program/mktd1/ansii_parser.ML` under Poly/ML:
  1. No compiler pragmas in the library module.
  2. Whitespace-delimited `" in "` and `" notin "` tokenisation vs. identifiers containing `"in"`
     (`isIndClass`, `injective`, `Inter`, `iota`, `in_var`).
  3. Off-by-One invariant (`Class.Expression`, `Class.Expre`, `Truth.Expression`, `Truth.Expre`, `Fm_Expre`)
     and default `Class` sort in quantifiers and class comprehensions `{x | phi(x)}`.
  4. Round-trip printing and parsing to alpha-equivalent AST expressions across `MKTD1A-theory`
     axioms, definitions, quantifiers, and binders (`forall`, `exists`, `exists!`, `!`, `{x | ...}`, `iota`, `eps`).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
ANSII_PARSER_ML = os.path.join(PROGRAM_DIR, "mktd1/ansii_parser.ML")


class TestAnsiiParser(unittest.TestCase):

    def test_ansii_parser_file_exists(self):
        self.assertTrue(os.path.isfile(ANSII_PARSER_ML), f"Missing {ANSII_PARSER_ML}")
        with open(ANSII_PARSER_ML, encoding="utf-8") as f:
            text = f.read()
        self.assertNotIn("PolyML.use", text, "Library module mktd1/ansii_parser.ML must not embed PolyML.use")
        self.assertIn("signature ANSII_PARSER", text)
        self.assertIn("structure AnsiiParser :> ANSII_PARSER", text)

    def test_whitespace_padded_in_and_notin_in_generators_and_parser(self):
        with open(ANSII_PARSER_ML, "r", encoding="utf-8") as f:
            parser_src = f.read()
        self.assertIn('" in "', parser_src)
        self.assertIn('" notin "', parser_src)

        html_gen = os.path.join(PROGRAM_DIR, "mktd1/site/mktd1_linked_text.ML")
        with open(html_gen, "r", encoding="utf-8") as f:
            html_src = f.read()
        self.assertIn('" in "', html_src)
        self.assertIn('" notin "', html_src)

    def test_polyml_ansii_lexer_parser_and_alpha_roundtrip(self):
        sml_script = r"""
PolyML.use "mktd1/pedestal/00_preamble.ML";
PolyML.use "mktd1/pedestal/01_core_ast.ML";
PolyML.use "mktd1/pedestal/02_globvars.ML";
PolyML.use "mktd1/pedestal/03_printers.ML";
PolyML.use "mktd1/pedestal/04_subst.ML";
PolyML.use "shared/libs/display_name.ML";
PolyML.use "mktd1/ansii_parser.ML";

fun assertTrue (name: string) (cond: bool) : unit =
  if cond then print ("[PASS] " ^ name ^ "\n")
  else (print ("[FAIL] " ^ name ^ "\n"); OS.Process.exit OS.Process.failure);

(* 1. Strip ANSI escape sequences and tokenize whitespace-delimited in / notin vs identifiers *)
val colored = "\027[0;91m(x in isIndClass)\027[0m /\\ (y notin Inter(A))";
val stripped = AnsiiParser.stripAnsi colored;
val _ = assertTrue "stripAnsi removes escape sequences" (stripped = "(x in isIndClass) /\\ (y notin Inter(A))");

val toks = AnsiiParser.tokenize "forall(x:Class), (x in injective) -> (x notin iota(y, (y = x)))";
val hasTokIn = List.exists (fn t => t = AnsiiParser.TOK_IN) toks;
val hasTokNotin = List.exists (fn t => t = AnsiiParser.TOK_NOTIN) toks;
val hasIdentInjective = List.exists (fn t => t = AnsiiParser.TOK_IDENT "injective") toks;
val _ = assertTrue "tokenize distinguishes in/notin from identifiers containing 'in'"
          (hasTokIn andalso hasTokNotin andalso hasIdentInjective);

(* 2. Round-trip printing and parsing of MKTD1A-theory formulas and class expressions *)
val vx = GlobVar.vx;
val vy = GlobVar.vy;
val vz = GlobVar.vz;
val vA = GlobVar.vA;
val vB = GlobVar.vB;

val pairAB = COPair (EVar vA, EVar vB);
val set1 = EInject (CHSymClass "set1" []);
val projector = EInject (CHSymClass "pr" [set1, pairAB]);
val _ = List.app (fn term => assertTrue "round-trip coordinate operator"
          (AnsiiParser.parseClassExpression (AnsiiParser.printAnsiiClass term) = term))
          [projector, CPr1 pairAB, CPr2 pairAB, EInject (CHSymClass "TaggedElement" [EVar vx, set1])];
val _ = assertTrue "curried tag projection" (AnsiiParser.parseClassExpression "pr(set1)((A,B))" = projector);

val fmIn = EInject (HP (TpIn (EVar vx, EVar vA)));
val strIn = AnsiiParser.printAnsiiTruth fmIn;
val _ = assertTrue "printAnsiiTruth emits whitespace-delimited ' in '" (strIn = "(x in A)");
val _ = assertTrue "round-trip (x in A)" (AnsiiParser.alphaEqTruth (AnsiiParser.parseTruthExpression strIn, fmIn));

(* Not-in sugar ~(x in A) *)
val fmNotInParsed = AnsiiParser.parseTruthExpression "(x notin A)";
val fmNotInExpected = EInject (HP (TpNeg fmIn));
val _ = assertTrue "parse (x notin A) desugars to ~(x in A)"
          (AnsiiParser.alphaEqTruth (fmNotInParsed, fmNotInExpected));

(* Extensionality axiom schema in MKTD1A-theory *)
val fmExt =
  AnsiiParser.parseTruthExpression
    "forall(A:Class), forall(B:Class), ((forall(x:Class), ((x in A) <-> (x in B))) -> (A = B))";
val strExt = AnsiiParser.printAnsiiTruth fmExt;
val fmExtRound = AnsiiParser.parseTruthExpression strExt;
val _ = assertTrue "round-trip Extensionality formula"
          (AnsiiParser.alphaEqTruth (fmExt, fmExtRound));

(* Alpha-equivalence across renamed bound variables *)
val fmAlpha1 = AnsiiParser.parseTruthExpression "forall(x:Class), exists(y:Class), (x in y)";
val fmAlpha2 = AnsiiParser.parseTruthExpression "forall(u:Class), exists(v:Class), (u in v)";
val fmAlphaDiff = AnsiiParser.parseTruthExpression "forall(u:Class), exists(v:Class), (v in u)";
val _ = assertTrue "alphaEqTruth equates renamed bound variables"
          (AnsiiParser.alphaEqTruth (fmAlpha1, fmAlpha2));
val _ = assertTrue "alphaEqTruth rejects non-equivalent formulas"
          (not (AnsiiParser.alphaEqTruth (fmAlpha1, fmAlphaDiff)));

(* Class comprehension {x | phi(x)} with default Class variable sort (FACTBOOK fact 2) *)
val clsEmpty = AnsiiParser.parseClassExpression "{x | Bot}";
val clsEmptyAlpha = AnsiiParser.parseClassExpression "{y | F}";
val strClsEmpty = AnsiiParser.printAnsiiClass clsEmpty;
val _ = assertTrue "class comprehension alpha-equivalence {x | Bot} == {y | F}"
          (AnsiiParser.alphaEqClass (clsEmpty, clsEmptyAlpha));
val _ = assertTrue "round-trip class comprehension"
          (AnsiiParser.alphaEqClass (AnsiiParser.parseClassExpression strClsEmpty, clsEmpty));

(* Binders: exists!, !, iota, eps, and Grothendieck Universe predicates *)
val fmUniq = AnsiiParser.parseTruthExpression "(exists!(x:Class), (x = EmptySet)) /\\ (!(z:Class), (z in V))";
val fmUniqRound = AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth fmUniq);
val _ = assertTrue "round-trip exists! and ! binders"
          (AnsiiParser.alphaEqTruth (fmUniq, fmUniqRound));

val clsDesc = AnsiiParser.parseClassExpression "((iota x, (x = EmptySet)), (eps y, (y in V)))";
val clsDescRound = AnsiiParser.parseClassExpression (AnsiiParser.printAnsiiClass clsDesc);
val _ = assertTrue "round-trip iota and eps descriptors inside ordered pair"
          (AnsiiParser.alphaEqClass (clsDesc, clsDescRound));

val fmUniv = AnsiiParser.parseTruthExpression
  "((V transitive) /\\ (isHereditary(V) /\\ (isPowerful(V) /\\ (isPairful(V) /\\ (isTight(V) /\\ (V universe))))))";
val _ = assertTrue "distinct postfix universe predicates"
  (not (AnsiiParser.alphaEqTruth
    (AnsiiParser.parseTruthExpression "(U universe)", AnsiiParser.parseTruthExpression "(U class-universe)")));
val split = AnsiiParser.parseTruthExpression "((U universe) <-> ((U class-universe) /\\ (U set)))";
val _ = assertTrue "round-trip universe definition"
  (AnsiiParser.alphaEqTruth (split, AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth split)));
val fmUnivRound = AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth fmUniv);
val _ = assertTrue "round-trip Grothendieck universe postfix predicates"
          (AnsiiParser.alphaEqTruth (fmUniv, fmUnivRound));

(* Off-by-One AST sort constructors: parseClassExpre, parseTruthExpre, parseFmExpre *)
val _ = AnsiiParser.parseClassExpre "{x | (x in V)}";
val _ = AnsiiParser.parseTruthExpre "(EmptySet in V)";
val _ = AnsiiParser.parseFmExpre "(EmptySet in V)";
(* CIF ... FI parses to the polymorphic EIf, the constructor the rule IfDef is stated for *)
val _ = assertTrue "CIF..THEN..ELSE..FI parses to EIf"
  (case AnsiiParser.parseClassExpression "CIF (x in A) THEN A ELSE V FI" of
     EIf _ => true | _ => false);
val fmMap = AnsiiParser.parseTruthExpression "g:V -> B /\\ g injective";
val _ = assertTrue "round-trip ClassMap g:V -> B"
  (AnsiiParser.alphaEqTruth (fmMap, AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth fmMap)));
val fmParenClass = AnsiiParser.parseTruthExpression "({y | y in B}) in V";
val _ = assertTrue "parse class relation with parenthesized comprehension LHS"
  (AnsiiParser.alphaEqTruth (fmParenClass, AnsiiParser.parseTruthExpression "{y | y in B} in V"));
val () = AnsiiParser.declareOperator ("Succ", false, 1);
val () = AnsiiParser.declarePredicate ("isNatModel", false, 1);
val () = AnsiiParser.declarePredicate ("semi-singleton", true, 1);
val () = AnsiiParser.declarePredicate ("sss", true, 2);
val fmDecl = AnsiiParser.parseTruthExpression "isNatModel(M) /\\ (s semi-singleton) /\\ (s sss Succ(n))";
val _ = assertTrue "round-trip declared TpSymbol and CpSymbol heads"
  (AnsiiParser.alphaEqTruth (fmDecl, AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth fmDecl)));
val _ = print "[ALL ANSII PARSER TESTS PASSED]\n";
"""
        proc = subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_script.encode("utf-8"),
            cwd=PROGRAM_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=100,
            check=False,
        )
        out = proc.stdout.decode("utf-8", errors="replace")
        err = proc.stderr.decode("utf-8", errors="replace")
        self.assertEqual(proc.returncode, 0, f"Poly/ML execution failed:\nSTDOUT:\n{out}\nSTDERR:\n{err}")
        self.assertIn("[ALL ANSII PARSER TESTS PASSED]", out, f"Missing pass marker:\n{out}")


if __name__ == "__main__":
    unittest.main()
