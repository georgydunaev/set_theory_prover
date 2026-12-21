(**
  set_theory_prover/tools/mktd3_axiom_footprint.ML
  Generates docs/generated/MKTD3_AXIOM_FOOTPRINT.txt: which postulates of the MKTD3-system
  context (VerifiedTheorems.globalTheoremContext) each Derived theorem rests on.
  GitLab #8079.

  Regenerate (from the repository root):
    poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null
**)

val _ = PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML"; val _ = PolyML.use "program/mktd3/kernel/dependent_syntax.ML";
val _ = PolyML.use "program/mktd3/kernel/dependent_eval.ML";
val _ = PolyML.use "program/mktd3/kernel/dependent_typechecker.ML";
val _ = PolyML.use "program/mktd3/library/verified_theorems.ML";

local
  open VerifiedTheorems
  (* [WHY] the lines are collected and written at the end: a run stopped by its time limit leaves the last report as it was *)
  val lines = ref ([] : string list)
  fun w s = lines := s :: !lines
  val derived = List.filter (fn th => proofKind th = Derived) allTheorems
  fun mem x xs = List.exists (fn y => y = x) xs
  fun union (xs, acc) = List.foldl (fn (x, a) => if mem x a then a else a @ [x]) acc xs
  (* [WHY] once for each theorem: it goes through all the proofs that the theorem rests on *)
  val postulatesOf = List.map (fn th => (th, irreducibleAxiomsUsed th)) derived
  val used = List.foldl (fn ((_, cs), acc) => union (cs, acc)) [] postulatesOf
  fun users c = List.map #1 (List.filter (fn (_, cs) => mem c cs) postulatesOf)
  val pure = List.filter (fn (_, cs) => null cs) postulatesOf
  val k = countProofKinds ()
  val ctxPost = List.filter (fn (n, _) => startsWithAx n orelse startsWithDef n)
                            globalTheoremContext
in
  val _ = w "GENERATED FILE - do not edit by hand."
  val _ = w "Source: program/mktd3/library/verified_theorems.ML (globalTheoremContext, eliminablePostulates, allTheorems)"
  val _ = w "Generator: tools/mktd3_axiom_footprint.ML"
  val _ = w "Regenerate: cd /botworkspace/set_theory_prover && poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null"
  val _ = w ""
  val _ = w ("Theorem records: " ^ Int.toString (#total k) ^ " (Derived " ^ Int.toString (#derived k) ^
             ", Definitional " ^ Int.toString (#definitional k) ^ ", Axiomatic " ^ Int.toString (#axiomatic k) ^ ")")
  val _ = w ("Derived theorems using no postulate at all: " ^ Int.toString (List.length pure) ^
             " of " ^ Int.toString (List.length derived))
  val _ = w ("Postulates (ax_/def_) declared in context: " ^ Int.toString (List.length ctxPost))
  val _ = w ""
  val _ = w ("Class-theory axioms postulated in " ^ nameMKTD3 ^ " (mktdAxiomTable; all in the core, docs/reference/extensions.txt):")
  val _ = List.app (fn (n, m1, note) => w ("  " ^ n ^ (" = " ^ nameMKTD1 ^ " ") ^ m1 ^ ": " ^ note)) mktdAxiomTable
  val _ = w ""
  val _ = w (nameMKTD1 ^ " kernel axiom rules and their " ^ nameMKTD3 ^ " counterparts (mktd1AxiomRules):")
  val _ = List.app (fn (r, c) => w ("  " ^ r ^ " -> " ^ c)) mktd1AxiomRules
  val _ = w ""
  val _ = w "Eliminable postulates (closed proof from the remaining context, re-checked at load time):"
  val _ = List.app (fn (n, _) => w ("  " ^ n)) eliminablePostulates
  val _ = w ""
  val _ = w ("Other postulates of " ^ nameMKTD3 ^ " (mktd3PostulateTable; kind, then note):")
  val _ = List.app (fn (n, kind, note) => w ("  " ^ n ^ " [" ^ kind ^ "]: " ^ note)) mktd3PostulateTable
  val _ = w ""
  val _ = w "Irreducible postulates used by Derived theorems (kind, count, then theorem names):"
  fun kindOf c = case postulateClass c of SOME k => k | NONE => "unclassified"
  val _ = List.app (fn c =>
            let val us = users c in
              w ("  " ^ c ^ " [" ^ kindOf c ^ "] (" ^ Int.toString (List.length us) ^ "): " ^
                 String.concatWith ", " (List.map #name us))
            end) used
  val _ = w ""
  (* [WHY] #8114: a reader must see which MKTD3 results are theorems of MKTD1 outright. *)
  val assumedUsers = List.map #1 (List.filter (fn (_, cs) => List.exists (fn c => kindOf c = "theorem") cs) postulatesOf)
  val _ = w ("Derived theorems that use only class-theory axioms, logic and the type Nat: " ^
             Int.toString (List.length derived - List.length assumedUsers) ^ " of " ^ Int.toString (List.length derived))
  val _ = w (("Derived theorems that also use a theorem of " ^ nameMKTD1 ^ " assumed in " ^ nameMKTD3 ^ " (kind 'theorem'): ") ^
             Int.toString (List.length assumedUsers))
  val _ = List.app (fn th => w ("  " ^ #name th)) assumedUsers
  val _ = w ""
  val _ = w "Registered definitions unfolded by conversion (DependentEval.definitionTable),"
  val _ = w "with the theorem records whose check unfolds them:"
  fun defsOf th =
    (DependentEval.definitionsUsed := [];
     ignore (verifyTheorem th);
     !DependentEval.definitionsUsed)
  val defUse = List.map (fn th => (#name th, defsOf th)) allTheorems
  val _ = List.app (fn d =>
            let
              val n = DependentEval.definitionName d
              val us = List.filter (fn (_, ds) => mem n ds) defUse
            in
              w ("  " ^ n ^ " (" ^ Int.toString (List.length us) ^ "):" ^
                 (if null us then "" else " " ^ String.concatWith ", " (List.map #1 us)))
            end) (DependentEval.definitionTable ())
  val _ = w ""
  val _ = w "Declared but unused by any Derived theorem:"
  val _ = List.app (fn (n, _) =>
            if mem n used orelse List.exists (fn (m, _) => m = n) eliminablePostulates then ()
            else w ("  " ^ n)) ctxPost
  val _ = let val out = TextIO.openOut ("docs/generated/" ^ nameMKTD3 ^ "_AXIOM_FOOTPRINT.txt")
          in List.app (fn s => TextIO.output (out, s ^ "\n")) (List.rev (!lines)); TextIO.closeOut out end
  val _ = print ("Wrote docs/generated/" ^ nameMKTD3 ^ "_AXIOM_FOOTPRINT.txt\n")
end;
