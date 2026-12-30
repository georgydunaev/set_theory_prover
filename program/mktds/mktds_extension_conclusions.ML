(* program/mktds/mktds_extension_conclusions.ML: in a complete extension of Peano arithmetic a number is a proof of one formula at most. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md. *)
use "mktds/mktds_extension_instances.ML";
structure MKTDSExtensionConclusions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionReflection
    fun place i = List.nth (F.places, i)
    val z = V "z'"
  in
    (* all f, a, c in points. f proves a --> f proves c --> c = a *)
    val proof_has_one_conclusion = rule_induction ("says_proof", [place 0, place 1],
          A.forall (place 2) (oimp (code_truth (number "says_proof" [A.variable (place 0), A.variable (place 2)])) (A.equal (A.variable (place 2)) (A.variable (place 1)))))
      (fn (hxs as [hf, ha], h, ih) =>
        let
          val (f, a) = (element hf, element ha)
          val hz = point_of (Var z)
          val h' = assume (proves_point (f, Var z))
          val goal = eq (Var z) a
          fun proofs premises = List.filter (fn (_, th) => case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_says_proof" | _ => false) premises
          val th = by_rules hxs goal h (fn {points = ps, premises, equations, ...} =>
            by_rules (hz :: hxs @ ps) goal h' (fn {points = ps', premises = premises', equations = equations', ...} =>
              let
                val hs = hz :: hxs @ ps @ ps'
                (* |- s = t, from |- u = v: one of the equations between the parts of u and v *)
                fun part_of e (s, t) = case List.find (fn e => concl e = eq s t orelse concl e = eq t s) (solve hs e) of
                    SOME e => if concl e = eq s t then e else sym e | NONE => raise MKTDS "proof_has_one_conclusion: no equation"
                val e = trans (sym (equation_of equations f)) (equation_of equations' f)      (* the two forms of f; Clash if the rules differ *)
              in case (proofs premises, proofs premises') of
                   ((less_, first) :: _, (_, first') :: _) =>              (* detachment: f has a part that proves b --> a, and b' --> c *)
                     let
                       val [u, i] = arguments_of first
                       val [u', i'] = arguments_of first'
                       val same = part_of e (u', u)
                       val th = ih (List.map (point hs) [u, i], less_, first)
                     in part_of (impE (at_points th [point hs i']) (move (fn w => proves_point (w, i')) same first')) (Var z, a) end
                 | _ => part_of e (Var z, a) end))
        in allInI z points (impI (concl h') th) end
      | _ => raise MKTDS "proof_has_one_conclusion")
  end
end;
