(* tests/mktd1a_codes_cases.ML: the equations for codes of formulas (rule EncAx of the pedestal), for test_mktd1a_checker.py. One for each
   former, at small trees that differ from each other. Codes.write FILE writes for each a line with the former, a tab, the proof for the checker,
   a tab, and the formula that the pedestal states, as the checker has to print it. *)
structure Codes =
struct
local
  open Mktd1aProofWords
  val vx = vari "x'2"      (* a name of several characters: the code of a name goes through them all *)
  fun class a = EVar (vari a)
  (* trees for the letters of an equation: each letter another one *)
  fun formulaAt k = EInject (HP (TpIn (class ("a" ^ Int.toString k), class "b")))
  fun termAt k = class ("c" ^ Int.toString k)
  (* the equation without its quantifiers over trees, and the scope that gives the trees *)
  fun opened k l (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), f)))))) =
        opened (k + 1) ((if ty = TTruth_Expression then Code (nameOf v, formulaAt k, Scope (0, [])) else TermCode (nameOf v, termAt k, Scope (0, []))) :: l) f
    | opened _ l f = (l, f)
  fun argumentsOf former =
    case former of
      "and" => [("1", []), ("3", [])] | "or" => [("1", []), ("2", [])]
    | "operator" => [("def_power_class", []), ("def_empty_set", []), ("def_dunaev_ordered_pair", [])]
    | "predicate" => [("def_subclass", []), ("def_is_set", [])]
    | "class_binder" => [("def_description_binder", [vx])]
    | "formula_binder" => [("def_exists_unique_binder", [vx]), ("def_at_most_one_binder", [vx])]
    | _ =>
      if List.exists (fn w => w = former) ["variable", "formula_variable", "forall", "exists", "comprehension", "set_epsilon", "class_epsilon"] then [("", [vx])]
      else if List.exists (fn w => w = former) ["class_substitution", "formula_substitution", "class_let", "formula_let"] then [("class", [vx]), ("formula", [vx])]
      else [("", [])]
  fun equation former (name, vars) =
    let val (l, f) = opened 1 [] (mk_anti (#2 (parts (EncAx_Stmt_Expression former name vars))))
    in (made (codeOf (Scope (0, l)) f), formula l f) end
in
  fun write file =
    let
      val out = TextIO.openOut file
      fun line former a =
        let val (p, f) = equation former a
        in TextIO.output (out, former ^ "\t" ^ words p ^ "\t" ^ show f ^ "\n") end
      (* the proof as text, without shared nodes *)
      and words i = String.concat (List.map (fn p => words p ^ " ") (ProofWords.partsOf i)) ^ ProofWords.wordOf i
    in List.app (fn former => List.app (line former) (argumentsOf former)) enc_formers; TextIO.closeOut out end
end
end;
