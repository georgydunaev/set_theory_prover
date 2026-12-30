(* The conjunction and the disjunction of a written list have the codes that ListConjunctionCode and ListDisjunctionCode give, GitHub #40.

   SyntaxListEncodingKit.agreement c n proves, for the connective c and the length n,
     if Enc(f1), ..., Enc(fn) are codes of formulas, then the code of the connective of [f1,...,fn] is the value at <Enc(f1),...,Enc(fn)>.
   [WHY] One proof for each length: the length of a written list is no term, so no formula speaks of all lengths. That the codes of the
   members are codes of formulas is a premise, because f1, ..., fn are variables here; for a given formula it is proved by formulaMember.
   Statements of F only: Enc is reflective. *)
use "mktd1/library/syntax_encoding.ML";
use "mktd1/library/syntax_list_connectives.ML";
use "mktd1/theories/list_conjunction.mktd1";
use "mktd1/theories/list_disjunction.mktd1";
structure SyntaxListEncodingKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxEncodingKit SyntaxListKit SyntaxListLawKit
  fun subject m = #1 (dest_in (concl m))
  fun formulas ts = conjAll (map (fn t => In t formulaCodes) ts)
  (* for n codes of formulas x1, ..., xn: the value at their list, with the symbols ConjunctionCode and EmptyConjunctionCode written out *)
  fun writtenValue ({word,more,...} : connective) {codeEmpty,codeLonger,...} n =
    let
      fun unfolded name ts th = eqTrans th (lift (gl_of th) (unf (PedestalDefinitions.lookup_cert ("def_" ^ name ^ "_code")) ts))
      val vs = List.tabulate (n,fn _ => DefGen.fresh_var ())
      fun value gl [] = (lift gl (unfolded ("empty_" ^ word) [] codeEmpty),lift gl emptyContextFact)
        | value gl (xF :: rest) =
            let val (e,lC) = value gl rest
                val first = use (allE codeLonger [subject xF,subject lC]) (both xF lC)
                val (left,_) = dest_eq (concl first)
                val rest = #2 (dest_eq (concl e))
            in (unfolded word [subject xF,rest] (rw e (Eq left (more (subject xF,rest))) first),longerContextFact xF lC) end
      val th = if n = 0 then #1 (value [] [])
               else suppose [] (formulas (map EVar vs)) (fn h => #1 (value (gl_of h) (splitAnd n h)))
    in DefGen.close_foralls vs th end
  fun listOf ts = List.foldr pr emp ts
  (* |- forall (f : Fm). phi  from  |- phi *)
  fun allFormulas f th = Thm.ForaR (Fm_EQuote (concl th)) f f TTruth_Expression th
  (* a = c, b = c  ==>  a = b, at terms with Enc *)
  val (va,vb,vc) = (vari "a",vari "b",vari "c")
  val sameValue = DefGen.close_foralls [va,vb,vc]
    (suppose [] (Eq (EVar va) (EVar vc)) (fn first => suppose (gl_of first) (Eq (EVar vb) (EVar vc)) (fn second =>
      eqTrans (at first second) (eqSym second))))
in
  fun agreement (c : connective,laws,written) n =
    let
      val names = List.tabulate (n,fn i => vari (if i = 0 then "phi" else if i = 1 then "psi" else "chi" ^ Int.toString (i - 1)))
      val members = map (encFormula o EAnti o EVar) names
      val whole = encFormula (EInject (HP (written (map (EAnti o EVar) names))))
      val coded = evaluateBut members whole
      val value = atCodes (writtenValue c laws n) members
      val (_,code) = dest_eq (concl coded)
      fun equal th = use (use (atCodes sameValue [whole,listCode c (listOf members),code]) (lift (gl_of th) coded)) th
      val th = if n = 0 then equal value else suppose [] (formulas members) (fn h => equal (use value h))
    in List.foldr (fn (f,th) => allFormulas f th) th names end
  val conjunctions = (conjunctionOfLists,conjunctionLaws,TpConj)
  val disjunctions = (disjunctionOfLists,disjunctionLaws,TpDisj)
  (* [WHY] the short lengths, so that a change of the codes of written lists is found at once *)
  val _ = List.app (fn n => (ignore (agreement conjunctions n); ignore (agreement disjunctions n))) [0,1,3,4]
end
end;
val thm_code_of_written_conjunction = DefGen.verify "thm_code_of_written_conjunction"
  (SyntaxListEncodingKit.agreement SyntaxListEncodingKit.conjunctions 2);
val thm_code_of_written_disjunction = DefGen.verify "thm_code_of_written_disjunction"
  (SyntaxListEncodingKit.agreement SyntaxListEncodingKit.disjunctions 2);

(* [WHY] As in syntax_codes.ML: what a context derives about a list must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT o Mktd1Reader.theorem)
  ["thm_derivable_list_cut","thm_derivable_list_conjunction","thm_derivable_from_list_conjunction","thm_derivable_empty_list_conjunction",
   "thm_derivable_longer_list_conjunction","thm_derivable_one_member_conjunction","thm_derivable_smaller_list_conjunction",
   "thm_derivable_list_disjunction","thm_derivable_from_list_disjunction","thm_derivable_from_empty_list_disjunction",
   "thm_derivable_from_longer_list_disjunction","thm_derivable_one_member_disjunction","thm_derivable_larger_list_disjunction"];
