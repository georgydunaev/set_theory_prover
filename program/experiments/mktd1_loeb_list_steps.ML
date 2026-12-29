(* The closed formulas by which a list proves its own premise DerivesClosure, GitHub #111 (plan 10, step 6).

   Löb's theorem for a list l asks that l proves "DerivesClosure(ContextMembers(l))". DerivesClosure(a) says that some closed formulas are
   provable from a, put together by definitions. Here T proves, for each definition X in it,
     X(a), if the closed formulas and the parts of X are provable from a, or true for a,
   and for each closed formula with the code p, whose form with pairs is w,
     p is provable from a, if w is.
   These are again closed formulas, and D1 proves them from l. That each w is provable from l is provable from l by D3
   (thm_provable_is_provable), and so l proves DerivesClosure(ContextMembers(l)): mktd1_loeb_list.ML.
   [WHY] w and not p in the premise: the code term of w, which D3 speaks about, is the code of the class term w, and not that of the constants in p.
   [WHY] Loaded after the library and before the list is made: the definitions and axioms in these proofs belong to the list. *)
use "experiments/mktd1_closure_list_kit.ML";

structure LoebListSteps =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxEncodingKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxPremiseKit SyntaxProvabilityCodeKit
       SyntaxSchemaKit SyntaxAxiomStepKit SyntaxMemberKit SyntaxDiagonalKit SyntaxLoebKit ClosureListKit
  val va = vari "a"
  fun symbolIn f = case f of EInject (HP (TpSymbol (s,_,_))) => s | _ => err "symbolIn"
  fun distinctOf xs = List.rev (List.foldl (fn (x,seen) => if List.exists (fn y => y = x) seen then seen else x :: seen) [] xs)
in
  val library = List.rev (!SyntaxClosedFormulaKit.proved)
  fun isStep p = List.exists (fn (code,_) => code = p) library
  val sizeBefore = length library

  (* ---- the definitions in DerivesClosure ---- *)
  datatype item = Step of Class.Expression | Group of string
  (* the closed formulas and the definitions with one argument in f *)
  fun itemsIn f = case f of
      EInject (HP (TpConj [a,b])) => itemsIn a @ itemsIn b
    | EInject (HP (TpSymbol ("Provable",_,vals))) => [Step (resolved isStep (List.nth (relationArguments vals,1)))]
    | EInject (HP (TpSymbol (symbol,_,[_]))) => [Group symbol]
    | EInject (HP (TpSymbol (symbol,_,vals))) => itemsIn (rhsOf (unf (certOf symbol) (relationArguments vals)))
    | EInject (HP (TpFora _)) => itemsIn (#2 (dest_impl (concl (allE (Ident Fau f) (map (codeTermOf o codeFact) (namesOf f))))))
    | _ => err "a premise of another form"
  fun relationOf symbol D = EInject (HP (TpSymbol (symbol,false,[lo D])))
  fun itemsOf symbol = distinctOf (itemsIn (rhsOf (unf (certOf symbol) [EVar va])))
  (* the definitions, each one after those in it *)
  val groups =
    let
      val found = ref ([] : (string * item list) list)
      fun visit symbol = if List.exists (fn (s,_) => s = symbol) (!found) then () else
        let val items = itemsOf symbol
        in List.app (fn Group s => visit s | _ => ()) items; found := (symbol,items) :: !found end
    in visit (symbolIn (derivesClosure emp)); List.rev (!found) end
  val closureSteps = distinctOf (List.concat (map (fn (_,items) => List.mapPartial (fn Step p => SOME p | _ => NONE) items) groups))

  (* ---- their codes ---- *)
  (* XCode(t): the code of the formula X(a), for the code t of a *)
  fun groupCode symbol t = codeSymbol (symbol ^ "Code") [t]
  val () = List.app (fn (symbol,_) => if symbol = "DerivesClosure" then () else
    let val cert = PedestalDefinitions.new_class_definition {
          name = "def" ^ snake (symbol ^ "Code"),params = [vari "t"],extra_bound = [],lhs = codeSymbol (symbol ^ "Code"),
          rhs = fn [t] => (fn _ => predicateApplied (relationOf symbol emp) [t]) | _ => err symbol}
    in defineCodes [(symbol ^ "Code",cert)]; uniform [(symbol ^ "Code",([SyntaxCodeKit.Term],SyntaxCodeKit.Formula))] end) groups
  (* the code of the class term c, written with pairs *)
  val codeOfTerm = SyntaxCodeSubstitutionKit.remembered (fn c => #2 (dest_eq (concl (evaluate (encTerm c)))))
  val letterA = letterCode "a"
  fun formOf p = #2 (dest_eq (concl (fullyWritten p)))
  val termOfForm = codeTermOf o termFact o formOf

  (* ---- p is provable from a, if its form w is ---- *)
  fun formRule given (a,p) = {premises = [One (given (a,formOf p))],result = given (a,p)}
  fun formStepCode p = closed codes ["a"] {premises = [One (provableCode (letterA,termOfForm p))],result = provableCode (letterA,codeOfTerm p)}
  fun formStep (i,p) =
    let val same = ThmWithPrf.name_theorem ("lem_form_of_step_" ^ Int.toString i) (fullyWritten p)
    in check (formStepCode p) (theorem ["a"] (fn w => formRule provable (#var w "a",p)) (fn _ => fn [h] =>
         (case concl h of
            EInject (HP (TpSymbol (_,_,vals))) => rw (lift (gl_of h) (eqSym same)) (provable (hd (relationArguments vals),p)) h
          | _ => err "formStep") | _ => err "formStep")) end

  (* ---- X(a) from its parts ---- *)
  fun itemFormula a (Step p) = provable (a,p) | itemFormula a (Group s) = relationOf s a
  fun itemCode t (Step p) = provableCode (t,codeOfTerm p) | itemCode t (Group s) = groupCode s t
  fun groupStepCode (symbol,items) = closed codes ["a"] {premises = map (One o itemCode letterA) items,result = groupCode symbol letterA}
  fun groupStep (symbol,items) =
    check (groupStepCode (symbol,items))
      (theorem ["a"] (fn w => {premises = map (One o itemFormula (#var w "a")) items,result = relationOf symbol (#var w "a")}) (fn value => fn facts =>
         let
           val a = value "a" val gl = gl_of (hd facts)
           fun given f = List.find (fn th => concl th = f) facts
           val iff = unf (certOf symbol) [a]
         in bwd iff (proveFrom {given = given,step = fn _ => raise NoStep} gl (rhsOf iff)) end))

  (* ---- the pairs of CodeTermPairs in DerivesCodeTermSteps: <z,t>, for the empty set and the tags z with the code term t ---- *)
  val pairFacts = List.tabulate (lastTag + 1,fn 0 => ruleAt 0 [] [] | k => tagTerm k)
  fun pairStepCode' m = memberCode (termOfForm (subject m),codeTermClass)
  fun pairStep m =
    let val same = fullyWritten (subject m)
    in check (pairStepCode' m) (rw same (In (#2 (dest_eq (concl same))) codeTermPairs) m) end
end
end;
