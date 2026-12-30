(* The proof in T of a closed formula that a premise names by its code.

   [WHY] The premises such as DerivesNotFreeSteps(D) and DerivesSubstitutionSteps(D) speak about codes that are defined by their shape. `theorem`
   proves the closed formula of each of them in T, and `check` checks that the code in the premise is the code of this formula by the rule EncAx. *)
use "mktd1/library/syntax_relation_codes.ML";
structure SyntaxPremiseKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxEncodingKit
       SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit
  fun scopeFormulaAt ts = #at scopeSubstitution ts
  fun flat premises = List.concat (map (fn One f => [f] | Related (r,a,p,q) => [In p a,In q a,In (pr (p,q)) r] | Free (r,a,p) => [In p a,In p r]) premises)
in
  (* tagCode 0 is the code term of the empty set, so the tag 0 is written as the empty set *)
  fun writing name : (Class.Expression,Truth.Expression) writing =
    {var = name, member = fn (t,K) => In t K, unequal = fn (a,b) => Neg (Eq a b), pair = pr, tag = fn 0 => emp | k => num k, empty = emp,
     names = nameCodes, notFree = notFreeCodes, substitution = substitutionPairs, scope = scopeFormulaAt,
     implies = fn (a,b) => Impl a b, all = fn (s,f) => Fa (vari s) f,
     bound = variableCode, related = fn (r,a,p,q,f) => Impl (In p a) (Impl (In q a) (Impl (In (pr (p,q)) r) f)),
     isFree = fn (r,a,p,f) => Impl (In p a) (Impl (In p r) f)}
  (* |- the closed formula with these letters: rule w is its body for the writing w, prove value facts proves the result from the premises
     at fresh variables. [WHY] The letters may be spelled like binders of the definitions that the proof unfolds. *)
  fun theorem letters rule prove =
    let
      val fresh = map (fn s => (s,EVar (DefGen.fresh_var ()))) letters
      fun value s = case List.find (fn (l,_) => l = s) fresh of SOME (_,t) => t | NONE => EVar (vari s)
      val {premises,result} = rule (writing value)
      val fs = flat premises
      fun go gl [] = let val th = prove value (map (hyp gl) fs) in if concl th = result then th else rw zero result th end
        | go gl (f :: rest) = impI (go (f :: gl) rest)
      fun variable (EVar v) = v | variable _ = err "theorem"
      val th = List.foldr (fn ((_,t),th) => allI (variable t) th) (go [] fs) fresh
    in List.foldr (fn (s,th) => allI (vari s) th) (allE th (map (EVar o vari) letters)) letters end
  val check = SyntaxClosedFormulaKit.check
end
end;
