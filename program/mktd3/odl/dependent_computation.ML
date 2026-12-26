(* Checked inspection of computational normal forms. This reports an observed
   result, not a proof of termination/canonicity for every term in the calculus. *)
structure DependentComputation =
struct
  open DependentSyntax
  datatype ResultKind = Numeral | ListForm | SumForm | TreeForm | Function | PairForm | ProofForm | TypeForm | Neutral
  type Report = {normal: Term, ty: Term, kind: ResultKind,
                 freeVariables: string list, constants: string list}
  fun kindName Numeral = "natural-number value"
    | kindName ListForm = "constructor list (elements may be neutral)"
    | kindName SumForm = "sum constructor (payload may be neutral)"
    | kindName TreeForm = "constructor tree (labels may be neutral)"
    | kindName Function = "function normal form"
    | kindName PairForm = "pair normal form (inspect components to extract data)"
    | kindName ProofForm = "proof normal form (not a projected data witness)"
    | kindName TypeForm = "type/proposition normal form"
    | kindName Neutral = "neutral normal form (no concrete data result)"
  fun unique xs = List.foldl (fn (x, acc) =>
    if List.exists (fn y => y = x) acc then acc else acc @ [x]) [] xs
  fun inspectAs fuel ctx term ty : Report =
    let
      val _ = case DependentTypeChecker.illFormedContextEntries ctx of
                [] => ()
              | _ => raise DependentTypeChecker.TypeError "Computation inspection requires a well-formed signature"
      val _ = DependentTypeChecker.sortOf ctx ty
      val _ = DependentTypeChecker.check ctx term ty
      val tick = DependentEval.fuelCounter fuel
      val normalizer = DependentEval.makeNormalizer tick []
      val value = normalizer term
      val ty' = normalizer ty
      (* A second pedestal check is a useful implementation guard, not a general
         subject-reduction theorem. Verification has its own conversion budget. *)
      val _ = DependentTypeChecker.check ctx value ty
      fun numeral (NatLit n) = n >= 0
        | numeral (Succ n) = numeral n
        | numeral _ = false
      fun constructorList (Nil _) = true
        | constructorList (Cons (_, _, t)) = constructorList t
        | constructorList _ = false
      fun constructorTree (Leaf _) = true
        | constructorTree (Branch (_, l, r)) = constructorTree l andalso constructorTree r
        | constructorTree _ = false
      val kind =
        if ty' = TNat andalso numeral value then Numeral
        else case ty' of
          Universe _ => TypeForm
        | SmallUniverse _ => TypeForm
        | TProp => TypeForm
        | _ =>
          if DependentTypeChecker.sortOf ctx ty = TProp then ProofForm
          else case (ty', value) of
            (TSum _, InL _) => SumForm
          | (TSum _, InR _) => SumForm
          | (TTree _, _) => if constructorTree value then TreeForm else Neutral
          | (TList _, Nil _) => ListForm
          | (TList _, Cons _) => if constructorList value then ListForm else Neutral
          | (Pi _, Lam _) => Function
          | (Sigma _, Pair _) => PairForm
          | _ => Neutral
    in {normal = value, ty = ty', kind = kind,
        freeVariables = unique (DependentEval.freeVars value),
        constants = unique (DependentEval.constsOf value)} end
  fun inspect fuel ctx term = inspectAs fuel ctx term (DependentTypeChecker.infer ctx term)
end;
