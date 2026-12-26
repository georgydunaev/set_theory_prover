(* The code of a given formula or class term, proved in F from the Enc equations (rule EncAx), GitLab #8526 and #8263.

   evaluate t proves |- t = c for a class term t made of pairs, numerals and terms Enc(<e>), e a tree of Fm_0+ or
   Class_0+. In c each Enc(<e>) is replaced by its code, down to Enc(v) for the code variables v of e;
   evaluateBut kept t leaves the terms in kept as they are.
   formulaMember f proves |- Enc(<f>) in FormulaCodes, for f without code variables, by the formation steps of
   syntax_codes.ML; termMember likewise.  [WHY] One proof for each formula: forall (phi : Fm). Enc(phi) in FormulaCodes
   would need an induction over the sort Fm, which the calculus does not have.
   Statements of F only: Enc is reflective. *)
val lem_kuratowski_pair_equal =
  let open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit
  in DefGen.verify "lem_kuratowski_pair_equal"
    (List.foldr (fn (v,t) => allI v t)
      (suppose [] (Eq (EVar va) (EVar vc)) (fn first => suppose (gl_of first) (Eq (EVar vb) (EVar vd)) (fn second =>
        let val first = at first second
            val pairAB = kpair (EVar va,EVar vb)
            val same = rw first (Eq pairAB (kpair (EVar vc,EVar vb))) (eqRefl (gl_of second) pairAB)
        in rw second (Eq pairAB (kpair (EVar vc,EVar vd))) same end))) [va,vb,vc,vd])
  end;

structure SyntaxEncodingKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit SyntaxNameKit
  datatype tree = FormulaTree of Truth.Expression | TermTree of Class.Expression
  fun codeObject (FormulaTree f) = EInject (HLO (VTruth_Expression (mk_quote f)))
    | codeObject (TermTree t) = EInject (HLO (VClass_Expression (mk_quote t)))
  fun valueTree (EInject (HLO (VClass t))) = TermTree t
    | valueTree (EInject (HLO (VTruth f))) = FormulaTree f
    | valueTree _ = err "code of a let: the value is neither a class term nor a formula"
  fun valueSort (TermTree _) = "class" | valueSort (FormulaTree _) = "formula"
  (* the definition whose symbol, at the arguments of head, is head *)
  fun definitionOf head vals =
    let
      val args = map (fn EInject (HLO (VClass t)) => t | _ => err "code of a symbol: an argument is no class term") vals
      fun fits name = #2 (PedestalDefinitions.def_symbol_at (PedestalDefinitions.lookup_cert name) args) = head
                      handle PedestalDefinitions.PedestalDefinitionError _ => false
    in case List.find fits (PedestalDefinitions.list_registered_names ()) of
         SOME name => (name,map TermTree args)
       | NONE => err "code of a symbol: it has no definition" end
  fun binderDefinition symbol =
    case List.find (fn d => PedestalDefinitions.binder_symbol d = symbol) (PedestalDefinitions.list_binder_names ()) of
      SOME name => name | NONE => err ("code of a binder: no definition of " ^ symbol)
  fun scope former name (Fm_TyBound_id (TyBound_id (TyVariable_id (x,_),f))) = (former,name,[x],[FormulaTree f])
  fun plain former parts = (former,"",[],parts)
  fun binding former body value x = let val v = valueTree value in (former,valueSort v,[x],[body,v]) end
  (* the Enc equation for the outermost former of a tree, and the trees for its letters *)
  fun equationOf (FormulaTree f) =
        let fun two former (p,q) = plain former [FormulaTree p,FormulaTree q]
            fun listed former [] = plain (former ^ "_empty") []
              | listed former ps = (former,Int.toString (length ps),[],map FormulaTree ps) in
        case f of
          EVar x => ("formula_variable","",[x],[])
        | EIf (p,q,r) => plain "formula_conditional" (map FormulaTree [p,q,r])
        | ESubst (p,value,x) => binding "formula_substitution" (FormulaTree p) value x
        | ELet (p,value,x) => binding "formula_let" (FormulaTree p) value x
        | EInject (HP h) =>
            (case h of
               TpBot => plain "bot" []
             | TpTop => plain "top" []
             | TpNeg p => plain "neg" [FormulaTree p]
             | TpImpl pq => two "impl" pq
             | TpConj ps => listed "and" ps
             | TpDisj ps => listed "or" ps
             | TpIff pq => two "iff" pq
             | TpIn (a,b) => plain "in" [TermTree a,TermTree b]
             | TpFora b => scope "forall" "" b
             | TpExis b => scope "exists" "" b
             | TpBinder (s,b) => scope "formula_binder" (binderDefinition s) b
             | TpSymbol (_,_,vals) =>
                 let val (name,parts) = definitionOf (EInject (HLO (VTruth f))) vals in ("predicate",name,[],parts) end
             | _ => err "code of a formula outside Fm_0+")
        | _ => err "code of a formula outside Fm_0+" end
    | equationOf (TermTree t) =
        (case t of
          EVar x => ("variable","",[x],[])
        | EIf (p,a,b) => plain "class_conditional" [FormulaTree p,TermTree a,TermTree b]
        | ESubst (a,value,x) => binding "class_substitution" (TermTree a) value x
        | ELet (a,value,x) => binding "class_let" (TermTree a) value x
        | EInject (HC h) =>
            (case h of
               CpKappa b => scope "comprehension" "" b
             | CpEps b => scope "set_epsilon" "" b
             | CpEpsClass b => scope "class_epsilon" "" b
             | CpBinder (s,b) => scope "class_binder" (binderDefinition s) b
             | CpSymbol (_,_,vals) =>
                 let val (name,parts) = definitionOf (EInject (HLO (VClass t))) vals in ("operator",name,[],parts) end
             | _ => err "code of a class term outside Class_0+")
        | _ => err "code of a class term outside Class_0+")
  fun atCode (tree,th) =
    let val (v,body) = dest_fora (concl th)
        val code = codeObject tree
    in case Truth_Expression_subst code Nat.zero v body of
         SOME instance => Cut th (ForaL (Fm_EQuote body) code v (Ident Fau instance))
       | NONE => err "code of a tree: a code variable would be captured" end
  (* |- Enc(<e>) = <tag, codes of the parts of e> *)
  fun equation tree =
    let val (former,name,vars,parts) = equationOf tree in List.foldl atCode (Thm.EncAx former name vars) parts end

  fun hasCode t = not (PedestalDefinitions.is_object_level_class0 t)
  val someEquation = Thm.EncAx "bot" "" []
in
  fun encFormula f = CEnc (codeObject (FormulaTree f))
  fun encTerm t = CEnc (codeObject (TermTree t))
  (* th: |- forall x1..xn. B, B in Fm_0, instantiated at class terms that may contain Enc.
     [WHY] ForaL gives a body of Fm_0+ no reflective class term, because such a step would not stay a step under every
     instance of a plain derivation; a reflective body is unrestricted (quant_inst_guard, 07_theorems.ML; mktd1_model.tex,
     lemma "Instances of a plain derivation"). So the body is first joined with an Enc equation. *)
  fun atCodes th ts =
    let val vs = map (fn _ => DefGen.fresh_var ()) ts
        val joined = DefGen.close_foralls vs (andI (allE th (map EVar vs)) someEquation)
    in andE1 (allE_raw joined ts) end
  (* |- t = c, where c has the terms in kept, and no other term Enc(<e>) *)
  fun evaluateBut kept t =
    let
      fun evaluated s = not (hasCode s) orelse List.exists (fn k => k = s) kept
      fun refl () = if hasCode t then atCodes thm_eq_refl [t] else allE thm_eq_refl [t]
      fun trans first second =
        let val (a,b) = dest_eq (concl first) and (_,c) = dest_eq (concl second)
        in use (atCodes eq_trans_l [a,b,c]) (andI first second) end
      fun ofTree tree =
        let val first = equation tree
            val (_,r) = dest_eq (concl first)
        in if evaluated r then first else trans first (evaluateBut kept r) end
    in if evaluated t then refl () else
       case t of
         EInject (HC (CpEnc (EInject (HLO (VTruth_Expression (EInject (HQuote f))))))) => ofTree (FormulaTree f)
       | EInject (HC (CpEnc (EInject (HLO (VClass_Expression (EInject (HQuote a))))))) => ofTree (TermTree a)
       | EInject h =>
           (case destCH2 "opairK" h of
              SOME (a,b) =>
                let val first = evaluateBut kept a and second = evaluateBut kept b
                    val (a,c) = dest_eq (concl first) and (b,d) = dest_eq (concl second)
                in use (use (atCodes lem_kuratowski_pair_equal [a,b,c,d]) first) second end
            | NONE => refl ())
       | _ => refl ()
    end
  val evaluate = evaluateBut []

  (* ---- membership: |- Enc(<e>) in FormulaCodes or TermCodes, for e without code variables ---- *)
  local
    fun allAnd [] = err "allAnd" | allAnd [t] = t | allAnd (t :: ts) = andI t (allAnd ts)
    val formationSteps = ListPair.zip (syntaxSteps,SyntaxClosureKit.syntaxStepsOf (termCodes,formulaCodes,argumentCodes) thm_syntax_codes_closed)
    (* th: |- forall xs. facts --> (code in K), at the parts of the facts *)
    fun step th [] = th
      | step th facts = use (allE (EqSubst.freshen th) (map (fn f => #1 (dest_in (concl f))) facts)) (allAnd facts)
    fun formation former domain =
      let val tag = tagOf former
          fun fits ({domain = d,shape = Pair (Tag k,_),...} : step,_) = d = domain andalso k = tag
            | fits _ = false
      in case List.find fits formationSteps of
           SOME (_,th) => step th | NONE => err ("no formation step for " ^ former) end
    fun argumentsStep domain =
      #2 (valOf (List.find (fn ({domain = d,result,...} : step,_) => result = Arguments andalso d = domain) formationSteps))
    fun literal (IVariable_t (EInject (IName_Expre (HS s)))) = s | literal _ = err "membership of a code: a computed name"
    fun nameOfVariable x = nameMember (literal x)
    fun variableMember x = let val m = nameOfVariable x in use (allE (EqSubst.freshen lem_variable_code) [#1 (dest_in (concl m))]) m end
    fun symbolOf (FormulaTree (EInject (HP (TpSymbol (s,_,_))))) = s
      | symbolOf (FormulaTree (EInject (HP (TpBinder (s,_))))) = s
      | symbolOf (TermTree (EInject (HC (CpSymbol (s,_,_))))) = s
      | symbolOf (TermTree (EInject (HC (CpBinder (s,_))))) = s
      | symbolOf _ = err "symbolOf"
    fun sortOf (FormulaTree _) = Formula | sortOf (TermTree _) = Term
    (* |- the full code of the tree in the class of its sort *)
    fun codeMember tree =
      let
        val (former,_,vars,parts) = equationOf tree
        fun over domain facts = formation former domain facts
        fun all trees = map codeMember trees
        (* the first member and the list of the rest *)
        fun first rest = over [Formula,Formula] [codeMember (hd parts),codeMember (FormulaTree (EInject (HP rest)))]
      in
        case (former,vars) of
          ("variable",[x]) => over [Name] [nameOfVariable x]
        | ("and",_) => (case tree of FormulaTree (EInject (HP (TpConj ps))) => first (TpConj (tl ps)) | _ => err "and")
        | ("or",_) => (case tree of FormulaTree (EInject (HP (TpDisj ps))) => first (TpDisj (tl ps)) | _ => err "or")
        | ("formula_variable",[x]) => over [Name] [nameOfVariable x]
        | ("operator",_) => over [Name,Arguments] [nameMember (symbolOf tree),argumentsMember parts]
        | ("predicate",_) => over [Name,Arguments] [nameMember (symbolOf tree),argumentsMember parts]
        | ("class_binder",[x]) => over [Name,Var,Formula] (nameMember (symbolOf tree) :: variableMember x :: all parts)
        | ("formula_binder",[x]) => over [Name,Var,Formula] (nameMember (symbolOf tree) :: variableMember x :: all parts)
        | (_,[]) => over (map sortOf parts) (all parts)
        | (_,[x]) =>
            (case parts of
               [body] => over [Var,sortOf body] [variableMember x,codeMember body]
             | [body,value] => over [Var,sortOf value,sortOf body] [variableMember x,codeMember value,codeMember body]
             | _ => err "membership of a code: parts")
        | _ => err "membership of a code: variables"
      end
    and argumentsMember trees =
      List.foldr (fn (t,l) => step (argumentsStep [Term,Arguments]) [codeMember t,l]) (argumentsStep []) trees
    val sameMember = DefGen.close_foralls [va,vb,vd]
      (impI (impI (let val e = Eq (EVar va) (EVar vb) val m = In (EVar vb) (EVar vd) val g = [m,e]
                   in rw (eqSym (hyp g e)) (In (EVar va) (EVar vd)) (hyp g m) end)))
  in
    fun member tree =
      let val value = evaluate (CEnc (codeObject tree)) and m = codeMember tree
          val (a,b) = dest_eq (concl value) and (c,K) = dest_in (concl m)
      in if b <> c then err "membership of a code: the two codes differ"
         else use (use (atCodes sameMember [a,b,K]) value) m end
  end
  fun formersOf f =
    let fun ends "and" = ["and","and_empty"] | ends "or" = ["or","or_empty"] | ends former = [former]
        fun all tree = let val (former,_,_,parts) = equationOf tree in ends former @ List.concat (map all parts) end
    in all (FormulaTree f) end
  fun formulaMember f = member (FormulaTree f)
  fun termMember t = member (TermTree t)
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit SyntaxEncodingKit
in
  (* the code of the variable x: its name is one character, written by its bits *)
  val thm_code_of_variable_x = DefGen.verify "thm_code_of_variable_x" (evaluate (encTerm (EVar vx)))
  (* the code of a formula with a binder: the bound x and its occurrences have the same code *)
  val thm_code_of_no_self_member = DefGen.verify "thm_code_of_no_self_member"
    (evaluateBut [encTerm (EVar vx)] (encFormula (Fa vx (Neg (In (EVar vx) (EVar vx))))))

  val thm_code_of_no_self_member_is_formula_code = DefGen.verify "thm_code_of_no_self_member_is_formula_code"
    (formulaMember (Fa vx (Neg (In (EVar vx) (EVar vx)))))

  (* [WHY] a formula with every former of EncAx: both proofs exist for it *)
  val _ =
    let
      val x = EVar vx and y = EVar vy
      val inXY = In x y
      fun value t = EInject (HLO (VClass t))
      fun binderOf name = PedestalDefinitions.binder_symbol name
      val term = EIf (inXY,CKappa (ClassBound vx (Sub x (Power y))),ELet (CEps (ClassBound vx inXY),value emp,vy))
      val described = ESubst (EInject (HC (CpBinder (binderOf "def_description",ClassBound vx inXY))),value x,vy)
      val unique = EInject (HP (TpBinder (binderOf "def_exists_unique",ClassBound vx inXY)))
      val formula = Iff (Impl (Ex vx inXY) Top)
        (And (Or Bot (Eq described term))
             (EIf (ESubst (Neg inXY,value (CEpsClass (ClassBound vy inXY)),vx),Fa vx (EVar vphi),ELet (unique,value emp,vy))))
      val schematic = evaluate (encFormula (Fa vx (EAnti (EVar vphi))))
      val (_,code) = dest_eq (concl (evaluate (encFormula formula)))
      val used = formersOf formula
    in
      if PedestalDefinitions.is_object_level_class0 code andalso null (gl_of schematic)
         andalso concl (formulaMember formula) = In (encFormula formula) formulaCodes
         andalso List.all (fn former => List.exists (fn g => g = former) used) enc_formers then ()
      else err "SyntaxEncodingKit: a wrong statement, or a former is not tested"
    end
end;
