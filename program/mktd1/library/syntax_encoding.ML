(* The code of a given formula or class term, proved in F from the Enc equations (rule EncAx), GitLab #8526 and #8263.

   evaluate t proves |- t = c for a class term t made of pairs, numerals and terms Enc(<e>), e a tree of Fm_0+ or
   Class_0+. In c each Enc(<e>) is replaced by its code, down to Enc(v) for the code variables v of e.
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
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit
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
      fun fits name = #2 (KernelDefinitions.def_symbol_at (KernelDefinitions.lookup_cert name) args) = head
                      handle KernelDefinitions.KernelDefinitionError _ => false
    in case List.find fits (KernelDefinitions.list_registered_names ()) of
         SOME name => (name,map TermTree args)
       | NONE => err "code of a symbol: it has no definition" end
  fun binderDefinition symbol =
    case List.find (fn d => KernelDefinitions.binder_symbol d = symbol) (KernelDefinitions.list_binder_names ()) of
      SOME name => name | NONE => err ("code of a binder: no definition of " ^ symbol)
  fun scope former name (Fm_TyBound_id (TyBound_id (TyVariable_id (x,_),f))) = (former,name,[x],[FormulaTree f])
  fun plain former parts = (former,"",[],parts)
  fun binding former body value x = let val v = valueTree value in (former,valueSort v,[x],[body,v]) end
  (* the Enc equation for the outermost former of a tree, and the trees for its letters *)
  fun equationOf (FormulaTree f) =
        let fun two former (p,q) = plain former [FormulaTree p,FormulaTree q] in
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
             | TpAnd pq => two "and" pq
             | TpOr pq => two "or" pq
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

  fun hasCode t = not (KernelDefinitions.is_object_level_class0 t)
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
  (* |- t = c *)
  fun evaluate t =
    let
      fun refl () = if hasCode t then atCodes thm_eq_refl [t] else allE thm_eq_refl [t]
      fun trans first second =
        let val (a,b) = dest_eq (concl first) and (_,c) = dest_eq (concl second)
        in use (atCodes eq_trans_l [a,b,c]) (andI first second) end
      fun ofTree tree =
        let val first = equation tree
            val (_,r) = dest_eq (concl first)
        in if hasCode r then trans first (evaluate r) else first end
    in case t of
         EInject (HC (CpEnc (EInject (HLO (VTruth_Expression (EInject (HQuote f))))))) => ofTree (FormulaTree f)
       | EInject (HC (CpEnc (EInject (HLO (VClass_Expression (EInject (HQuote a))))))) => ofTree (TermTree a)
       | EInject h =>
           (case destCH2 "opairK" h of
              SOME (a,b) => if not (hasCode t) then refl () else
                let val first = evaluate a and second = evaluate b
                    val (a,c) = dest_eq (concl first) and (b,d) = dest_eq (concl second)
                in use (use (atCodes lem_kuratowski_pair_equal [a,b,c,d]) first) second end
            | NONE => refl ())
       | _ => refl ()
    end
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxEncodingKit
in
  (* the full code of a formula with a binder: the bound x and its occurrences have the same code of a name *)
  val thm_code_of_no_self_member = DefGen.verify "thm_code_of_no_self_member"
    (evaluate (encFormula (Fa vx (Neg (In (EVar vx) (EVar vx))))))

  (* [WHY] every former that the kit reads is used here once, with symbols, let and explicit substitution *)
  val _ =
    let
      val x = EVar vx and y = EVar vy
      val inXY = In x y
      fun value t = EInject (HLO (VClass t))
      val term = EIf (inXY,CKappa (ClassBound vx (Sub x (Power y))),ELet (CEps (ClassBound vx inXY),value emp,vy))
      val formula = Iff (Impl (Ex vx inXY) Top) (And (Or Bot (Eq x term)) (ESubst (Neg inXY,value (CEpsClass (ClassBound vy inXY)),vx)))
      val schematic = evaluate (encFormula (Fa vx (EAnti (EVar vphi))))
      val (_,code) = dest_eq (concl (evaluate (encFormula formula)))
    in
      if KernelDefinitions.is_object_level_class0 code andalso length (gl_of schematic) = 0 then ()
      else err "SyntaxEncodingKit: a code is left in the value"
    end
end;
