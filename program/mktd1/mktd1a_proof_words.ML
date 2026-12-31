(* program/mktd1/mktd1a_proof_words.ML: the definitions, axioms and theorems of the MKTD1A library as text for the proof checker that is
   written as a theory file (program/obt/checkers/mktd1a_checker.obt, format: mktd1a_checker.obt.dev.md). Load after the library and
   obt/checkers/proof_words.ML. Untrusted: the checker checks the proofs, and tools/check_mktd1a_in_obt.py compares what it prints with
   the lines written here from the records.

   The proofs of the pedestal are sequent proofs with names. Here each is evaluated: the value of a proof of an implication is a function on
   values, that of a general statement a function on terms (normalisation by evaluation), so that cuts disappear where they can, and
   formula variables of schemata are replaced by formulas. *)


structure Mktd1aProofWords =
struct
  exception WORDS of string
  type code = Truth.Expression.Expression
  val N = ProofWords.number
  fun num n = ProofWords.digits (IntInf.fromInt n)
  fun nameOf (IVariable_t (EInject (IName_Expre (HS s)))) = s | nameOf _ = raise WORDS "a computed name"

  datatype scope = Scope of int * binding list
  and binding = Bound of string | Is of string * int | Code of string * Truth.Expression * scope | TermCode of string * Class.Expression * scope
                   | Letter of string * string list | TermLetter of string

  val freeNames = ref ([] : (string * int) list)
  fun parameter k = N "param" [num k]
  fun freeName s =
    parameter (2 * (case List.find (fn (t, _) => t = s) (!freeNames) of SOME (_, i) => i
                  | NONE => let val i = length (!freeNames) in freeNames := (s, i) :: !freeNames; i end) + 1)

  fun object l s =
    let fun go _ [] = freeName s
          | go n (Bound t :: r) = if s = t then N "bound" [num n] else go (n + 1) r
          | go n (Is (t, i) :: r) = if s = t then i else go n r
          | go n (_ :: r) = go n r
    in go 0 l end

  fun list w parts = N w (parts @ [num (length parts)])

  (* A formula or class term in quotation marks as a tree of the checker ("codes of formulas" in mktd1a_checker.obt). Its variables keep
     their names; only a code variable is looked up in the scope l. *)
  local
    fun code former parts = N "code" (parts @ [num (length parts), ProofWords.name former])
    fun name s = N "name" [ProofWords.name s]
    fun variable x = code "variable" [name (nameOf x)]
    (* the tree of any formula or class term: the checker knows no former of this name, so nothing can be proved about its code *)
    fun letter s = code "letter" [name s]
  in
  fun formulaTree l (f : Truth.Expression) : int =
    case f of
      EAnti (EVar v) =>
        let fun go (Code (t, g, Scope (_, l')) :: r) = if nameOf v = t then formulaTree l' g else go r
              | go (Letter (t, _) :: r) = if nameOf v = t then letter t else go r
              | go (_ :: r) = go r
              | go [] = raise WORDS ("a free code variable " ^ nameOf v)
        in go l end
    | EVar x => code "formula_variable" [name (nameOf x)]
    | EIf (p, q, r) => code "formula_conditional" (List.map (formulaTree l) [p, q, r])
    | ESubst (p, v, x) => code "formula_substitution" [variable x, valueTree l v, formulaTree l p]
    | ELet (p, v, x) => code "formula_let" [variable x, valueTree l v, formulaTree l p]
    | EInject (HP h) =>
        (case h of
           TpBot => code "bot" [] | TpTop => code "top" []
         | TpNeg p => code "neg" [formulaTree l p]
         | TpImpl (p, q) => code "impl" [formulaTree l p, formulaTree l q]
         | TpIff (p, q) => code "iff" [formulaTree l p, formulaTree l q]
         | TpConj ps => code "and" (List.map (formulaTree l) ps)
         | TpDisj ps => code "or" (List.map (formulaTree l) ps)
         | TpIn (a, b) => code "in" [termTree l a, termTree l b]
         | TpFora b => code "forall" (scopeTree l b)
         | TpExis b => code "exists" (scopeTree l b)
         | TpBinder (s, b) => code "formula_binder" (name s :: scopeTree l b)
         | TpSymbol (s, _, ts) => code "predicate" (name s :: List.map (valueTree l) ts)
         | _ => raise WORDS "a tree of another form")
    | _ => raise WORDS "a tree of another form"
  and termTree l (t : Class.Expression) : int =
    case t of
      EAnti (EVar v) =>
        let fun go (TermCode (s, g, Scope (_, l')) :: r) = if nameOf v = s then termTree l' g else go r
              | go (TermLetter s :: r) = if nameOf v = s then letter s else go r
              | go (_ :: r) = go r
              | go [] = raise WORDS ("a free code variable " ^ nameOf v)
        in go l end
    | EVar x => variable x
    | EIf (p, a, b) => code "class_conditional" [formulaTree l p, termTree l a, termTree l b]
    | ESubst (a, v, x) => code "class_substitution" [variable x, valueTree l v, termTree l a]
    | ELet (a, v, x) => code "class_let" [variable x, valueTree l v, termTree l a]
    | EInject (HC h) =>
        (case h of
           CpKappa b => code "comprehension" (scopeTree l b)
         | CpEps b => code "set_epsilon" (scopeTree l b)
         | CpEpsClass b => code "class_epsilon" (scopeTree l b)
         | CpBinder (s, b) => code "class_binder" (name s :: scopeTree l b)
         | CpSymbol (s, _, ts) => code "operator" (name s :: List.map (valueTree l) ts)
         | _ => raise WORDS "a tree of another form")
    | _ => raise WORDS "a tree of another form"
  and valueTree l v = case v of EInject (HLO (VClass t)) => termTree l t | EInject (HLO (VTruth p)) => formulaTree l p | _ => raise WORDS "a value of another sort"
  and scopeTree l (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), p))) =
    if ty = TClass then [variable x, formulaTree l p] else raise WORDS "a tree with a bound variable that is no class"
  end

  fun formula l (f : Truth.Expression) : int =
    case f of
      EAnti (EVar v) =>
        let
          val s = nameOf v
          fun go newer (Code (t, g, Scope (_, l')) :: r) = if s = t then formula (List.rev newer @ l') g else go (Code (t, g, Scope (0, l')) :: newer) r
            | go newer (Letter (t, xs) :: r) = if s = t then N "letter" (List.map (object (List.rev newer)) xs @ [num (length xs), ProofWords.name s]) else go (Letter (t, xs) :: newer) r
            | go newer (b :: r) = go (b :: newer) r
            | go _ [] = raise WORDS ("a free code variable " ^ s)
        in go [] l end
    | ELet (a, v, x) => N "let" [value l v, formula (Bound (nameOf x) :: l) a]
    | ESubst (a, v, x) => N "subst" [value l v, formula (Bound (nameOf x) :: l) a]
    | EInject (HP h) =>
        (case h of
           TpBot => N "bot" [] | TpTop => N "top" []
         | TpNeg p => N "not" [formula l p]
         | TpImpl (p, q) => N "implies" [formula l p, formula l q]
         | TpIff (p, q) => N "iff" [formula l p, formula l q]
         | TpConj ps => list "and" (List.map (formula l) ps)
         | TpDisj ps => list "or" (List.map (formula l) ps)
         | TpFora b => N "all" [body l b]
         | TpExis b => N "some" [body l b]
         | TpBinder (s, b) => N (case s of "AtMostOne" => "atMostOne" | "ExistsUnique" => "exactlyOne" | _ => raise WORDS s) [body l b]
         | TpIn (a, b) => N "in" [class l a, class l b]
         | TpSymbol (s, _, ts) => N "pred" (List.map (value l) ts @ [num (length ts), ProofWords.name s])
         | _ => raise WORDS "a formula about formulas")
    | _ => raise WORDS "a formula of another form"
  and class l (t : Class.Expression) : int =
    case t of
      EVar v => object l (nameOf v)
    | EIf (p, a, b) => N "if" [formula l p, class l a, class l b]
    | EInject (HC h) =>
        (case h of
           CpKappa b => N "class" [body l b]
         | CpEps b => N "eps" [body l b]
         | CpEpsClass b => N "epsClass" [body l b]
         | CpBinder (s, b) => if s = "Description" then N "the" [body l b] else raise WORDS s
         | CpSymbol (s, _, ts) => N "op" (List.map (value l) ts @ [num (length ts), ProofWords.name s])
         | CpEnc (EInject (HLO (VTruth_Expression c))) => formulaTree l (mk_anti c)
         | CpEnc (EInject (HLO (VClass_Expression c))) => termTree l (mk_anti c)
         | _ => raise WORDS "a class of codes")
    | _ => raise WORDS "a class term of another form"
  and value l v = case v of EInject (HLO (VClass t)) => class l t | _ => raise WORDS "an argument that is no class"
  and body l (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), p))) =
    if ty = TClass then formula (Bound (nameOf x) :: l) p else raise WORDS "a bound variable that is no class"

  (* ---- proofs ---- *)
  datatype proof =
      Made of int
    | Implies of (unit -> int) * (proof -> proof)
    | All of int * (int -> proof)                      (* the first new parameter, the instance at a term *)
    | Schema of Truth.Expression * scope -> proof
    | TermSchema of Class.Expression * scope -> proof  (* the same for all class terms *)
  datatype 'a state = Later of unit -> 'a | Known of 'a
  type 'a later = 'a state ref
  fun later f = ref (Later f)
  fun force r = case !r of Known x => x | Later f => let val x = f () in r := Known x; x end

  val steps = ref 0
  fun step w parts = Made (N w parts)
  fun made p =
    case p of
      Made i => i
    | Implies (a, f) => let val h = N "assume" [a ()] in N "impI" [made (f (Made h)), h] end
    | All (k, f) => N "allI" [made (f (parameter (2 * k))), num (2 * k)]
    | _ => raise WORDS "a schema where a proof is needed"
  fun implies a f = Implies (a, f)
  fun apply p q = case p of Implies (_, f) => f q | _ => step "impE" [made p, made q]
  fun assume a = N "assume" [a]
  fun discharge w h p = step w [made p, h]

  fun parts s = case s of EInject (HA (ApStmt (_, EInject (HX (XCtx l)), f))) => (l, f) | _ => raise WORDS "statement"

  type env = (code * proof later) list
  (* what the translation of a node gave: the scope and the hypotheses there, and the proof *)
  type cell = {free : string list option later, made : (binding list * env * proof) list ref}
  type table = {statements : (Prf, Stmt.Expression) NodeMemo.table, proofs : (Prf, cell) NodeMemo.table}
  datatype frame = Top of table | Frame of {proofs : Prf list, statements : Stmt.Expression list, outer : frame, table : table}
  fun newTable () : table = {statements = NodeMemo.new ThmWithPrf.node_hash, proofs = NodeMemo.new ThmWithPrf.node_hash}
  fun tableOf (Top t) = t | tableOf (Frame {table, ...}) = table

  (* the names on which a statement depends; NONE: every name of the scope *)
  fun freeIn s =
    let
      val fs = List.map mk_anti (let val (l, f) = parts s in f :: l end)
      val vs = List.concat (List.map PedestalDefinitions.free_vars_fm fs)
      val objects = List.concat (List.map PedestalDefinitions.free_objects_fm fs)
    in
      if List.all (fn v => List.exists (fn TyVariable_id (w, _) => w = v) objects) vs then SOME (List.map nameOf vs) else NONE
    end
  fun frameOf frame ps =
    Frame {proofs = ps, statements = List.map (statement frame) ps, outer = frame, table = newTable ()}
  and statement frame (q as Prf_id p) =
    NodeMemo.lookup (#statements (tableOf frame)) q (fn () =>
      case p of
        PSlot_prf i => (case frame of Frame {statements, ...} => List.nth (statements, i) | _ => raise WORDS "slot")
      | PAlias_prf (_, ps, b) => statement (frameOf frame ps) b
      | _ => ThmWithPrf.inference_conclusion (statement frame) q)

  fun find env (a : code) = case List.find (fn (b, _) => b = a) env of SOME (_, v) => v | NONE => raise WORDS "hypothesis"
  fun lookup env a = force (find env a)
  fun unquote c = mk_anti c
  fun fmc l (c : code) = formula l (unquote c)

  fun newer (Scope (k, l)) x i = Scope (Int.max (k, i + 1), Is (x, parameter (2 * i)) :: l)

  (* ids of formulas *)
  fun imp (a, b) = N "implies" [a, b]
  fun neg a = N "not" [a]
  fun conj l = list "and" l
  fun disj l = list "or" l

  fun schema1 k = Schema (fn (f, Scope (_, l)) => k (formula l f))
  fun schema2 k = schema1 (fn a => schema1 (fn b => k (a, b)))
  fun schema3 k = schema1 (fn a => schema2 (fn (b, c) => k (a, b, c)))
  fun kk x () = x
  fun schemaBody x k = Schema (fn (f, Scope (n, l)) => k (n, formula (Bound x :: l) f, fn t => formula (Is (x, t) :: l) f))

  fun orElse d cases = step "orE" (List.concat (List.map (fn (h, p) => [made p, h]) cases) @ [made d])

  (* the equation for a tree with one former, for all trees that are its parts *)
  fun codeOf (Scope (n, l)) f =
    case f of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), g))))) =>
        if ty = TTruth_Expression then Schema (fn (p, s as Scope (k, _)) => codeOf (Scope (Int.max (k, n), Code (nameOf x, p, s) :: l)) g)
        else TermSchema (fn (t, s as Scope (k, _)) => codeOf (Scope (Int.max (k, n), TermCode (nameOf x, t, s) :: l)) g)
    | EInject (HP (TpSymbol ("Eq", _, [t, _]))) => step "codeDef" [value l t]
    | _ => raise WORDS "an equation for a code"

  fun proofOf named =
    let
      (* [WHY] A proof is a graph: a node that occurs twice is translated once, if what its statement depends on, the free variables and
         the hypotheses, means the same in both places. *)
      fun T (frame, scope as Scope (_, l), env) (q : Prf) : proof =
        let val {free, made} = NodeMemo.lookup (#proofs (tableOf frame)) q (fn () =>
                                 {free = later (fn () => freeIn (statement frame q)), made = ref []})
            fun same (l', env', _) =
              (case force free of SOME xs => List.all (fn x => object l x = object l' x) xs | NONE => PolyML.pointerEq (l, l')) andalso
              List.all (fn a => PolyML.pointerEq (find env a, find env' a)) (#1 (parts (statement frame q)))
        in
          case List.find same (!made) of
            SOME (_, _, v) => v
          | NONE => let val v = step1 (frame, scope, env) q in made := (l, env, v) :: !made; v end
        end
      and step1 (frame, scope as Scope (level, l), env) (q as Prf_id p) : proof =
        let
          fun again q = T (frame, scope, env) q
          fun under a v q = T (frame, scope, (a, v) :: env) q
          fun st q = parts (statement frame q)
          fun head q = case st q of (a :: _, _) => a | _ => raise WORDS "no hypothesis"
          fun hyp a = assume (fmc l a)
          fun assuming a q = let val h = hyp a in (h, under a (ref (Known (Made h))) q) end
          fun quoted f = mk_quote f
          fun instance va x a = case Truth_Expression_subst va Nat.zero x (unquote a) of SOME f => quoted f | NONE => raise WORDS "substitution"
          fun quantified Q (x, ty, a) = quoted (Q (TyVariable_id (x, ty)) (unquote a))
        in
          case p of
            PWeakening_prf (_, q) => again q
          | PWeak_prf (_, q) => again q
          | PInCtx_prf (_, q) => again q
          | PIdent_prf (_, a) => lookup env (quoted a)
          | PCut_prf (q, r) => under (#2 (st q)) (later (fn () => again q)) r
          | PMP_prf (q, r) => cut frame scope env (fn () => #2 (st q)) (later (fn () => again q)) r
          | PImplR_prf q => let val (h, v) = assuming (head q) q in discharge "impI" h v end
          | PImplL_prf (q, r) =>
              let val a = #2 (st q) val b = head r
              in under b (later (fn () => apply (lookup env (quoted (Impl (unquote a) (unquote b)))) (again q))) r end
          | PConjL_prf (fs, gs, q) =>
              let val a = head q val c = quoted (Conj (List.map unquote (fs @ [a] @ gs)))
              in under a (later (fn () => step "andE" [made (lookup env c), num (length fs)])) q end
          | PConjR_prf qs => step "andI" (List.map (made o again) qs @ [num (length qs)])
          | PDisjR_prf (fs, gs, q) => step "orI" [made (again q), fmc l (quoted (Disj (List.map unquote (fs @ [#2 (st q)] @ gs)))), num (length fs)]
          | PDisjL_prf [] => step "orE" [fmc l (#2 (st q)), made (lookup env (quoted (Disj [])))]
          | PDisjL_prf qs =>
              orElse (lookup env (quoted (Disj (List.map (unquote o head) qs)))) (List.map (fn q => assuming (head q) q) qs)
          | PNegL_prf (f, q) => step "botE" [made (step "notE" [made (lookup env (quoted (Neg (unquote (#2 (st q)))))), made (again q)]), fmc l f]
          | PNegR_prf q => let val (h, v) = assuming (head q) q in discharge "notI" h v end
          | PForaL_prf (a, va, x, q) =>
              let val all = quantified Fora (x, typeof va, a)
              in under (instance va x a) (later (fn () => at (lookup env all) (va, scope))) q end
          | PExisR_prf (a, va, x, q) => step "someI" [made (again q), formula (Bound (nameOf x) :: l) (unquote a), value l va]
          | PForaR_prf (a, y, x, ty, q) =>
              if ty = TClass then step "allI" [made (T (frame, newer scope (nameOf y) level, env) q), num (2 * level)]
              else if ty = TTruth_Expression then
                Schema (fn (f, s as Scope (k, _)) => T (frame, Scope (Int.max (k, level), Code (nameOf y, f, s) :: l), env) q)
              else if ty = TClass_Expression then
                TermSchema (fn (t, s as Scope (k, _)) => T (frame, Scope (Int.max (k, level), TermCode (nameOf y, t, s) :: l), env) q)
              else raise WORDS "generalisation over another sort"
          | PExisL_prf (a, y, x, ty, q) =>
              let
                val b = instance (mk_tyvar_large_obj ty y) x a
                val s as Scope (_, l') = newer scope (nameOf y) level
                val h = assume (fmc l' b)
              in step "someE" [made (T (frame, s, (b, ref (Known (Made h))) :: env) q), h, made (lookup env (quantified Exis (x, ty, a))), num (2 * level)] end
          | PA0_prf => step "someI" [N "topI" [], N "top" [], parameter 1]
          | PA1_prf => schema2 (fn (a, b) => implies (kk a) (fn p => implies (kk b) (fn _ => p)))
          | PA2_prf => schema3 (fn (a, b, c) => implies (fn () => imp (a, imp (b, c))) (fn f => implies (fn () => imp (a, b)) (fn g => implies (kk a) (fn x => apply (apply f x) (apply g x)))))
          | PA3_prf => schema2 (fn (a, b) => implies (fn () => conj [a, b]) (fn p => step "andE" [made p, num 0]))
          | PA4_prf => schema2 (fn (a, b) => implies (fn () => conj [a, b]) (fn p => step "andE" [made p, num 1]))
          | PA5_prf => schema2 (fn (a, b) => implies (kk a) (fn p => implies (kk b) (fn q => step "andI" [made p, made q, num 2])))
          | PA6_prf => schema2 (fn (a, b) => implies (kk a) (fn p => step "orI" [made p, disj [a, b], num 0]))
          | PA7_prf => schema2 (fn (a, b) => implies (kk b) (fn p => step "orI" [made p, disj [a, b], num 1]))
          | PA8_prf => schema3 (fn (a, b, c) => implies (fn () => imp (a, c)) (fn f => implies (fn () => imp (b, c)) (fn g => implies (fn () => disj [a, b]) (fn d =>
                orElse d [(assume a, apply f (Made (assume a))), (assume b, apply g (Made (assume b)))]))))
          | PA9_prf => schema1 (fn a => implies (fn () => neg a) (fn n => implies (kk a) (fn p => step "notE" [made n, made p])))
          | PA10_prf => schema2 (fn (a, b) => implies (fn () => imp (a, b)) (fn f => implies (fn () => imp (a, neg b)) (fn g =>
                let val h = assume a in discharge "notI" h (step "notE" [made (apply g (Made h)), made (apply f (Made h))]) end)))
          | PA11_prf => schema1 (fn a => implies (fn () => N "bot" []) (fn p => step "botE" [made p, a]))
          | PA12_prf => schema1 (fn a => step "excludedMiddle" [a])
          | PA13_prf => step "topI" []
          | PIffFwd_prf => schema2 (fn (a, b) => implies (fn () => N "iff" [a, b]) (fn p => step "iffE1" [made p]))
          | PIffBwd_prf => schema2 (fn (a, b) => implies (fn () => N "iff" [a, b]) (fn p => step "iffE2" [made p]))
          | PIffIntro_prf => schema2 (fn (a, b) => implies (fn () => imp (a, b)) (fn p => implies (fn () => imp (b, a)) (fn q => step "iffI" [made p, made q])))
          | PComprElimAx_prf x => schemaBody (nameOf x) (fn (n, b, _) => All (n, fn t => implies (fn () => N "in" [t, N "class" [b]]) (fn p => step "classE" [made p])))
          | PComprIntroAx_prf x => schemaBody (nameOf x) (fn (n, b, at) => All (n, fn t => implies (fn () => N "pred" [t, num 1, ProofWords.name "isSet"]) (fn s => implies (fn () => at t) (fn p =>
                step "classI" [made s, made p, b]))))
          | PEpsChoiceAx_prf x => schemaBody (nameOf x) (fn (_, b, _) =>
                implies (fn () => N "some" [conj [N "pred" [N "bound" [num 0], num 1, ProofWords.name "isSet"], b]]) (fn p => step "epsI" [made p]))
          | PEpsClassAx_prf x => schemaBody (nameOf x) (fn (_, b, _) => implies (fn () => N "some" [b]) (fn p => step "epsClassI" [made p]))
          | PZetaAx_prf (x, _) => schemaBody (nameOf x) (fn (n, b, _) => All (n, fn t => step "letDef" [b, t]))
          | PSigmaAx_prf (f, t, x) => step "substDef" [formula (Bound (nameOf x) :: l) f, class l t]
          | PBinderDef_prf (n, x, f, _) => step (case n of "def_at_most_one_binder" => "atMostOneDef" | "def_exists_unique_binder" => "exactlyOneDef" | "def_description_binder" => "theDef" | _ => raise WORDS n) [formula (Bound (nameOf x) :: l) f]
          | PIfDef_prf (f, a, b, _) => step "ifDef" [formula l f, class l a, class l b]
          | PPedestalDef_prf (n, _) => step "cite" [ProofWords.name (PedestalDefinitions.canonical_name n)]
          | PEpsIndAx_prf => step "cite" [ProofWords.name "axm_regularity"]
          | PPowSetAx_prf => step "cite" [ProofWords.name "axm_exponent"]
          | PEqElemAx_prf => step "cite" [ProofWords.name "axm_equal_elements"]
          | PHeredityAx_prf => step "cite" [ProofWords.name "axm_heredity"]
          | PSizeLimElimAx_prf => step "cite" [ProofWords.name "axm_size_limitation_elim"]
          | PSizeLimIntroAx_prf => step "cite" [ProofWords.name "axm_size_limitation_intro"]
          | PPairSetAx_prf => step "cite" [ProofWords.name "axm_pair_set"]
          | POmegaSetAx_prf => step "cite" [ProofWords.name "axm_omega_is_set"]
          | PTarskiAx_prf => step "cite" [ProofWords.name "axm_tarski_universes"]
          | PEncAx_prf _ => codeOf scope (unquote (#2 (st q)))
          | PThm_prf n => named n
          | PAlias_prf (_, ps, b) => T (frameOf frame ps, scope, env) b
          | PSlot_prf i => (case frame of Frame {proofs, outer, ...} => T (outer, scope, env) (List.nth (proofs, i)) | _ => raise WORDS "slot")
          | _ => raise WORDS ("a rule about formulas: " ^ ProofPasses.ctor_name p)
        end
      (* the implication r applied to v, a proof of a *)
      and cut frame scope env a v (r as Prf_id p) =
        case p of
          PImplR_prf q => T (frame, scope, (a (), v) :: env) q
        | _ => apply (T (frame, scope, env) r) (force v)
      and at v (va, scope as Scope (_, l)) =
        case (v, va) of
          (Schema k, EInject (HLO (VTruth_Expression c))) => k (mk_anti c, scope)
        | (TermSchema k, EInject (HLO (VClass_Expression c))) => k (mk_anti c, scope)
        | (All (_, k), _) => k (value l va)
        | (_, EInject (HLO (VClass _))) => step "allE" [made v, value l va]
        | _ => raise WORDS "an instance of another sort"
    in fn p => T (Top (newTable ()), Scope (0, []), []) p end

  val schemas = ref ([] : (string * proof) list)
  fun closedFormula n = mk_anti (#2 (parts (ThmWithPrf.Stmt_Expression (ThmWithPrf.named_theorem n))))
  fun isSchema n = case closedFormula n of EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (_, ty), _))))) => ty = TTruth_Expression orelse ty = TClass_Expression | _ => false
  fun named n =
    if isSchema n then
      case List.find (fn (m, _) => m = n) (!schemas) of
        SOME (_, v) => v
      | NONE => let val v = proofOf named (ThmWithPrf.prf (ThmWithPrf.named_theorem n)) in schemas := (n, v) :: !schemas; v end
    else step "cite" [ProofWords.name n]

  (* a theorem about all formulas, or all trees: its proof for letters that stand for any formula, with the variables bound below as arguments *)
  fun binders (f : Truth.Expression) = case f of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), p))))) => nameOf x :: binders p
    | EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), p))))) => nameOf x :: binders p
    | EInject (HP (TpImpl (a, b))) => binders a @ binders b
    | EInject (HP (TpIff (a, b))) => binders a @ binders b
    | EInject (HP (TpConj l)) => List.concat (List.map binders l)
    | ELet (a, _, x) => nameOf x :: binders a
    | _ => []
  fun distinct [] = [] | distinct (x :: r) = x :: distinct (List.filter (fn y => y <> x) r)
  (* the proof and the formula of the theorem named n *)
  fun theorem n =
    let val f = closedFormula n
    in
      if isSchema n then
        let
          fun atLetters s (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), g)))))) (Schema k) =
                let val s = Letter (nameOf x, distinct (binders g)) :: s in atLetters s g (k (EAnti (EVar x), Scope (0, s))) end
            | atLetters s (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), g)))))) (TermSchema k) =
                let val s = TermLetter (nameOf x) :: s in atLetters s g (k (EAnti (EVar x), Scope (0, s))) end
            | atLetters s g p = (made p, formula s g)
        in atLetters [] f (named n) end
      else (made (proofOf named (ThmWithPrf.prf (ThmWithPrf.named_theorem n))), formula [] f)
    end

  (* ---- what the checker reads and prints ---- *)

  (* a formula or class as the checker prints it *)
  fun show i =
    let
      val word = ProofWords.wordOf i
      val parts = ProofWords.partsOf i
      fun without k = List.map show (List.take (parts, length parts - k))
      fun nth k = ProofWords.wordOf (List.nth (parts, k))
      fun group l = "(" ^ String.concatWith " " l ^ ")"
    in
      if word = "bound" then nth 0
      else if word = "param" orelse word = "name" then group [word, nth 0]
      else if word = "and" orelse word = "or" then group (word :: without 1)
      else if List.exists (fn w => w = word) ["pred", "op", "letter", "code"] then group (word :: nth (length parts - 1) :: without 2)
      else group (word :: List.map show parts)
    end

  (* the nodes before the last line of an entry, that line, and what the checker has to print *)
  type entry = int list * string * string
  fun line w n f = w ^ " " ^ n ^ " : " ^ show f

  (* [WHY] The definition by its formula: the checker makes the same formula from the symbol, the number of its arguments and the body. *)
  fun definition c : entry =
    let
      val name = PedestalDefinitions.def_name c
      val f = PedestalDefinitions.def_formula c
      val n = PedestalDefinitions.def_arity c
      fun under l 0 g k = k (l, g)
        | under l i (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), g)))))) k = under (Bound (nameOf x) :: l) (i - 1) g k
        | under _ _ _ _ = raise WORDS ("the definition " ^ name)
      fun entry w s i = ([i], "'" ^ name ^ " '" ^ s ^ " " ^ Int.toString n ^ " " ^ w, line w name (formula [] f))
    in
      under [] n f (fn (l, g) =>
        case g of
          EInject (HP (TpIff (EInject (HP (TpSymbol (s, _, _))), b))) => entry "definePred" s (formula l b)
        | EInject (HP (TpSymbol ("Eq", _, [EInject (HLO (VClass (EInject (HC (CpSymbol (s, _, _)))))), b]))) => entry "defineClass" s (value l b)
        | _ => under l 1 g (fn (l, EInject (HP (TpIff (EInject (HP (TpIn (_, EInject (HC (CpSymbol (s, _, _)))))), b)))) => entry "defineMember" s (formula l b)
                             | _ => raise WORDS ("the definition " ^ name)))
    end
  fun axiom (name, f) : entry = let val i = formula [] f in ([i], "'" ^ name ^ " axiom", line "axiom" name i) end
  fun theoremEntry n : entry = let val (p, f) = theorem n in ([p], "'" ^ n ^ " theorem", line "theorem" n f) end

  val axioms =
    [("axm_regularity", PEpsIndAx_prf), ("axm_exponent", PPowSetAx_prf), ("axm_equal_elements", PEqElemAx_prf), ("axm_heredity", PHeredityAx_prf),
     ("axm_size_limitation_elim", PSizeLimElimAx_prf), ("axm_size_limitation_intro", PSizeLimIntroAx_prf), ("axm_pair_set", PPairSetAx_prf),
     ("axm_omega_is_set", POmegaSetAx_prf), ("axm_tarski_universes", PTarskiAx_prf)]
  fun formulaOf q = mk_anti (#2 (parts (statement (Top (newTable ())) (Prf_id q))))

  (* The definitions with which the text of the checker begins (firstDefinitions): its rules speak of them. *)
  val first = ["def_is_set", "def_subclass", "def_class_eq"]
  (* [WHY] The definition of omega has no part that says that the element is a set (it follows from the regularity of an inductive set), so
     for the checker omega is a primitive operator and its definition an axiom. *)
  val primitive = [("def_omega", "omega")]

  fun signature_ () : entry list =
    let
      fun isDefinition n =
        not (PedestalDefinitions.is_alias n)
        andalso not (List.exists (fn m => m = n) first)
      fun entries n =
        case List.find (fn (m, _) => m = n) primitive of
          SOME (_, s) => [([], "'" ^ s ^ " primitive", "primitive " ^ s), axiom (n, PedestalDefinitions.lookup_formula n)]
        | NONE => [definition (PedestalDefinitions.lookup_cert n)]
    in
      List.concat (List.map entries (List.filter isDefinition (PedestalDefinitions.list_registered_names ())))
      @ List.map (fn (n, q) => axiom (n, formulaOf q)) axioms
    end
  fun firstEntries () = List.map (definition o PedestalDefinitions.lookup_cert) first

  fun write out entries = ProofWords.write out (fn _ => ("keep", "ref")) (List.map (fn (is, text, _) => (is, text)) entries)

  (* The theorems with the names, for one run of the checker: proofsK.txt is what the checker reads, theoremsK.txt what it has to print.
     The definitions and axioms come first, then as axioms the theorems that are cited and not among the names. [WHY] So the library can be
     checked in parts at the same time; that each such axiom is proved in an earlier part is seen from the output
     (tools/check_mktd1a_in_obt.py). *)
  fun export folder k names =
    let
      val theorems = List.map theoremEntry names
      val cited = ProofWords.collect (fn i => if ProofWords.wordOf i = "cite" then SOME (String.extract (ProofWords.wordOf (hd (ProofWords.partsOf i)), 1, NONE)) else NONE)
                    (List.concat (List.map #1 theorems))
      fun isIn l n = List.exists (fn m => m = n) l
      val assumed = List.filter (fn n => isIn cited n andalso not (isIn names n)) (ThmWithPrf.named_theorems ())
      val entries = signature_ () @ List.map (fn n => axiom (n, closedFormula n)) assumed @ theorems
      fun file name f = let val out = TextIO.openOut (folder ^ "/" ^ name ^ Int.toString k ^ ".txt") in f out; TextIO.closeOut out end
    in
      file "proofs" (fn out => write out entries);
      file "theorems" (fn out => (List.app (fn (_, _, l) => TextIO.output (out, l ^ "\n")) (firstEntries () @ entries); TextIO.output (out, "end\n")))
    end

  fun library () = ThmWithPrf.named_theorems ()
  (* the part k of n of the library, counted from 0 *)
  fun exportPart folder n k =
    let val names = library () val size = length names
        fun first i = i * size div n
    in export folder k (List.take (List.drop (names, first k), first (k + 1) - first k)) end
end;
