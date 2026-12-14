(* program/base/base_theorems.ML: derived rules and the few theorems of BASE. Load after base_kernel.ML. Untrusted: every thm comes from
   the axioms and rules of BaseKernel.
   FROZEN after its first version: see base_kernel.ML.dev.md before changing anything. *)

(* Instances of the axioms of logic. An axiom is a single formula with metavariables; an instance
   puts formulas for them (inst_meta) and terms for its free names (inst_term). Several are put
   at once by first renaming the axiom's own metavariables and names apart. *)
structure BaseInstances =
struct
  local
    open BaseLanguage
    structure K = BaseKernel
  in
    fun names p =
      let
        fun tn t =
          case t of
            Free x => [x] | Bound _ => []
          | App (_, ts) => List.concat (List.map tn ts) | Abs q => fn_ q
        and fn_ q =
          case q of
            In (s, t) => tn s @ tn t | Eq (s, t) => tn s @ tn t
          | Imp (a, b) => fn_ a @ fn_ b | All a => fn_ a
          | Meta (m, ts) => m :: List.concat (List.map tn ts) | Bot => []
      in fn_ p end
    (* a name of the form base_k that occurs in none of ps *)
    fun fresh_name base ps =
      let val used = List.concat (List.map names ps)
          fun try i = let val x = base ^ Int.toString i in 
                        if List.exists (fn y => y = x) used then try (i + 1) else x end
      in try 0 end

    (* none of P, Q, R, F is in p *)
    fun without_axiom_metas p =
      let
        fun tm t = case t of App (_, ts) => List.all tm ts | Abs q => fm q | _ => true
        and fm q =
          case q of
            In (s, t) => tm s andalso tm t | Eq (s, t) => tm s andalso tm t
          | Imp (a, b) => fm a andalso fm b | All a => fm a | Bot => true
          | Meta (m, ts) => not (List.exists (fn n => n = m) ["P", "Q", "R", "F"]) andalso List.all tm ts
      in fm p end

    (* the metavariables (name, params, body) and the free names (name, term), all at once *)
    fun instance name metas terms =
      if List.all (without_axiom_metas o #3) metas
         andalso List.all (fn (_, t) => without_axiom_metas (Eq (t, t))) terms
         andalso (case terms of [(_, a), (y, _)] => not (occurs y (Eq (a, a))) | _ => true)
      then    (* one after the other is the same here, and much faster for large formulas *)
        List.foldl (fn ((m, ps, body), th) => K.inst_meta m ps body th)
          (List.foldl (fn ((x, t), th) => K.inst_term x t th) (K.axiom name) terms) metas
      else
      let
        val inputs = K.concl (K.axiom name) :: List.map #3 metas @ List.map (fn (_, t) => Eq (t, t)) terms
        fun rename_meta ((m, ps, body), (th, acc)) =
          let val m' = fresh_name "M" (K.concl th :: inputs)
              val args = List.map Free ps
          in (K.inst_meta m ps (Meta (m', args)) th, (m', ps, body) :: acc) end
        fun rename_term ((x, t), (th, acc)) =
          let val x' = fresh_name "n" (K.concl th :: inputs) in (K.inst_term x (Free x') th, (x', t) :: acc) end
        val (th1, ms) = List.foldl rename_meta (K.axiom name, []) metas
        val (th2, ts) = List.foldl rename_term (th1, []) terms
        val th3 = List.foldl (fn ((m, ps, body), th) => K.inst_meta m ps body th) th2 ms
      in List.foldl (fn ((x, t), th) => K.inst_term x t th) th3 ts end

    fun weakening p q = instance "weakening" [("P", [], p), ("Q", [], q)] []
    fun frege p q r = instance "frege" [("P", [], p), ("Q", [], q), ("R", [], r)] []
    fun double_negation p = instance "double_negation" [("P", [], p)] []
    (* a formula with the parameter z for the bound variable of the quantifier body b *)
    fun unary b = let val z = fresh_name "z" [b] in (z, instantiate (Free z) b) end
    (* (all. b) --> b[t] *)
    fun instantiation b t = let val (z, p) = unary b in instance "instantiation" [("F", [z], p)] [("y", t)] end
    (* (all. (g --> b)) --> (g --> all. b) *)
    fun quantified_implication g b =
      let val (z, p) = unary b in instance "quantified_implication" [("P", [], g), ("F", [z], p)] [] end
    fun refl t = instance "refl" [] [("x", t)]
    (* a = b --> (p[a/x] --> p[b/x]) *)
    fun leibniz x p a b = instance "leibniz" [("F", [x], p)] [("x", a), ("y", b)]
  end
end;

(* Natural deduction, derived from the Hilbert-style kernel as in NBGT: a sequent H |- p is kept
   together with the kernel theorem |- h1 --> (h2 --> ... --> p). *)
structure BaseDeduction =
struct
  local
    open BaseLanguage BaseInstances
    structure K = BaseKernel
    val mp = K.mp
  in
    datatype sequent = Seq of form list * form * K.thm
    fun hyps (Seq (h, _, _)) = h
    fun concl (Seq (_, p, _)) = p

    fun imps hs p = List.foldr Imp p hs
    fun identity p = mp (mp (frege p (Imp (p, p)) p) (weakening p (Imp (p, p)))) (weakening p p)
    fun under g th =
      case K.concl th of
        Imp (a, b) => mp (frege g a b) (mp (weakening (K.concl th) g) th)
      | _ => raise BASE "under: not an implication"
    fun compose ab bc =
      case K.concl ab of Imp (a, _) => mp (under a bc) ab | _ => raise BASE "compose: not an implication"
    fun weaken hs th = List.foldr (fn (h, t) => mp (weakening (K.concl t) h) t) th hs
    fun distribute [] a b = identity (Imp (a, b))
      | distribute (g :: hs) a b = compose (under g (distribute hs a b)) (frege g (imps hs a) (imps hs b))
    fun app hs a b f x = mp (mp (distribute hs a b) f) x
    fun project [] _ = raise BASE "project: not a hypothesis"
      | project (h :: hs) p =
          if h = p then
            let fun from [] = identity p
                  | from (g :: gs) = compose (from gs) (weakening (imps gs p) g)
            in from hs end
          else let val t = project hs p in mp (weakening (K.concl t) h) t end
    fun lift hs2 (Seq (h, p, th)) =
      if hs2 = h then th
      else
        let fun go [] t = t
              | go (g :: rest) t = go rest (app hs2 g (imps rest p) t (project hs2 g))
        in go h (weaken hs2 th) end
    (* |- all x. (H => p)   gives   |- H => all x. p, if x is not free in H *)
    fun push [] x p = identity (all x p)
      | push (g :: gs) x p =
          compose (quantified_implication g (abstract x (imps gs p))) (under g (push gs x p))

    fun remove p h = List.filter (fn q => q <> p) h
    fun join h k = h @ List.filter (fn q => not (List.exists (fn r => r = q) h)) k

    fun of_thm th = Seq ([], K.concl th, th)
    fun axiom name = of_thm (K.axiom name)
    fun refl t = of_thm (BaseInstances.refl t)
    fun assume p = Seq ([p], p, identity p)
    fun impI p (s as Seq (h, q, _)) = let val h' = remove p h in Seq (h', Imp (p, q), lift (h' @ [p]) s) end
    fun impE (s as Seq (h, Imp (p, q), _)) (t as Seq (k, r, _)) =
          if p = r then let val hk = join h k in Seq (hk, q, app hk p q (lift hk s) (lift hk t)) end
          else raise BASE "impE: not the premise"
      | impE _ _ = raise BASE "impE: not an implication"
    fun raa p (s as Seq (h, Bot, _)) =
          let val h' = remove (neg p) h
          in Seq (h', p, app h' (neg (neg p)) p (weaken h' (double_negation p)) (lift (h' @ [neg p]) s)) end
      | raa _ _ = raise BASE "raa: not a contradiction"
    fun allI x (Seq (h, p, th)) =
      if List.exists (occurs x) h then raise BASE ("allI: " ^ x ^ " is free in a hypothesis")
      else Seq (h, all x p, mp (push h x p) (K.gen x th))
    fun allE t (Seq (h, All b, th)) =
          let val q = instantiate t b in Seq (h, q, app h (All b) q (weaken h (instantiation b t)) th) end
      | allE _ _ = raise BASE "allE: not a universal formula"
    (* H |- a = b  and  K |- p[a/x]   give   H, K |- p[b/x] *)
    fun subst x p (s as Seq (h, e as Eq (a, b), _)) (t as Seq (k, q, _)) =
          if BaseLanguage.subst [(x, a)] p = q then
            let val hk = join h k
                val r = BaseLanguage.subst [(x, b)] p
                val step = app hk e (Imp (q, r)) (weaken hk (leibniz x p a b)) (lift hk s)
            in Seq (hk, r, app hk q r step (lift hk t)) end
          else raise BASE "subst: the theorem is not the instance"
      | subst _ _ _ _ = raise BASE "subst: not an equation"
    fun theorem (Seq ([], _, th)) = th
      | theorem _ = raise BASE "theorem: hypotheses are left"

    (* derived rules for the abbreviated connectives *)
    fun conjI a b = let val h = Imp (concl a, neg (concl b)) in impI h (impE (impE (assume h) a) b) end
    fun conj_parts th =
      case concl th of Imp (Imp (p, Imp (q, Bot)), Bot) => (p, q) | _ => raise BASE "not a conjunction"
    fun conjE1 th =
      let val (p, q) = conj_parts th
      in raa p (impE th (impI p (raa (neg q) (impE (assume (neg p)) (assume p))))) end
    fun conjE2 th = let val (p, q) = conj_parts th in raa q (impE th (impI p (assume (neg q)))) end
    fun exI x p t th = let val none = all x (neg p) in impI none (impE (allE t (assume none)) th) end
    fun exE x p th body =
      let val none = allI x (impI p (impE (assume (neg (concl body))) body))
      in raa (concl body) (impE th none) end

    (* |- all x. x in {y | F(y)} <-> Set x and F(x):  the two axioms of comprehension in one *)
    val comprehension : K.thm =
      let
        val (x, t) = (v "x", class "y" (mF (v "y")))
        val (is_in, has) = (assume (mem x t), assume (conj (set x) (mF x)))
        val elim = conjI (exI "y" (mem x (v "y")) t is_in) (impE (allE x (axiom "comprehension_elim")) is_in)
        val intro = impE (impE (allE x (axiom "comprehension_intro")) (conjE1 has)) (conjE2 has)
      in theorem (allI "x" (conjI (impI (mem x t) elim) (impI (conj (set x) (mF x)) intro))) end
  end
end;

structure BaseTheorems =
struct
  local
    open BaseLanguage BaseDeduction
    structure K = BaseKernel
    val (c, x) = (v "c", v "x")
    (* |- all x. x in {x | p} <-> Set x and p:  comprehension for the formula p *)
    fun members x p = of_thm (K.inst_meta "F" [x] p comprehension)

    (* For every formula F, {y | F(y)} is the only class whose elements are the sets x with F(x). *)
    val class_term_unique =
      let
        val t = class "y" (mF (v "y"))
        val p = all "x" (iff (mem x c) (conj (set x) (mF x)))
        val (in_c, in_t) = (allE x (assume p), allE x (of_thm comprehension))
        fun via a from to = impI (mem x a) (impE (conjE2 to) (impE (conjE1 from) (assume (mem x a))))
        val same = allI "x" (conjI (via c in_c in_t) (via t in_t in_c))
      in allI "c" (impI p (impE (allE t (allE c (axiom "extensionality"))) same)) end

    val empty_is_empty =
      allI "x" (impI (mem x empty) (conjE2 (impE (conjE1 (allE x (members "x" Bot))) (assume (mem x empty)))))

    val universal_class =
      let val truth = impI Bot (assume Bot)
      in allI "x" (impI (set x) (impE (conjE2 (allE x (members "x" (neg Bot)))) (conjI (assume (set x)) truth))) end

    (* Russell's class is proper, so comprehension needs its premise Set x *)
    val russell_class_is_proper =
      let
        val r = class "x" (neg (mem x x))
        val rr = allE r (members "x" (neg (mem x x)))
        val out = impI (mem r r) (impE (conjE2 (impE (conjE1 rr) (assume (mem r r)))) (assume (mem r r)))
      in impI (set r) (impE out (impE (conjE2 rr) (conjI (assume (set r)) out))) end
  in
    val theorems : (string * K.thm) list = List.map (fn (n, s) => (n, theorem s))
      [("class_term_unique", class_term_unique),
       ("empty_is_empty", empty_is_empty),
       ("universal_class", universal_class),
       ("russell_class_is_proper", russell_class_is_proper)]
  end
end;
