(* program/nbgt/nbgt_theorems.ML: derived rules and the few theorems of NBGT.
   Load after nbgt_kernel.ML. Untrusted: every thm comes from the axioms and rules of NBGTKernel.
   FROZEN: see nbgt_kernel.ML.dev.md before changing anything. *)

(* Natural deduction, derived from the Hilbert-style kernel. A sequent H |- p is kept together with
   the kernel theorem |- h1 --> (h2 --> ... --> p); its rules (assume, impI, impE, raa, allI, allE,
   refl, subst, axiom) build that theorem with modus ponens, generalisation and the axioms of
   logic: this is the deduction theorem, run on each step. *)
structure NBGTDeduction =
struct
  local
    open NBGTLanguage
    structure K = NBGTKernel
    val mp = K.mp
  in
    datatype sequent = Seq of form list * form * K.thm      (* hypotheses, conclusion, |- H => p *)
    fun hyps (Seq (h, _, _)) = h
    fun concl (Seq (_, p, _)) = p

    (* H => p *)
    fun imps hs p = List.foldr Imp p hs
    (* |- p --> p *)
    fun identity p =
      mp (mp (K.frege p (Imp (p, p)) p) (K.weakening p (Imp (p, p)))) (K.weakening p p)
    (* |- a --> b   gives   |- (g --> a) --> (g --> b) *)
    fun under g th =
      case K.concl th of
        Imp (a, b) => mp (K.frege g a b) (mp (K.weakening (K.concl th) g) th)
      | _ => raise NBGT "under: not an implication"
    (* |- a --> b  and  |- b --> c   give   |- a --> c *)
    fun compose ab bc =
      case K.concl ab of
        Imp (a, _) => mp (under a bc) ab
      | _ => raise NBGT "compose: not an implication"
    (* |- p   gives   |- H => p *)
    fun weaken hs th = List.foldr (fn (h, t) => mp (K.weakening (K.concl t) h) t) th hs
    (* |- (H => (a --> b)) --> ((H => a) --> (H => b)) *)
    fun distribute [] a b = identity (Imp (a, b))
      | distribute (g :: hs) a b =
          compose (under g (distribute hs a b)) (K.frege g (imps hs a) (imps hs b))
    (* |- H => (a --> b)  and  |- H => a   give   |- H => b *)
    fun app hs a b f x = mp (mp (distribute hs a b) f) x
    (* |- H => p, for p in H *)
    fun project [] _ = raise NBGT "project: not a hypothesis"
      | project (h :: hs) p =
          if h = p then
            let fun from [] = identity p
                  | from (g :: gs) = compose (from gs) (K.weakening (imps gs p) g)
            in from hs end
          else let val t = project hs p in mp (K.weakening (K.concl t) h) t end
    (* the theorem of a sequent, for the hypotheses hs2, which include its own *)
    fun lift hs2 (Seq (h, p, th)) =
      if hs2 = h then th
      else
        let fun go [] t = t
              | go (g :: rest) t = go rest (app hs2 g (imps rest p) t (project hs2 g))
        in go h (weaken hs2 th) end
    (* |- all x. (H => p)   gives   |- H => all x. p, if x is not free in H *)
    fun push [] x p = identity (all x p)
      | push (g :: gs) x p =
          compose (K.quantified_implication x g (imps gs p)) (under g (push gs x p))

    fun remove p h = List.filter (fn q => q <> p) h
    fun join h k = h @ List.filter (fn q => not (List.exists (fn r => r = q) h)) k
    fun fresh p =
      let fun try i = let val x = "v" ^ Int.toString i in if occurs x p then try (i + 1) else x end
      in try 0 end

    fun of_thm th = Seq ([], K.concl th, th)
    fun axiom name = of_thm (K.axiom name)
    fun refl x = of_thm (K.refl x)
    fun assume p = Seq ([p], p, identity p)                 (* p |- p *)
    (* H |- q   gives   H - p |- p --> q *)
    fun impI p (s as Seq (h, q, _)) =
      let val h' = remove p h in Seq (h', Imp (p, q), lift (h' @ [p]) s) end
    (* H |- p --> q  and  K |- p   give   H, K |- q *)
    fun impE (s as Seq (h, Imp (p, q), _)) (t as Seq (k, r, _)) =
          if p = r then let val hk = join h k in Seq (hk, q, app hk p q (lift hk s) (lift hk t)) end
          else raise NBGT "impE: not the premise"
      | impE _ _ = raise NBGT "impE: not an implication"
    (* H |- Bot   gives   H - (not p) |- p *)
    fun raa p (s as Seq (h, Bot, _)) =
          let val h' = remove (neg p) h
          in Seq (h', p, app h' (neg (neg p)) p (weaken h' (K.double_negation p)) (lift (h' @ [neg p]) s)) end
      | raa _ _ = raise NBGT "raa: not a contradiction"
    (* H |- p   gives   H |- all x. p, x not free in H *)
    fun allI x (Seq (h, p, th)) =
      if List.exists (occurs x) h then raise NBGT ("allI: " ^ x ^ " is free in a hypothesis")
      else Seq (h, all x p, mp (push h x p) (K.gen x th))
    (* H |- all x. p   gives   H |- p[y/x] *)
    fun allE y (s as Seq (h, All b, th)) =
          let val x = fresh b
              val q = instantiate y b
          in Seq (h, q, app h (All b) q (weaken h (K.instantiation x (instantiate x b) y)) th) end
      | allE _ _ = raise NBGT "allE: not a universal formula"
    (* subst x p:   H |- a = b  and  K |- p[a/x]   give   H, K |- p[b/x] *)
    fun subst x p (s as Seq (h, e as Eq (Free a, Free b), _)) (t as Seq (k, q, _)) =
          if rename [(x, a)] p = q then
            let val hk = join h k
                val r = rename [(x, b)] p
                val step = app hk e (Imp (q, r)) (weaken hk (K.leibniz x p a b)) (lift hk s)
            in Seq (hk, r, app hk q r step (lift hk t)) end
          else raise NBGT "subst: the theorem is not the instance"
      | subst _ _ _ _ = raise NBGT "subst: not an equation"
    (* a sequent without hypotheses is a theorem *)
    fun theorem (Seq ([], _, th)) = th
      | theorem _ = raise NBGT "theorem: hypotheses are left"
  end
end;

structure NBGTTheorems =
struct
  local open NBGTLanguage NBGTDeduction in
    (* derived rules; H, K are the hypotheses of the premises *)
    fun contradiction p th = raa p th                       (* H |- Bot   gives   H |- p *)
    fun conjI a b =
      let val h = Imp (concl a, neg (concl b)) in impI h (impE (impE (assume h) a) b) end
    fun conj_parts th =
      case concl th of
        Imp (Imp (p, Imp (q, Bot)), Bot) => (p, q)
      | _ => raise NBGT "not a conjunction"
    fun conjE1 th =
      let val (p, q) = conj_parts th
      in raa p (impE th (impI p (raa (neg q) (impE (assume (neg p)) (assume p))))) end
    fun conjE2 th =
      let val (p, q) = conj_parts th in raa q (impE th (impI p (assume (neg q)))) end
    fun disjI1 th q = impI (neg (concl th)) (contradiction q (impE (assume (neg (concl th))) th))
    fun disjI2 p th = impI (neg p) th
    (* H |- p or q,  K, p |- r  and  L, q |- r   give   H, K, L |- r *)
    fun disjE p q th left right =
      let val no = assume (neg (concl left))
      in raa (concl left) (impE no (impE (impI q right) (impE th (impI p (impE no left))))) end
    (* H |- p[y/x]   gives   H |- ex x. p *)
    fun exI x p y th =
      let val none = all x (neg p) in impI none (impE (allE y (assume none)) th) end
    (* H |- ex x. p  and  K, p |- r   give   H, K |- r, if x is not free in r, H, K *)
    fun exE x p th body =
      let val none = allI x (impI p (impE (assume (neg (concl body))) body))
      in raa (concl body) (impE th none) end
  end

  local
    open NBGTLanguage NBGTDeduction
    val at = allE

    fun member_is_set x a = exI "y" (mem x "y") a (assume (mem x a))          (* x in a |- Set x *)
    fun symmetric th x a = subst x (eq x a) th (refl a)                        (* a = b |- b = a *)

    val eq_symmetric =
      allI "a" (allI "b" (impI (eq "a" "b") (symmetric (assume (eq "a" "b")) "x" "a")))

    val members_are_sets = allI "x" (allI "a" (impI (mem "x" "a") (member_is_set "x" "a")))

    val empty_unique =
      let
        val (ea, eb) = (use_abbr is_empty ["a"], use_abbr is_empty ["b"])
        fun from e a b = impI (mem "x" a) (contradiction (mem "x" b) (impE (at "x" (assume e)) (assume (mem "x" a))))
        val same = allI "x" (conjI (from ea "a" "b") (from eb "b" "a"))
      in allI "a" (allI "b" (impI ea (impI eb (impE (at "b" (at "a" (axiom "extensionality"))) same)))) end

    (* the intersection of a class and its complement *)
    val empty_class =
      let
        val compl = all_set "x" (iff (mem "x" "b") (neg (mem "x" "a")))
        val inter = all "x" (iff (mem "x" "c") (conj (mem "x" "a") (mem "x" "b")))
        val both = impE (conjE1 (at "x" (assume inter))) (assume (mem "x" "c"))
        val not_a = impE (conjE1 (impE (at "x" (assume compl)) (member_is_set "x" "c"))) (conjE2 both)
        val empty = allI "x" (impI (mem "x" "c") (impE not_a (conjE1 both)))
        val some = exI "c" (use_abbr is_empty ["c"]) "c" empty
      in exE "b" compl (at "a" (axiom "complement"))
           (exE "c" inter (at "b" (at "a" (axiom "intersection"))) some) end

    (* the complement of the empty class *)
    val universal_class =
      let
        val empty = use_abbr is_empty ["a"]
        val compl = all_set "x" (iff (mem "x" "b") (neg (mem "x" "a")))
        val member = impE (conjE2 (impE (at "x" (assume compl)) (assume (set "x")))) (at "x" (assume empty))
        val some = exI "v" (all_set "x" (mem "x" "v")) "b" (allI "x" (impI (set "x") member))
      in exE "a" empty empty_class (exE "b" compl (at "a" (axiom "complement")) some) end

    (* regularity for the set {x, x} *)
    val no_self_member =
      let
        val self = mem "x" "x"
        val x_set = member_is_set "x" "x"
        val single = conj (set "p") (upair "p" "x" "x")
        val members = conjE2 (assume single)
        val x_in_p = impE (conjE2 (at "x" members)) (disjI1 (refl "x") (eq "x" "x"))
        val meets = ex "z" (conj (mem "z" "u") (mem "z" "p"))
        val least = conj (mem "u" "p") (neg meets)
        val u_is_x = disjE (eq "u" "x") (eq "u" "x")
                       (impE (conjE1 (at "u" members)) (conjE1 (assume least)))
                       (assume (eq "u" "x")) (assume (eq "u" "x"))
        val x_in_u = subst "t" (mem "x" "t") (symmetric u_is_x "t" "u") (assume self)
        val met = exI "z" (conj (mem "z" "u") (mem "z" "p")) "x" (conjI x_in_u x_in_p)
        val regular = impE (impE (at "p" (axiom "regularity")) (conjE1 (assume single)))
                           (exI "u" (mem "u" "p") "x" x_in_p)
        val absurd = exE "u" least regular (impE (conjE2 (assume least)) met)
        val paired = impE (at "x" (impE (at "x" (axiom "pairing")) x_set)) x_set
      in allI "x" (impI self (exE "p" single paired absurd)) end

    val universal_class_is_proper =
      let val total = all_set "x" (mem "x" "v")
      in allI "v" (impI total (impI (set "v")
           (impE (at "v" no_self_member) (impE (at "v" (assume total)) (assume (set "v")))))) end

    (* the part "transitive" of Tarski's axiom *)
    val in_transitive_set =
      let
        val inside = conj (mem "x" "u") (use_abbr class_universe ["u"])
        val found = conj (set "u") inside
        val u = conjE2 (assume found)
        val goal = conj (set "u") (conj (mem "x" "u") (use_abbr transitive ["u"]))
        val here = conjI (conjE1 (assume found)) (conjI (conjE1 u) (conjE1 (conjE2 (conjE2 u))))
      in allI "x" (impI (set "x")
           (exE "u" found (impE (at "x" (axiom "tarski")) (assume (set "x"))) (exI "u" goal "u" here))) end
  in
    val theorems : (string * NBGTKernel.thm) list = List.map (fn (n, s) => (n, theorem s))
      [("eq_symmetric", eq_symmetric),
       ("members_are_sets", members_are_sets),
       ("empty_unique", empty_unique),
       ("empty_class", empty_class),
       ("universal_class", universal_class),
       ("no_self_member", no_self_member),
       ("universal_class_is_proper", universal_class_is_proper),
       ("in_transitive_set", in_transitive_set)]
  end
end;
