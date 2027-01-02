(* program/nbgt/nbgt_deduction.ML: recorded Hilbert proofs and the derived rules of NBGT.
   Load after nbgt_pedestal.ML. Untrusted: every thm comes from the axioms and rules of NBGTPedestal.
   Design and axiom choices: nbgt_pedestal.ML.dev.md. *)

(* [WHY] Named Hilbert steps (#8482, decision mktd3/outline-downloads): each step calls NBGTPedestal
   and keeps the step that built the theorem, so nbgt_pedestal.ML stays unchanged while NBGT.nbgt
   prints every proof as a DAG of explicit Hilbert inferences that replay to the pedestal theorem. *)
structure NBGTProof =
struct
  open NBGTLanguage
  structure K = NBGTPedestal

  datatype step =
    Axiom of string
  | Weakening of form * form
  | Frege of form * form * form
  | DoubleNeg of form
  | Inst of string * form * term
  | QuantImp of string * form * form
  | Refl of term
  | Leibniz of string * form * term * term
  | Mp of proof * proof
  | Gen of string * proof
  and proof = Proof of int * K.thm * step

  val next_id = ref 0
  fun mk th st = (next_id := !next_id + 1; Proof (!next_id, th, st))
  fun id_of (Proof (i, _, _)) = i
  fun thm_of (Proof (_, th, _)) = th
  fun step_of (Proof (_, _, st)) = st
  fun concl pr = K.concl (thm_of pr)

  fun axiom name = mk (K.axiom name) (Axiom name)
  fun weakening p q = mk (K.weakening p q) (Weakening (p, q))
  fun frege p q r = mk (K.frege p q r) (Frege (p, q, r))
  fun double_negation p = mk (K.double_negation p) (DoubleNeg p)
  fun instantiation x p t = mk (K.instantiation x p t) (Inst (x, p, t))
  fun quantified_implication x p q = mk (K.quantified_implication x p q) (QuantImp (x, p, q))
  fun refl t = mk (K.refl t) (Refl t)
  fun leibniz x p a b = mk (K.leibniz x p a b) (Leibniz (x, p, a, b))
  fun mp a b = mk (K.mp (thm_of a) (thm_of b)) (Mp (a, b))
  fun gen x a = mk (K.gen x (thm_of a)) (Gen (x, a))

  (* the names of the axioms of the theory that a proof cites, each once *)
  fun axioms_of root =
    let
      val seen = ref ([] : int list)
      fun add (n, acc) = if List.exists (fn m => m = n) acc then acc else n :: acc
      fun go (Proof (i, _, st), acc) =
        if List.exists (fn j => j = i) (!seen) then acc
        else (seen := i :: !seen;
              case st of
                  Axiom n => add (n, acc)
                | Mp (a, b) => go (b, go (a, acc))
                | Gen (_, a) => go (a, acc)
                | _ => acc)
    in go (root, []) end

  (* the axioms and the named theorems that a proof cites itself: the proofs of other theorems are not entered *)
  fun citations_of (named : (string * proof) list) root =
    let
      val seen = ref ([] : int list)
      fun add (n, acc) = if List.exists (fn m => m = n) acc then acc else n :: acc
      fun go (pr as Proof (i, _, st), acc) =
        if List.exists (fn j => j = i) (!seen) then acc
        else (seen := i :: !seen;
              case List.find (fn (_, other) => id_of other = i andalso i <> id_of root) named of
                  SOME (n, _) => add (n, acc)
                | NONE =>
                    case step_of pr of
                        Axiom n => add (n, acc)
                      | Mp (a, b) => go (b, go (a, acc))
                      | Gen (_, a) => go (a, acc)
                      | _ => acc)
    in go (root, []) end

  fun replay root =
    let
      val memo : (int * K.thm) list ref = ref []
      fun eval (Proof (i, _, st)) =
        case List.find (fn (j, _) => j = i) (!memo) of
          SOME (_, th) => th
        | NONE =>
            let
              val th =
                case st of
                  Axiom n => K.axiom n
                | Weakening (p, q) => K.weakening p q
                | Frege (p, q, r) => K.frege p q r
                | DoubleNeg p => K.double_negation p
                | Inst (x, p, t) => K.instantiation x p t
                | QuantImp (x, p, q) => K.quantified_implication x p q
                | Refl t => K.refl t
                | Leibniz (x, p, a, b) => K.leibniz x p a b
                | Mp (a, b) => K.mp (eval a) (eval b)
                | Gen (x, a) => K.gen x (eval a)
            in memo := (i, th) :: !memo; th end
    in eval root end
end;

(* Natural deduction, derived from the Hilbert-style pedestal. A sequent H |- p is kept together with
   the pedestal theorem |- h1 --> (h2 --> ... --> p); its rules (assume, impI, impE, raa, allI, allE,
   refl, subst, axiom) build that theorem with modus ponens, generalisation and the axioms of
   logic: this is the deduction theorem, run on each step. *)
structure NBGTDeduction =
struct
  local
    open NBGTLanguage
    structure K = NBGTProof
    val mp = K.mp
  in
    datatype sequent = Seq of form list * form * K.proof    (* hypotheses, conclusion, |- H => p *)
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
    (* the theorem of a sequent, for the hypotheses hs2, which include its own.
       [WHY] A new hypothesis in front costs one weakening. The general way, which uses each hypothesis once in all others, is taken
       only from the first old hypothesis on; this saves a seventh of NBGT.nbgt. *)
    fun lift hs2 (s as Seq (h, p, th)) =
      if hs2 = h then th
      else
        let
          fun general () =
            let fun go [] t = t
                  | go (g :: rest) t = go rest (app hs2 g (imps rest p) t (project hs2 g))
            in go h (weaken hs2 th) end
        in
          case hs2 of
            g :: rest => if List.exists (fn q => q = g) h then general () else mp (K.weakening (imps rest p) g) (lift rest s)
          | [] => general ()
        end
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
    (* H |- all x. p   gives   H |- p[t/x] *)
    fun allE t (s as Seq (h, All b, th)) =
          let val x = fresh b
              val q = instantiate t b
          in Seq (h, q, app h (All b) q (weaken h (K.instantiation x (instantiate (Free x) b) t)) th) end
      | allE _ _ = raise NBGT "allE: not a universal formula"
    (* subst x p:   H |- a = b  and  K |- p[a/x]   give   H, K |- p[b/x] *)
    fun subst x p (s as Seq (h, e as Eq (a, b), _)) (t as Seq (k, q, _)) =
          if NBGTLanguage.subst [(x, a)] p = q then
            let val hk = join h k
                val r = NBGTLanguage.subst [(x, b)] p
                val step = app hk e (Imp (q, r)) (weaken hk (K.leibniz x p a b)) (lift hk s)
            in Seq (hk, r, app hk q r step (lift hk t)) end
          else raise NBGT "subst: the theorem is not the instance"
      | subst _ _ _ _ = raise NBGT "subst: not an equation"
    (* a sequent without hypotheses is a theorem *)
    fun proof (Seq ([], _, pr)) = pr
      | proof _ = raise NBGT "theorem: hypotheses are left"
    fun theorem s = K.thm_of (proof s)
  end
end;

(* more derived rules, for the abbreviated connectives *)
structure NBGTRules =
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
    (* H |- p[t/x]   gives   H |- ex x. p *)
    fun exI x p t th =
      let val none = all x (neg p) in impI none (impE (allE t (assume none)) th) end
    (* H |- ex x. p  and  K, p |- r   give   H, K |- r, if x is not free in r, H, K *)
    fun exE x p th body =
      let val none = allI x (impI p (impE (assume (neg (concl body))) body))
      in raa (concl body) (impE th none) end
  end
end;
