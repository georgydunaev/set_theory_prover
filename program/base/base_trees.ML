(* program/base/base_trees.ML: natural deduction for BASE with proof terms. Load after
   base_deduction.ML. Untrusted: theorem compiles a proof term to pedestal steps.

   The same functions as BaseDeduction. There a sequent carries a pedestal theorem with all its
   hypotheses, and joining two lists of n hypotheses costs n * n pedestal steps. Here a sequent is a
   typed lambda term, and only a sequent without hypotheses is compiled. A hypothesis list
   h1, ..., hn becomes one premise ((h1 and h2) and ...), so a modus ponens costs one use of frege.
   compile ctx n gives |- p if n has no hypotheses, and |- premise --> p otherwise. *)
structure BaseTrees =
struct
  local
    open BaseLanguage
    structure I = BaseInstances
    structure K = BasePedestal
    structure B = BaseDeduction
  in
    datatype tree = Hyp | Th of K.thm | Ap of sequent * sequent | Lam of form * sequent | Gen of string * sequent
    and sequent = Seq of form list * form * tree * K.thm option ref
    fun hyps (Seq (h, _, _, _)) = h
    fun concl (Seq (_, p, _, _)) = p
    fun uses p s = List.exists (fn q => q = p) (hyps s)
    fun remove p h = List.filter (fn q => q <> p) h
    fun join h k = h @ List.filter (fn q => not (List.exists (fn r => r = q) h)) k
    fun node h p t = Seq (h, p, t, ref NONE)
    fun of_thm th = Seq ([], K.concl th, Th th, ref (SOME th))
    fun axiom name = of_thm (K.axiom name)
    fun refl t = of_thm (I.refl t)
    fun assume p = node [p] p Hyp
    fun impI p s = node (remove p (hyps s)) (case s of Seq (_, q, _, _) => Imp (p, q)) (Lam (p, s))
    fun ap f x = case concl f of
        Imp (_, q) => node (join (hyps f) (hyps x)) q (Ap (f, x)) | _ => raise BASE "impE: not an implication"
    fun allI x s =
      if List.exists (occurs x) (hyps s) then raise BASE ("allI: " ^ x ^ " is free in a hypothesis")
      else node (hyps s) (all x (concl s)) (Gen (x, s))

    (* the number of places of the hypothesis p, counted up to 2; none under a Gen x with x free in hs *)
    fun places p hs s =
      if not (uses p s) then 0
      else case s of
        Seq (_, _, Ap (f, x), _) => let val n = places p hs f in if n >= 2 then n else n + places p hs x end
      | Seq (_, _, Lam (q, b), _) => places p hs b
      | Seq (_, _, Gen (x, b), _) => if List.exists (occurs x) hs then 2 else places p hs b
      | _ => 1
    (* a hypothesis of f that a Lam above a place discharges would change its meaning *)
    fun captures p hs s =
      uses p s andalso
      (case s of
         Seq (_, _, Ap (f, x), _) => captures p hs f orelse captures p hs x
       | Seq (_, _, Lam (q, b), _) => List.exists (fn h => h = q) hs orelse captures p hs b
       | Seq (_, _, Gen (x, b), _) => List.exists (occurs x) hs orelse captures p hs b
       | _ => false)
    fun put p f s =
      if not (uses p s) then s
      else case s of
        Seq (_, _, Hyp, _) => f
      | Seq (_, _, Ap (g, x), _) => ap (put p f g) (put p f x)
      | Seq (_, _, Lam (q, b), _) => impI q (put p f b)
      | Seq (_, _, Gen (x, b), _) => allI x (put p f b)
      | _ => s
    fun small f = List.null (hyps f) orelse (case f of Seq (_, _, Hyp, _) => true | _ => false)
    fun impE f x =
      case concl f of
        Imp (p, _) =>
          if p <> concl x then raise BASE "impE: not the premise"
          else (case f of
                  Seq (_, _, Lam (q, b), _) =>
                    if not (uses q b) then b
                    else if (small x orelse places q (hyps x) b <= 1) andalso not (captures q (hyps x) b)
                    then put q x b else ap f x
                | _ => ap f x)
      | _ => raise BASE "impE: not an implication"

    (* pedestal steps under one premise g *)
    local
      val (G, P, Q) = (Meta ("G_", []), Meta ("P_", []), Meta ("Q_", []))
      val gp = B.assume (conj G P)
      val first = B.theorem (B.impI (conj G P) (B.conjE1 gp))
      val second = B.theorem (B.impI (conj G P) (B.conjE2 gp))
      val curry =
        let val h = Imp (conj G P, Q)
        in B.theorem (B.impI h (B.impI G (B.impI P (B.impE (B.assume h) (B.conjI (B.assume G) (B.assume P)))))) end
      fun put2 g p th = K.inst_meta "P_" [] p (K.inst_meta "G_" [] g th)
    in
      fun first_of g p = put2 g p first
      fun second_of g p = put2 g p second
      fun curried g p th = case K.concl th of
          Imp (_, q) => K.mp (K.inst_meta "Q_" [] q (put2 g p curry)) th | _ => raise BASE "curried"
    end
    (* Instances with the premise g put in last, so that the other steps do not copy it; g is by
       far the largest formula. The slow general instance is used if the small formulas contain
       metavariables of the axioms. *)
    fun plain p = I.without_axiom_metas p
    fun constant g th =
      let val p = K.concl th
      in if plain p then K.mp (K.inst_meta "Q" [] g (K.inst_meta "P" [] p (K.axiom "weakening"))) th
         else K.mp (I.weakening p g) th end
    fun frege g a q =
      if plain a andalso plain q
      then K.inst_meta "P" [] g (K.inst_meta "R" [] q (K.inst_meta "Q" [] a (K.axiom "frege"))) else I.frege g a q
    fun apply_under g f x =     (* |- g --> (a --> q),  |- g --> a *)
      case K.concl f of
        Imp (_, Imp (a, q)) => K.mp (K.mp (frege g a q) f) x | _ => raise BASE "apply_under"
    local
      val (G, P, Q) = (Meta ("G_", []), Meta ("P_", []), Meta ("Q_", []))
      val (gp, pq, gpq) = (Imp (G, P), Imp (P, Q), Imp (G, Imp (P, Q)))
      (* (p --> q) --> ((g --> p) --> (g --> q))  and  p --> ((g --> (p --> q)) --> (g --> q)) *)
      val chain = B.theorem (B.impI pq (B.impI gp (B.impI G (B.impE (B.assume pq) (B.impE (B.assume gp) (B.assume G))))))
      val argument = B.theorem (B.impI P (B.impI gpq (B.impI G (B.impE (B.impE (B.assume gpq) (B.assume G)) (B.assume P)))))
      fun put3 g p q th = K.inst_meta "G_" [] g (K.inst_meta "Q_" [] q (K.inst_meta "P_" [] p th))
    in
      fun compose gp pq =       (* |- g --> p,  |- p --> q *)
        case (K.concl gp, K.concl pq) of
          (Imp (g, p), Imp (_, q)) => K.mp (K.mp (put3 g p q chain) pq) gp | _ => raise BASE "compose"
      fun apply_to g f x =      (* |- g --> (p --> q),  |- p *)
        case K.concl f of
          Imp (_, Imp (p, q)) => K.mp (K.mp (put3 g p q argument) x) f | _ => raise BASE "apply_to"
    end

    (* (premise, for each hypothesis a function that proves premise --> hypothesis) *)
    type context = (form * (form * (unit -> K.thm)) list) option
    fun once f = let val r = ref NONE in fn () => case !r of SOME x => x | NONE => let val x = f () in (r := SOME x; x) end end
    fun extend (NONE : context) p : context = SOME (p, [(p, fn () => B.identity p)])
      | extend (SOME (g, table)) p =
          SOME (conj g p, (p, once (fn () => second_of g p)) ::
                          List.map (fn (h, f) => (h, once (fn () => compose (first_of g p) (f ())))) table)
    fun from_hyps hs : context = List.foldl (fn (h, c) => extend c h) NONE hs
    fun prove_hyp table h = case List.find (fn (q, _) => q = h) table of
        SOME (_, f) => f () | NONE => raise BASE "compile: a hypothesis is missing"

    fun size p = let val n = ref 0 in all_terms (fn _ => fn _ => (n := !n + 1; true)) 0 p; !n end
    val pair_rule =     (* A --> (B --> A and B) *)
      let val (A, C) = (Meta ("A_", []), Meta ("B_", []))
      in B.theorem (B.impI A (B.impI C (B.conjI (B.assume A) (B.assume C)))) end
    (* g --> the premise of from_hyps hs, with hs in reverse order *)
    fun tuple g table rev_hs =
      case rev_hs of
        [] => raise BASE "compile"
      | [h] => prove_hyp table h
      | h :: rest =>
          let val c = case from_hyps (List.rev rest) of SOME (c, _) => c | NONE => raise BASE "compile"
          in apply_under g (compose (tuple g table rest) (K.inst_meta "B_" [] h (K.inst_meta "A_" [] c pair_rule))) (prove_hyp table h) end

    fun compile (ctx : context) (s as Seq (hs, p, t, cache)) : K.thm =
      if List.null hs then
        (case !cache of
           SOME th => th
         | NONE =>
             let val th = case t of
                   Th th => th
                 | Ap (f, x) => K.mp (compile NONE f) (compile NONE x)
                 | Lam (q, b) => if uses q b then compile (extend NONE q) b else constant q (compile NONE b)
                 | Gen (x, b) => K.gen x (compile NONE b)
                 | Hyp => raise BASE "compile"
             in (cache := SOME th; th) end)
      else
        let
          val (g, table) = case ctx of SOME c => c | NONE => raise BASE "compile: no context"
          fun own () = compose (tuple g table (List.rev hs)) (compile (from_hyps hs) s)
          (* a part that uses little of a large premise is compiled under its own premise *)
          fun lighter () = List.length hs < List.length table andalso
                           4 * List.foldl (fn (h, n) => n + size h) 0 hs < size g
        in
          case t of
            Hyp => prove_hyp table p
          | Th _ => raise BASE "compile"
          | Ap (f, x) =>
              if lighter () then own ()
              else if List.null (hyps f) then compose (compile ctx x) (compile NONE f)
              else if List.null (hyps x) then apply_to g (compile ctx f) (compile NONE x)
              else apply_under g (compile ctx f) (compile ctx x)
          | Lam (q, b) =>
              if lighter () then own ()
              else if uses q b then curried g q (compile (extend ctx q) b)
              else compose (compile ctx b) (I.weakening (concl b) q)
          | Gen (x, b) =>
              if occurs x g orelse lighter () then own ()
              else
                let val th = compile ctx b
                in case K.concl th of
                     Imp (_, q) => K.mp (I.quantified_implication g (abstract x q)) (K.gen x th)
                   | _ => raise BASE "compile" end
        end
    fun theorem s = if List.null (hyps s) then compile NONE s else raise BASE "theorem: hypotheses are left"

    (* the derived rules of BaseDeduction *)
    fun raa p s =
      if concl s = Bot then impE (of_thm (I.double_negation p)) (impI (neg p) s) else raise BASE "raa: not a contradiction"
    fun allE t s = case concl s of
        All b => impE (of_thm (I.instantiation b t)) s | _ => raise BASE "allE: not a universal formula"
    fun subst x p e s =
      case concl e of
        Eq (a, b) => impE (impE (of_thm (I.leibniz x p a b)) e) s | _ => raise BASE "subst: not an equation"
    fun conjI a b = let val h = Imp (concl a, neg (concl b)) in impI h (impE (impE (assume h) a) b) end
    fun conj_parts th =
      case concl th of Imp (Imp (p, Imp (q, Bot)), Bot) => (p, q) | _ => raise BASE "not a conjunction"
    fun conjE1 th = let val (p, q) = conj_parts th in impE (of_thm (first_of p q)) th end
    fun conjE2 th = let val (p, q) = conj_parts th in impE (of_thm (second_of p q)) th end
    fun exI x p t th = let val none = all x (neg p) in impI none (impE (allE t (assume none)) th) end
    fun exE x p th body =
      let val none = allI x (impI p (impE (assume (neg (concl body))) body))
      in raa (concl body) (impE th none) end
  end
end;
