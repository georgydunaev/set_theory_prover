(* program/mktds/mktds_from_base.ML: theorems of BASE, proved again in MKTDS from their recorded proofs. Load after
   mktds_deduction.ML, mktds_base_recorder.ML and the theorems of BASE. Untrusted.

   theorem s: a closed proof tree s of BaseTrees, its statement in the normal form of MKTDSDeduction. The leaves of
   a tree are theorems of the pedestal of BASE: axioms of BASE under the rules mp, gen and the two instantiations.
   The instantiations are moved up to the axioms, where they choose the instance. *)
structure MKTDSFromBase =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction
    structure B = BaseLanguage
    structure R = MKTDSBaseRecorder
    structure T = BaseTrees
  in
    fun height_t t = case t of
        B.App (_, ts) => List.foldl Int.max 0 (List.map height_t ts) | B.Abs p => height_f p + 1 | _ => 0
    and height_f p = case p of
        B.Bot => 0 | B.In (s, t) => Int.max (height_t s, height_t t) | B.Eq (s, t) => Int.max (height_t s, height_t t)
      | B.Imp (a, b) => Int.max (height_f a, height_f b) | B.All a => height_f a + 1
      | B.Meta _ => raise MKTDS "a metavariable of BASE is left"
    (* a formula of BASE in normal form; xs: the names of the binders above, the innermost first *)
    fun term xs t =
      case t of
        B.Bound i => Var (List.nth (xs, i))
      | B.Free x => Var (V x)
      | B.App (_, ts) => choice (term xs (hd ts))
      | B.Abs p => let val x = binder (height_f p + 1) in class x (form (x :: xs) p) end
    and form xs p =
      case p of
        B.Bot => bot () | B.In (s, t) => mem (term xs s) (term xs t) | B.Eq (s, t) => eq (term xs s) (term xs t)
      | B.Imp (a, b) => imp (form xs a) (form xs b)
      | B.All a => let val x = binder (height_f a + 1) in all x (form (x :: xs) a) end
      | B.Meta _ => raise MKTDS "a metavariable of BASE is left"

    datatype step = Put_term of string * B.term | Put_meta of string * string list * B.form
    (* the first step of the list was done first *)
    fun after steps p = List.foldl (fn (Put_term (x, t), p) => B.subst [(x, t)] p
                                     | (Put_meta (m, xs, q), p) => B.inst_meta m xs q p) p steps
    fun after_term steps t = case after steps (B.Eq (t, t)) of B.Eq (t, _) => t | _ => raise MKTDS "after_term"

    fun leaf steps (R.Theorem (origin, _)) =
      case origin of
        R.Mp (s, t) => impE (leaf steps s) (leaf steps t)
      | R.Term (x, u, t) => leaf (Put_term (x, u) :: steps) t
      | R.Meta (m, xs, p, t) => leaf (Put_meta (m, xs, p) :: steps) t
      | R.Gen (x, t) =>
          let val y as V name = fresh () in generalise name (leaf (Put_term (x, B.Free name) :: steps) t) end
      | R.Axiom name => axiom_of steps name
    and generalise name th =       (* the binder is named as in the normal form *)
      let val th = allI (V name) th val y = binder (height (concl th))
      in if y = V name then th else allI y (allE (Var y) th) end
    and axiom_of steps name =
      let
        fun meta m = after steps (B.Meta (m, []))
        fun value x = term [] (after_term steps (B.Free x))
        val z = "@z"
        fun about x = after steps (B.Meta ("F", [x]))
        val body = fn () => about (B.Free z)
        fun under f = form [] (f (body ()))
        val universal = B.all z
        fun known p = convert (form [] (after steps p)) (axiom name none)
      in
        case name of
          "weakening" => let val (p, q) = (form [] (meta "P"), form [] (meta "Q")) in impIs [p, q] (assume p) end
        | "frege" =>
            let val (p, q, r) = (form [] (meta "P"), form [] (meta "Q"), form [] (meta "R"))
                val (h, k) = (imp p (imp q r), imp p q)
            in impIs [h, k, p] (impE (impE (assume h) (assume p)) (impE (assume k) (assume p))) end
        | "double_negation" => axiom "double_negation" (put_exprs [("P", form [] (meta "P"))])
        | "instantiation" =>
            let val h = under universal
            in impI h (convert (form [] (about (B.Free "y"))) (allE (value "y") (assume h))) end
        | "quantified_implication" =>
            let val p = meta "P" val (h, p') = (form [] (universal (B.Imp (p, body ()))), form [] p)
            in impIs [h, p'] (generalise z (convert (form [] (body ())) (impE (allE (Var (V z)) (assume h)) (assume p')))) end
        | "refl" => refl (value "x")
        | "leibniz" =>
            let val (s, t) = (value "x", value "y")
                val (e, p, q) = (eq s t, form [] (about (B.Free "x")), form [] (about (B.Free "y")))
                val f = under (fn p => p)
            in impIs [e, p] (convert q (impE (replace (V z) f (assume e)) (convert (put [] s (V z) f) (assume p)))) end
        | "comprehension_elim" =>
            (case (term [] (B.Abs (B.abstract z (body ()))), fresh ()) of
               (Node (_, [y], [p]), V x) => generalise x (class_elim y p (Var (V x))) | _ => raise MKTDS name)
        | "comprehension_intro" =>
            (case (term [] (B.Abs (B.abstract z (body ()))), fresh ()) of
               (Node (_, [y], [p]), V x) =>
                 convert (form [] (after steps (B.all_set "x" (B.Imp (B.Meta ("F", [B.Free "x"]), B.mem (B.v "x") (B.class z (B.Meta ("F", [B.Free z]))))))))
                   (generalise x (class_intro y p (Var (V x))))
             | _ => raise MKTDS name)
        | _ => (case List.find (fn (n, _) => n = name) B.axioms of SOME (_, p) => known p | NONE => raise MKTDS name)
      end

    (* H |- p in normal form. Closed parts are proved once; the reference in a tree is its identity. *)
    val done : (R.theorem option ref * thm) list ref = ref []
    fun tree (T.Seq (hs, p, t, key)) =
      case List.find (fn (k, _) => k = key) (!done) of
        SOME (_, th) => th
      | NONE =>
          let
            val th = case t of
                T.Hyp => assume (form [] p)
              | T.Th th => leaf [] th
              | T.Ap (f, x) => impE (tree f) (tree x)
              | T.Lam (q, b) => impI (form [] q) (tree b)
              | T.Gen (x, b) => generalise x (tree b)
          in (if null hs then done := (key, th) :: !done else (); th) end
    fun theorem s =
      let val th = tree s
      in if null (hyps th) andalso concl th = form [] (T.concl s) then th else raise MKTDS "from BASE: another statement" end
  end
end;
