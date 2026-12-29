(* program/mktds/mktds_prover.ML: proof steps that search or rewrite. Untrusted: every
   result is a value of MKTDSPedestal.thm.

   by facts p           p by propositional logic from the theorems facts, whose hypotheses stay
   at ts th             the instance of a theorem all x1 ... xn. p, or all sets x1 ... xn. p, at the terms ts
   obtain th k          uses a theorem "for some x, p": k gets a new variable w and p[w/x] |- p[w/x]
   opened names p       (q, |- p --> q, |- q --> p), where q is p with the constants and function symbols names replaced
                        by their definitions; below a binder nothing is replaced *)
use "mktds/mktds_deduction.ML";
structure MKTDSProver =
struct
  local open MKTDSLanguage MKTDSPedestal MKTDSDeduction in
    fun all_set x p = bi "AllSet" x [p]
    fun all_in x a p = bi "AllIn" x [a, p]
    fun ex_in x a p = bi "ExIn" x [a, p]
    fun all_sets xs p = List.foldr (fn (x, p) => all_set x p) p xs
    fun conjs [p] = p | conjs (p :: ps) = conj p (conjs ps) | conjs [] = raise MKTDS "conjs"
    fun andIs [th] = th | andIs (th :: ths) = andI2 th (andIs ths) | andIs [] = raise MKTDS "andIs"
    (* the n parts of a conjunction *)
    fun parts 1 th = [th] | parts n th = andE1 th :: parts (n - 1) (andE2 th)

    (* ---- propositional logic: a closed tableau ---- *)
    (* H, not p |- Bot   gives   H |- p *)
    fun raa_not p th =
      let val no = imp p (bot ())
      in raa p (impE (impI (neg p) th) (notI p (impE (assume no) (assume p)))) end
    fun refute lits [] = raise MKTDS "by: the formula does not follow by propositional logic"
      | refute lits (th :: rest) =
          let
            val p = concl th
            fun closes other = List.find (fn l => concl l = other) lits
            fun literal () =
              case p of
                Node ("Not", _, [q]) => (case closes q of SOME l => notE th l | NONE => next ())
              | _ => (case closes (neg p) of SOME l => notE l th | NONE => next ())
            and next () = refute (th :: lits) rest
            val todo = refute lits
            (* the formulas that split the proof wait until nothing else is left *)
            fun split f = if List.exists (fn l => simple (concl l)) rest then todo (rest @ [th]) else f ()
          in
            case p of
              Node ("Bot", _, _) => th
            | Node ("And", _, _) => todo (andEs th @ rest)
            | Node ("Iff", _, _) => todo (iffE1 th :: iffE2 th :: rest)
            | Node ("Or", _, ps) => split (fn () => orE (bot ()) th (List.map (fn a => todo (assume a :: rest)) ps))
            | Node ("Imp", _, [a, b]) =>
                split (fn () =>
                  let val no = todo (assume (neg a) :: rest)
                  in if List.exists (fn h => h = neg a) (hyps no) then
                       let val yes = todo (assume b :: rest) in impE (impI b yes) (impE th (raa_not a no)) end
                     else no end)
            | Node ("Not", _, [q]) =>
                (case q of
                   Node ("Bot", _, _) => todo rest
                 | Node ("Not", _, [a]) => todo (raa_not a (notE th (assume (neg a))) :: rest)
                 | Node ("Imp", _, [a, b]) =>
                     todo (raa_not a (notE th (impI a (raa_not b (notE (assume (neg a)) (assume a))))) ::
                           notI b (notE th (impI a (assume b))) :: rest)
                 | Node ("Or", _, ps) =>
                     todo (List.map (fn (i, a) => notI a (notE th (into i ps (assume a)))) (numbered ps) @ rest)
                 | Node ("And", _, ps) =>
                     split (fn () =>
                       (* each member is proved, unless its negation is not needed for falsity *)
                       let
                         fun all_of proved [] = notE th (andI (List.rev proved))
                           | all_of proved (a :: more) =
                               let val no = todo (assume (neg a) :: rest)
                               in if List.exists (fn h => h = neg a) (hyps no) then all_of (raa_not a no :: proved) more else no end
                       in all_of [] ps end)
                 | Node ("Iff", _, [a, b]) =>
                     split (fn () =>
                       let fun way (a, b) = impI a (raa_not b (todo (assume a :: assume (neg b) :: rest)))
                       in notE th (iffI (way (a, b)) (way (b, a))) end)
                 | _ => literal ())
            | _ => literal ()
          end
    (* the formulas that do not split *)
    and simple p =
      case p of
        Node ("Or", _, _) => false | Node ("Imp", _, _) => false
      | Node ("Not", _, [Node ("And", _, _)]) => false | Node ("Not", _, [Node ("Iff", _, _)]) => false
      | _ => true
    fun by facts p = raa_not p (refute [] (assume (neg p) :: facts))

    (* ---- quantifiers ---- *)
    (* |- isSet t from the theorems sets, else as a hypothesis *)
    fun set_from sets t =
      case List.find (fn th => concl th = set t) sets of SOME th => th | NONE => assume (set t)
    (* the first n universal quantifiers with new names of the variables, so that no term put for one of them is caught by another *)
    fun renamed 0 th = th
      | renamed n th =
          let val w = fresh () in case concl th of
            Node ("All", _, _) => allI w (renamed (n - 1) (allE (Var w) th))
          | Node ("AllSet", _, _) => allSetI w (renamed (n - 1) (allSetE th (assume (set (Var w)))))
          | _ => raise MKTDS "at: no universal formula" end
    fun at_with sets ts th =
      List.foldl (fn (t, th) => case concl th of
          Node ("AllSet", _, _) => allSetE th (set_from sets t)
        | _ => allE t th) (if length ts < 2 then th else renamed (length ts) th) ts
    val at = at_with []
    fun allSetIs xs th = List.foldr (fn (x, th) => allSetI x th) th xs
    fun allIs xs th = List.foldr (fn (x, th) => allI x th) th xs
    fun obtain th k =
      case concl th of
        Node ("Ex", [x], [p]) =>
          let val w = fresh () val q = put [] (Var w) x p
          in exE (exE th (exI w q (Var x) (assume p))) (k (w, assume q)) end
      | Node ("ExIn", _, _) => obtain (impE (#1 (reduction (concl th))) th) k
      | _ => raise MKTDS "obtain: no existential formula"

    (* ---- definitions ---- *)
    fun open_def th = open_def_with (body_variables (concl th)) th
    (* the first subterm whose symbol is one of names; not below a binder *)
    fun find names e =
      case e of
        Node (s, xs, es) =>
          if member s names then SOME e
          else if null xs then List.foldl (fn (e, NONE) => find names e | (_, r) => r) NONE es else NONE
      | _ => NONE
    fun abstract t z e = if e = t then Var z else case e of Node (s, [], es) => Node (s, [], List.map (abstract t z) es) | _ => e
    fun opened names p =
      case find names p of
        NONE => same_form p
      | SOME t =>
          let
            val z = fresh ()
            val q = abstract t z p
            val e = unfold (body_variables t) t
            val (f, b) = (replace z q e, replace z q (sym e))
            val (r, g, c) = opened names (put [] (definiens e) z q)
          in (r, chain f g, chain c b) end
    (* H |- p gives H |- q, if they are equal after opening names *)
    fun up_to names q th =
      let val ((n, f, _), (m, _, b)) = (opened names (concl th), opened names q)
      in if n = m then impE b (impE f th) else raise MKTDS "up_to: different formulas" end
  end
end;
