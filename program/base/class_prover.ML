(* program/base/class_prover.ML: a proof search for class theories with a Hilbert-style pedestal, used for BASE.
   Untrusted: every result is a value of the pedestal's abstract type thm, built by its axioms and rules.

   ClassSequents: sequents H |- p over a Hilbert-style pedestal, with H sorted, so that joining two
   contexts costs a number of pedestal steps linear in their length.
   ClassProver: a connection tableau with iterative deepening over a surface syntax in which defined
   notions stay folded (Def, Pred). A closed tableau is replayed as a derivation of the pedestal. *)

structure ClassSurface =
struct
  (* surface syntax. B: bound variable (de Bruijn), N: name, V: unknown of the search (stamp, level, value),
     Def: function symbol or term abbreviation, Cls: class term; Pred: abbreviation of a formula.
     [WHY] The constructors have short names, so they are in the structure: MKTDS loads this file among its own *)
  datatype tm = B of int | N of string * int | V of int * int ref * tm option ref | Def of string * tm list | Cls of fm
  and fm = Fals | Mem of tm * tm | Equ of tm * tm | To of fm * fm | Al of fm | Pred of string * tm list

  (* surface connectives *)
  fun non p = To (p, Fals)
  fun both p q = non (To (p, non q))
  fun either p q = To (non p, q)
  fun equiv p q = both (To (p, q)) (To (q, p))
  fun is_set t = Pred ("isSet", [t])

  fun map_tm f d t =
    case t of
      B i => f d t | N _ => f d t
    | V (_, _, r) => (case !r of SOME u => map_tm f d u | NONE => f d t)
    | Def (g, ts) => Def (g, List.map (map_tm f d) ts)
    | Cls p => Cls (map_fm f (d + 1) p)
  and map_fm f d p =
    case p of
      Fals => Fals
    | Mem (s, t) => Mem (map_tm f d s, map_tm f d t)
    | Equ (s, t) => Equ (map_tm f d s, map_tm f d t)
    | To (a, b) => To (map_fm f d a, map_fm f d b)
    | Al a => Al (map_fm f (d + 1) a)
    | Pred (g, ts) => Pred (g, List.map (map_tm f d) ts)
  fun shift e t = if e = 0 then t else map_tm (fn d => fn B i => if i >= d then B (i + e) else B i | u => u) 0 t
  fun opening t p = map_fm (fn d => fn B i => if i = d then t else B i | u => u) 0 p
  fun put_names pairs p =
    map_fm (fn d => fn (u as N (x, _)) => (case List.find (fn (y, _) => y = x) pairs of SOME (_, t) => shift d t | NONE => u)
                     | u => u) 0 p
  fun abstracted x p = map_fm (fn d => fn (u as N (y, _)) => if x = y then B d else u | u => u) 0 p
end;

signature HILBERT =
sig
  type term
  type form
  type thm
  exception HILBERT of string
  val concl : thm -> form
  val mp : thm -> thm -> thm
  val gen : string -> thm -> thm
  val bot : form
  val imp : form * form -> form
  val dest_imp : form -> (form * form) option
  val all : string -> form -> form
  val at : form -> term -> form                         (* the body of a quantified formula at a term *)
  val equation : term -> term -> form
  val occurs : string -> form -> bool
  val put : string -> term -> form -> form              (* p[t/x] *)
  val compare : form * form -> order
  val weakening : form -> form -> thm
  val frege : form -> form -> form -> thm
  val double_negation : form -> thm
  val instantiation : form -> term -> thm               (* a quantified formula implies its instance *)
  val quantified_implication : string -> form -> form -> thm
  val refl : term -> thm
  val leibniz : string -> form -> term -> term -> thm
  (* surface syntax to the pedestal's language, all abbreviations expanded *)
  val term_of : ClassSurface.tm -> term
  val form_of : ClassSurface.fm -> form
  (* what the search unfolds: body of an abbreviation, params as names *)
  val predicate : string -> (string list * ClassSurface.fm) option
  val class_body : string -> (string list * ClassSurface.fm) option  (* the params and, with bound variable 0, the members *)
  (* t in surface syntax, p the members' condition at s:  |- s in t --> (isSet s and p), and back *)
  val member_elim : ClassSurface.tm * ClassSurface.tm * ClassSurface.fm -> thm
  val member_intro : ClassSurface.tm * ClassSurface.tm * ClassSurface.fm -> thm                (* |- (isSet s and p) --> s in t *)
  val extensionality : thm                              (* all a b. (all x. x in a <-> x in b) --> a = b *)
  val default : ClassSurface.tm                                      (* for an unknown that the search left open *)
end;

(* what the proof search needs of the sequents; base_recorder.ML has a second structure with this signature *)
signature CLASS_SEQUENTS =
sig
  structure H : HILBERT
  type seq
  val hyps : seq -> H.form list
  val goal : seq -> H.form
  val of_thm : H.thm -> seq
  val assume : H.form -> seq
  val impE : seq -> seq -> seq
  val impI : H.form -> seq -> seq
  val raa : H.form -> H.form -> seq -> seq
  val allI : string -> seq -> seq
  val allE : H.term -> seq -> seq
  val rewrite : string -> H.form -> H.term -> H.term -> seq -> seq -> seq
  val cut : seq -> seq -> seq
  val member : H.form -> H.form list -> bool
  val theorem : seq -> H.thm
end;

functor ClassSequents (H : HILBERT) =
struct
  structure H = H
  open H
  datatype seq = Seq of form list * form * thm
  fun hyps (Seq (h, _, _)) = h
  fun goal (Seq (_, p, _)) = p
  fun bad s = raise HILBERT s

  fun same (p, q) = H.compare (p, q) = EQUAL
  fun imps hs p = List.foldr imp p hs
  fun identity p = mp (mp (frege p (imp (p, p)) p) (weakening p (imp (p, p)))) (weakening p p)
  (* |- a --> b  gives  |- (g --> a) --> (g --> b) *)
  fun under g th =
    case dest_imp (concl th) of
      SOME (a, b) => mp (frege g a b) (mp (weakening (concl th) g) th)
    | NONE => bad "under"
  fun compose ab bc = case dest_imp (concl ab) of SOME (a, _) => mp (under a bc) ab | NONE => bad "compose"
  fun push_under hs th = List.foldr (fn (h, t) => mp (weakening (concl t) h) t) th hs
  fun maps_under hs th = List.foldr (fn (h, t) => under h t) th hs

  fun merge ([], k) = k
    | merge (h, []) = h
    | merge (p :: h, q :: k) =
        case H.compare (p, q) of
          EQUAL => p :: merge (h, k) | LESS => p :: merge (h, q :: k) | GREATER => q :: merge (p :: h, k)
  fun member p h = List.exists (fn q => same (p, q)) h

  (* |- (h => p) --> (k => p) for a sublist h of k *)
  fun widening [] [] p = identity p
    | widening [] (g :: k) p = compose (widening [] k p) (weakening (imps k p) g)
    | widening (h as q :: h') (g :: k) p =
        if same (q, g) then (if List.length h' = List.length k then identity (imps h p) else under g (widening h' k p))
        else compose (widening h k p) (weakening (imps k p) g)
    | widening _ [] _ = bad "widening"
  fun lift k (Seq (h, p, th)) =
    if List.length h = List.length k then th
    else if List.null h then push_under k th
    else mp (widening h k p) th

  (* |- (hs => (a --> b)) --> ((hs => a) --> (hs => b)) *)
  fun distribute [] a b = identity (imp (a, b))
    | distribute [g] a b = frege g a b
    | distribute (g :: hs) a b = compose (under g (distribute hs a b)) (frege g (imps hs a) (imps hs b))
  fun apply hs a b f x = mp (mp (distribute hs a b) f) x

  fun of_thm th = Seq ([], concl th, th)
  fun assume p = Seq ([p], p, identity p)
  fun impE (s as Seq (h, pq, sth)) (t as Seq (k, r, tth)) =
    case dest_imp pq of
      NONE => bad "impE: not an implication"
    | SOME (p, q) =>
        if not (same (p, r)) then bad "impE: not the premise"
        else if List.null h then Seq (k, q, mp (maps_under k sth) tth)
        else let val hk = merge (h, k) in Seq (hk, q, apply hk p q (lift hk s) (lift hk t)) end
  fun impI p (Seq (h, q, th)) =
    let
      fun split (seen, []) = (List.rev seen, NONE)
        | split (seen, g :: r) = if same (g, p) then (List.rev seen, SOME r) else split (g :: seen, r)
    in
      case split ([], h) of
        (_, NONE) => Seq (h, imp (p, q), mp (maps_under h (weakening q p)) th)
      | (h1, SOME h2) =>
          let
            (* (p --> (g --> x)) --> (g --> (p --> x)) *)
            fun swap g x =
              let
                val px = imp (p, x)
                val pg = imp (p, g)
                val f = frege p g x                                   (* .. --> (pg --> px) *)
                val k = weakening (imp (pg, px)) g                    (* (pg-->px) --> (g --> (pg-->px)) *)
                val s = frege g pg px                                 (* (g-->(pg-->px)) --> ((g-->pg)-->(g-->px)) *)
                val to = compose (compose f k) s                      (* .. --> ((g-->pg) --> (g-->px)) *)
                val w = weakening g p
                val outer = imp (p, imp (g, x))
                val const = mp (weakening (concl w) outer) w          (* .. --> (g --> pg) *)
              in mp (mp (frege outer (concl w) (imp (g, px))) to) const end
            fun pull [] = identity (imp (p, q))
              | pull (g :: r) = compose (swap g (imps r q)) (under g (pull r))
          in
            if List.null h2 then Seq (h1, imp (p, q), th)
            else Seq (h1 @ h2, imp (p, q), mp (maps_under h1 (pull h2)) th)
          end
    end
  fun raa not_p p s =
    let val t = impI not_p s in impE (of_thm (double_negation p)) t end
  fun push [] x p = identity (all x p)
    | push [g] x p = quantified_implication x g p
    | push (g :: gs) x p = compose (quantified_implication x g (imps gs p)) (under g (push gs x p))
  fun allI x (Seq (h, p, th)) =
    if List.exists (occurs x) h then bad ("allI: " ^ x ^ " is free in a hypothesis")
    else Seq (h, all x p, mp (push h x p) (gen x th))
  fun allE t (Seq (h, p, th)) =
    let val ax = instantiation p t in Seq (h, at p t, if List.null h then mp ax th else mp (maps_under h ax) th) end
  (* a = b, p[a/x] |- p[b/x] *)
  fun rewrite x p a b s t = impE (impE (of_thm (leibniz x p a b)) s) t
  (* k |- q  and  h |- r   give  k, h \ q |- r *)
  fun cut s r = if member (goal s) (hyps r) then impE (impI (goal s) r) s else r
  fun theorem (Seq ([], _, th)) = th
    | theorem _ = bad "theorem: hypotheses are left"
end;

functor ClassProver (S : CLASS_SEQUENTS) =
struct
  structure H = S.H
  open H S
  fun bad s = raise HILBERT s

  open ClassSurface

  (* the state of a search *)
  exception Limit
  val stamp = ref 0
  val steps = ref 0
  val max_steps = ref 20000
  val trail : (unit -> unit) list ref = ref []
  fun tick () = (stamp := !stamp + 1; !stamp)
  fun unknown () = let val n = tick () in V (n, ref n, ref NONE) end
  fun undo n =
    let fun go l k = if k = 0 then trail := l else (case l of f :: r => (f (); go r (k - 1)) | [] => trail := [])
    in go (!trail) (List.length (!trail) - n) end

  fun deref (t as V (_, _, r)) = (case !r of SOME u => deref u | NONE => t)
    | deref t = t
  (* t may be the value of an unknown of this level: no bound variable without binder, no younger
     parameter, and its own unknowns become as old *)
  exception No
  fun admit (n, level) t =
    ignore (map_tm (fn d => fn u =>
      case u of
        B i => if i >= d then raise No else u
      | N (_, l) => if l > level then raise No else u
      | V (m, l, _) =>
          if m = n then raise No
          else (if !l > level then let val old = !l in trail := (fn () => l := old) :: !trail; l := level end else (); u)
      | _ => u) 0 t)
  fun unify_tm (s, t) =
    case (deref s, deref t) of
      (V (n, l, r), u) =>
        (case u of
           V (m, _, _) => if m = n then () else bind (n, l, r) u
         | _ => bind (n, l, r) u)
    | (u, V (n, l, r)) => bind (n, l, r) u
    | (B i, B j) => if i = j then () else raise No
    | (N (x, _), N (y, _)) => if x = y then () else raise No
    | (Def (f, ss), Def (g, ts)) => if f = g then ListPair.app unify_tm (ss, ts) else raise No
    | (Cls p, Cls q) => unify_fm (p, q)
    | _ => raise No
  and bind (n, l, r) u = (admit (n, !l) u; trail := (fn () => r := NONE) :: !trail; r := SOME u)
  and unify_fm (p, q) =
    case (p, q) of
      (Fals, Fals) => ()
    | (Mem (a, b), Mem (c, d)) => (unify_tm (a, c); unify_tm (b, d))
    | (Equ (a, b), Equ (c, d)) => (unify_tm (a, c); unify_tm (b, d))
    | (To (a, b), To (c, d)) => (unify_fm (a, c); unify_fm (b, d))
    | (Al a, Al b) => unify_fm (a, b)
    | (Pred (f, ss), Pred (g, ts)) => if f = g then ListPair.app unify_tm (ss, ts) else raise No
    | _ => raise No
  (* f () with its bindings kept if it succeeds *)
  fun attempt f = let val n = List.length (!trail) in (f (); true) handle No => (undo n; false) end
  fun unbound t = case deref t of V _ => true | _ => false

  (* replay: formulas and terms with the values found *)
  fun settle t = map_tm (fn _ => fn (V (_, _, r)) => (r := SOME H.default; H.default) | u => u) 0 t
  fun ker p = H.form_of (map_fm (fn _ => fn (V (_, _, r)) => (r := SOME H.default; H.default) | u => u) 0 p)
  fun kert t = H.term_of (settle t)
  fun hyp p = assume (ker p)

  (* propositional steps on conjunctions, not (p --> not q) *)
  fun conj1 p q s =                                     (* k |- p and q  gives  k |- p *)
    let val (p', q') = (ker p, ker q) val np = imp (p', bot) val nq = imp (q', bot)
        val inner = impI p' (raa (imp (nq, bot)) nq (impE (assume np) (assume p')))
    in raa np p' (impE s inner) end
  fun conj2 p q s =
    let val (p', q') = (ker p, ker q) val nq = imp (q', bot)
    in raa nq q' (impE s (impI p' (assume nq))) end
  fun conjI p q s t = let val h = ker (To (p, non q)) in impI h (impE (impE (assume h) s) t) end

  (* search options *)
  val unfolding : string list ref = ref []
  val opaque : string list ref = ref []
  fun is_in x l = List.exists (fn y => y = x orelse y = "*") l   (* "*": every name *)
  fun head p =
    case p of
      Pred (g, ts) =>
        if is_in g (!unfolding) then
          (case H.predicate g of SOME (ps, b) => head (put_names (ListPair.zip (ps, ts)) b) | NONE => p)
        else p
    | _ => p
  (* the condition on the members of t at s, if t has one *)
  fun members s t =
    case deref t of
      Cls p => SOME (opening s p)
    | Def (g, ts) =>
        if is_in g (!opaque) then NONE
        else (case H.class_body g of
                SOME (ps, p) => SOME (opening s (put_names (ListPair.zip (ps, ts)) p))
              | NONE => NONE)
    | _ => NONE
  fun extensional t =
    case deref t of
      Cls _ => true
    | Def ("pair", _) => false
    | Def (g, _) => not (is_in g (!opaque)) andalso Option.isSome (H.class_body g)
    | _ => false

  (* directed: a lemma instance must be connected to a literal that the last instance added *)
  val directed = ref true
  fun identical (p, q) =
    let
      fun tms (ss, ts) = ListPair.all tm (ss, ts)
      and tm (s, t) =
        case (deref s, deref t) of
          (V (m, _, _), V (n, _, _)) => m = n
        | (N (x, _), N (y, _)) => x = y
        | (B i, B j) => i = j
        | (Def (f, ss), Def (g, ts)) => f = g andalso tms (ss, ts)
        | (Cls a, Cls b) => identical (a, b)
        | _ => false
    in
      case (p, q) of
        (Fals, Fals) => true
      | (Mem (a, b), Mem (c, d)) => tm (a, c) andalso tm (b, d)
      | (Equ (a, b), Equ (c, d)) => tm (a, c) andalso tm (b, d)
      | (To (a, b), To (c, d)) => identical (a, c) andalso identical (b, d)
      | (Al a, Al b) => identical (a, b)
      | (Pred (f, ss), Pred (g, ts)) => f = g andalso tms (ss, ts)
      | _ => false
    end
  fun about_set (To (Pred ("isSet", _), Fals)) = true | about_set _ = false

  (* ways in which two literals contradict each other: an action and a replay *)
  fun clash l m =
    let
      fun opp (To (a, Fals)) b = SOME (a, b) | opp _ _ = NONE
      fun pair_of (neg_atom, atom) =
        let val neg = non neg_atom in
          case (neg_atom, atom) of
            (Pred ("isSet", [s]), Mem (s', t)) =>
              [(fn () => unify_tm (s, s'), fn () => impE (hyp neg) (set_of s' t))]
          | (Pred (f, ss), Pred (g, ts)) =>
              if f = g then [(fn () => ListPair.app unify_tm (ss, ts), fn () => impE (hyp neg) (hyp atom))] else []
          | (Mem (a, b), Mem (c, d)) =>
              [(fn () => (unify_tm (b, d); unify_tm (a, c)), fn () => impE (hyp neg) (hyp atom))]
          | (Equ (a, b), Equ (c, d)) =>
              [(fn () => (unify_tm (a, c); unify_tm (b, d)), fn () => impE (hyp neg) (hyp atom)),
               (fn () => (unify_tm (a, d); unify_tm (b, c)), fn () => impE (hyp neg) (symmetric c d))]
          | _ => []
        end
    in
      case (l, m) of
        (To (a, Fals), To (b, Fals)) => []
      | (To (a, Fals), b) => pair_of (a, b)
      | (a, To (b, Fals)) => pair_of (b, a)
      | _ => []
    end
  and set_of s t =                                       (* s in t |- isSet s *)
    let val none = ker (Al (non (Mem (shift 1 s, B 0))))
    in impI none (impE (allE (kert t) (assume none)) (hyp (Mem (s, t)))) end
  and symmetric c d =                                    (* c = d |- d = c *)
    let val (c', d') = (kert c, kert d) in
      rewrite "!e" (H.equation (H.term_of (N ("!e", 0))) c') c' d' (hyp (Equ (c, d))) (of_thm (refl c')) end
  fun self (To (Equ (a, b), Fals)) =
        [(fn () => unify_tm (a, b), fn () => impE (hyp (non (Equ (a, b)))) (of_thm (refl (kert a))))]
    | self _ = []

  fun literal p =
    case p of
      Mem (s, t) => not (Option.isSome (members s t)) | Equ _ => true | Pred _ => true | To (a, Fals) => atom a | _ => false
  and atom p =
    case head p of Mem (s, t) => not (Option.isSome (members s t)) | Equ _ => true | Pred _ => true | _ => false

  (* literals that become available without branching *)
  fun heads p =
    case head p of
      To (a, Fals) =>
        (case head a of
           To (c, d) => if d = Fals then heads c else heads c @ heads (non d)
         | Al _ => [] | Fals => []
         | Mem (s, t) => if Option.isSome (members s t) then [] else [non (Mem (s, t))]
         | q => [non q])
    | Mem (s, t) => (case members s t of SOME p => is_set s :: heads p | NONE => [Mem (s, t)])
    | q as Equ _ => [q]
    | q as Pred _ => [q]
    | _ => []

  (* the literals by which a formula can be connected to a branch, branching included *)
  fun links p =
    case head p of
      To (a, Fals) =>
        (case head a of
           To (c, d) => if d = Fals then links c else links c @ links (non d)
         | Al b => [] | Fals => []
         | Mem (s, t) => (case members s t of SOME c => non (is_set s) :: links (non c) | NONE => [non (Mem (s, t))])
         | q => [non q])
    | To (a, b) => links (non a) @ links b
    | Mem (s, t) => (case members s t of SOME c => is_set s :: links c | NONE => [Mem (s, t)])
    | Al _ => [] | Fals => []
    | q => [q]

  (* A path through an instance of a gamma formula: steps from the formula to a final formula, with
     the premises passed on the way *)
  datatype step = At of tm | Arrow of fm * fm | Left of fm * fm | Right of fm * fm | Twice of fm
  fun compound p =
    case head p of
      Al _ => true
    | To (a, Fals) =>
        (case head a of To (c, d) => if d = Fals then compound c else compound c orelse compound (non d) | _ => false)
    | To _ => true
    | _ => false
  fun paths p : (step list * fm) list =
    case head p of
      Al b => let val x = unknown () in List.map (fn (l, q) => (At x :: l, q)) (paths (opening x b)) end
    | q as To (a, Fals) =>
        (case head a of
           To (c, Fals) => List.map (fn (l, r) => (Twice c :: l, r)) (paths c)
         | To (c, d) =>
             (case head d of
                To (e, Fals) =>
                  if compound q then List.map (fn (l, r) => (Left (c, e) :: l, r)) (paths c) @
                                     List.map (fn (l, r) => (Right (c, e) :: l, r)) (paths e)
                  else [([], q)]
              | _ => [([], q)])
         | _ => [([], q)])
    | To (a, b) => List.map (fn (l, r) => (Arrow (a, b) :: l, r)) (paths b)
    | q => [([], q)]
  fun replay_path seq [] = seq
    | replay_path seq ((Twice p, _) :: r) = replay_path (impE (of_thm (double_negation (ker p))) seq) r
    | replay_path seq ((At t, _) :: r) = replay_path (allE (kert t) seq) r
    | replay_path seq ((Left (p, q), _) :: r) = replay_path (conj1 p q seq) r
    | replay_path seq ((Right (p, q), _) :: r) = replay_path (conj2 p q seq) r
    | replay_path seq ((Arrow (a, _), SOME s) :: r) = replay_path (impE seq s) r
    | replay_path _ _ = bad "replay_path"

  fun count () = (steps := !steps + 1; if !steps > !max_steps then raise Limit else ())

  (* go todo branch k: closes the branch with the formulas todo added; k receives the replay *)
  fun go budget [] (br as {lits, betas, gammas, used, old}) k =
        (case betas of
           [] => gamma budget br k
         | _ =>
           let
             (* a formula with a side that is closed at once, or that holds already, comes first *)
             fun closed_now p = List.exists (fn h => ground lits h) (heads p)
             fun pick seen [] = NONE
               | pick seen ((a, b) :: r) =
                   if closed_now (non a) orelse closed_now b then SOME ((a, b), List.revAppend (seen, r))
                   else pick ((a, b) :: seen) r
             val ((a, b), rest) = case pick [] betas of SOME x => x | NONE => (List.last betas, List.take (betas, List.length betas - 1))
             val br' = {lits = lits, betas = rest, gammas = gammas, used = used, old = old}
             val swapped = closed_now b
             val (first, second) = if swapped then (b, non a) else (non a, b)
           in
             go budget [first] br' (fn p1 => go budget [second] br' (fn p2 => k (fn () =>
               let val (ra, rb) = if swapped then (p2, p1) else (p1, p2)
               in split a b ra rb end)))
           end)
    | go budget (p :: todo) (br as {lits, betas, gammas, used, old}) k =
        (count ();
         case head p of
           Fals => k (fn () => hyp Fals)
         | Al b => go budget todo {lits = lits, betas = betas, gammas = gammas @ [Al b], used = used, old = old} k
         | q as To (a, Fals) =>
             (case head a of
                Fals => go budget todo br k
              | To (c, Fals) =>
                  go budget (c :: todo) br (fn r => k (fn () => cut (impE (of_thm (double_negation (ker c))) (hyp q)) (r ())))
              | To (c, d) =>
                  go budget (c :: non d :: todo) br (fn r => k (fn () =>
                    let val (c', d') = (ker c, ker d) val (nc, nd) = (imp (c', bot), imp (d', bot))
                        val left = raa nc c' (impE (hyp q) (impI c' (raa nd d' (impE (assume nc) (assume c')))))
                        val right = impI d' (impE (hyp q) (impI c' (assume d')))
                    in cut left (cut right (r ())) end))
              | Al b =>
                  let val n = tick () val x = N ("c" ^ Int.toString n, n) val b' = opening x b in
                    go budget (non b' :: todo) br (fn r => k (fn () =>
                      impE (hyp q) (allI ("c" ^ Int.toString n) (raa (ker (non b')) (ker b') (r ())))))
                  end
              | Mem (s, t) =>
                  (case members s t of
                     NONE => lit budget (non (Mem (s, t))) todo br k
                   | SOME c =>
                       (* s not in {x | c}:  isSet s --> not c *)
                       let val im = To (is_set s, non c) in
                         go budget (im :: todo) br (fn r => k (fn () =>
                           cut (impI (ker (is_set s)) (impI (ker c)
                                 (impE (hyp q) (impE (of_thm (member_intro (settle s, settle t, c)))
                                                     (conjI (is_set s) c (hyp (is_set s)) (hyp c))))))
                               (r ())))
                       end)
              | Equ (s, t) =>
                  if extensional s orelse extensional t then
                    let
                      val (s1, t1) = (shift 1 s, shift 1 t)
                      val iff = Al (equiv (Mem (B 0, s1)) (Mem (B 0, t1)))
                    in
                      lit budget (non (Equ (s, t))) (todo @ [non iff]) br (fn r => k (fn () =>
                        cut (impI (ker iff) (impE (hyp q)
                              (impE (allE (kert t) (allE (kert s) (of_thm extensionality))) (hyp iff)))) (r ())))
                    end
                  else lit budget (non (Equ (s, t))) todo br k
              | a' => lit budget (non a') todo br k)
         | To (a, b) => go budget todo {lits = lits, betas = (a, b) :: betas, gammas = gammas, used = used, old = old} k
         | q as Mem (s, t) =>
             (case members s t of
                NONE => lit budget q todo br k
              | SOME c =>
                  go budget (is_set s :: c :: todo) br (fn r => k (fn () =>
                    let val e = impE (of_thm (member_elim (settle s, settle t, c))) (hyp q)
                        val r' = r ()
                        val r1 = if member (ker (is_set s)) (hyps r') then cut (conj1 (is_set s) c e) r' else r'
                    in if member (ker c) (hyps r1) then cut (conj2 (is_set s) c e) r1 else r1 end)))
         | q as Equ (s, t) =>
             (case (deref s, deref t) of
                (N (x, _), t') => if plain x t' then eliminate budget x t true q todo br k else equation budget s t todo br k
              | _ => equation budget s t todo br k)
         | q => lit budget q todo br k)

  (* a --> b with refutations of not a and of b *)
  and split a b ra rb =
    let val r1 = ra () in
      if not (member (ker (non a)) (hyps r1)) then r1
      else
        let val r2 = rb () in
          if not (member (ker b) (hyps r2)) then r2
          else cut (impE (hyp (To (a, b))) (raa (ker (non a)) (ker a) r1)) r2
        end
    end

  (* x is not in t and t has no unknown *)
  and plain x t = (ignore (map_tm (fn _ => fn u => case u of N (y, _) => if x = y then raise No else u | V _ => raise No | _ => u) 0 t); true)
                  handle No => false

  and equation budget s t todo br k =
    (case deref t of
       N (x, _) => if plain x s then eliminate budget x s false (Equ (s, t)) todo br k else equation' budget s t todo br k
     | _ => equation' budget s t todo br k)
  and equation' budget s t todo br k =
    if extensional s orelse extensional t then
      let
        val (s1, t1) = (shift 1 s, shift 1 t)
        val one = Al (To (Mem (B 0, s1), Mem (B 0, t1)))
        val two = Al (To (Mem (B 0, t1), Mem (B 0, s1)))
        fun from a b e = let val m = fn z => H.form_of (Mem (N ("!x", 0), z)) in
            allI "!x" (impI (m (settle a))
              (rewrite "!e" (H.form_of (Mem (N ("!x", 0), N ("!e", 0)))) (kert a) (kert b) e (assume (m (settle a))))) end
      in
        lit budget (Equ (s, t)) (todo @ [one, two]) br (fn r => k (fn () =>
          let val r' = r ()
              val r1 = if member (ker one) (hyps r') then cut (from s t (hyp (Equ (s, t)))) r' else r'
          in if member (ker two) (hyps r1) then cut (from t s (symmetric s t)) r1 else r1 end))
      end
    else lit budget (Equ (s, t)) todo br k

  (* replace the name x by t in the whole branch; forward: the equation is x = t, else t = x *)
  and eliminate budget x t forward q todo {lits, betas, gammas, used, old} k =
    let
      val changed : (fm * fm) list ref = ref []          (* with "!e" for x, with t for x *)
      fun rep p =
        let
          val hit = ref false
          val marked = map_fm (fn _ => fn (u as N (y, _)) => if x = y then (hit := true; N ("!e", 0)) else u | u => u) 0 p
        in
          if !hit then let val p' = put_names [("!e", t)] marked in changed := (marked, p') :: !changed; (p', true) end
          else (p, false)
        end
      fun rep_list l = List.map rep l
      val lits' = rep_list lits
      val todo' = List.map (#1 o rep) todo
      fun rep_beta (a, b) = case rep (To (a, b)) of (To (a', b'), _) => (a', b') | _ => (a, b)
      val betas' = List.map rep_beta betas
      val gammas' = List.map (#1 o rep) gammas
      val keep = List.map #1 (List.filter (not o #2) lits')
      val again = List.map #1 (List.filter #2 lits')
    in
      go budget (again @ todo') {lits = keep, betas = betas', gammas = gammas', used = used, old = 0} (fn r => k (fn () =>
        let
          val tt = kert t
          val xx = H.term_of (N (x, 0))
          val eq = if forward then hyp q else symmetric t (N (x, 0))
          fun back ((m, p'), r) =
            if member (ker p') (hyps r) then
              let val km = ker m in cut (rewrite "!e" km xx tt eq (assume (H.put "!e" xx km))) r end
            else r
        in List.foldl back (r ()) (!changed) end))
    end

  and ground lits l =
    let
      val n = List.length (!trail)
      fun test (act, _) =
        let val ok = attempt act val same = List.length (!trail) = n in undo n; ok andalso same end
    in List.exists test (self l) orelse List.exists (fn m => List.exists test (clash l m)) lits end

  and lit budget l todo {lits, betas, gammas, used, old} k =
    let
      val options = self l @ List.concat (List.map (clash l) lits)
      val n = List.length (!trail)
      fun grounds [] = NONE
        | grounds ((act, rep) :: r) =
            let val ok = attempt act val same = List.length (!trail) = n
            in undo n; if ok andalso same then SOME rep else grounds r end
      fun try [] = false
        | try ((act, rep) :: r) = (attempt act andalso (k rep orelse (undo n; false))) orelse try r
    in
      case grounds options of
        SOME rep => k rep
      | NONE => try options orelse
                go budget todo {lits = l :: lits, betas = betas, gammas = gammas, used = used, old = old} k
    end

  and gamma budget (br as {lits, betas, gammas, used, old}) k =
    let
      val n = List.length (!trail)
      (* refute the disjuncts of a path, the one at position j first *)
      fun run g steps final j used' =
        let
          val premises = List.mapPartial (fn Arrow (a, _) => SOME (non a) | _ => NONE) steps
          val parts = premises @ [final]
          val m = List.length parts
          val others = List.filter (fn i => i <> j) (List.tabulate (m, fn i => i))
          (* [WHY] "isSet ?x" fits every set, so it is refuted last, when x is known *)
          val (late, soon) = List.partition (fn i => about_set (List.nth (parts, i))) others
          val order = j :: soon @ late
          val repeated = List.exists (fn p => List.exists (fn l => identical (p, l)) lits) parts
          val br' = {lits = lits, betas = [], gammas = gammas, used = used', old = List.length lits}
          fun each [] done = k (fn () =>
                let
                  fun get i = #2 (Option.valOf (List.find (fn (i', _) => i' = i) done)) ()
                  (* refutations that do not use their disjunct refute the branch *)
                  exception Short of seq
                  fun build _ [] = []
                    | build i (Arrow (a, b) :: r) =
                        let val s = get i in
                          if member (ker (non a)) (hyps s) then (Arrow (a, b), SOME (raa (ker (non a)) (ker a) s)) :: build (i + 1) r
                          else raise Short s
                        end
                    | build i (st :: r) = (st, NONE) :: build i r
                in
                  let
                    val last = get (m - 1)
                  in
                    if member (ker final) (hyps last) then cut (replay_path (hyp g) (build 0 steps)) last else last
                  end handle Short s => s
                end)
            | each (i :: r) done = go budget [List.nth (parts, i)] br' (fn p => each r ((i, p) :: done))
        in not repeated andalso each order [] end
      (* the literals to which an instance may be connected *)
      val fresh = let val m = List.length lits - old in if !directed andalso old > 0 andalso m > 0 then List.take (lits, m) else lits end
      fun use_gamma g =
        let
          fun path (steps, final) =
            let
              val premises = List.mapPartial (fn Arrow (a, _) => SOME (non a) | _ => NONE) steps
              val parts = premises @ [final]
              val unit = List.null premises andalso literal final
              val used' = if unit then used else used + 1
              val mark = List.length (!trail)
              fun connect _ [] = false
                | connect j (d :: r) =
                    let
                      fun with_head h =
                        let fun t [] = false
                              | t ((act, _) :: r) =
                                  (attempt act andalso (run g steps final j used' orelse (undo mark; false))) orelse t r
                        in t (self h @ List.concat (List.map (clash h) fresh)) end
                    in List.exists with_head (links d) orelse connect (j + 1) r end
            in
              if used' > budget then false
              else connect 0 parts orelse
                   (* nothing to connect: use the formula blindly, once on a branch *)
                   (List.all (fn d => List.null (links d)) parts andalso used + 1 <= budget
                    andalso run g steps final 0 (used + 1))
            end
        in List.exists path (paths g) end
    in List.exists use_gamma gammas end

  (* lemmas: (surface statement, theorem) list *)
  fun refute budget formulas = 
    let val result = ref NONE in
      trail := []; 
      if go budget formulas {lits = [], betas = [], gammas = [], used = 0, old = 0}
           (fn r => (result := SOME (r ()); true))
      then !result else NONE
    end

  (* only the search: for drafts that use an unproved lemma *)
  fun provable statement lemmas depth =
    let
      fun found d =
        d <= depth andalso
        (stamp := 0; steps := 0; trail := [];
         go d (non statement :: lemmas) {lits = [], betas = [], gammas = [], used = 0, old = 0} (fn _ => true) orelse found (d + 1))
    in found 0 end

  (* prove goal lemmas depth: iterative deepening up to depth *)
  fun prove statement (lemmas : (fm * thm) list) depth =
    let
      fun try d =
        if d > depth then NONE
        else (stamp := 0; steps := 0;
              case refute d (non statement :: List.map #1 lemmas) of
                SOME r => SOME r
              | NONE => try (d + 1))
    in
      case try 0 of
        NONE => NONE
      | SOME r =>
          let
            val r1 = List.foldl (fn ((p, th), r) => cut (of_thm th) r) r lemmas
            val g = ker statement
          in SOME (theorem (raa (imp (g, bot)) g r1)) end
    end
end;
