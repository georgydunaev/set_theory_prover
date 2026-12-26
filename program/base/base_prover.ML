(* program/base/base_prover.ML: proof search for BASE. Load after base_trees.ML.
   Untrusted: the search finds a closed tableau, then every step is replayed with BaseTrees, so
   the pedestal checks the result. A failed search raises BASE.

   by keep facts goal:  from the sequents facts, whose hypotheses stay, derive goal.
   The tableau is the usual one with free variables ("?n") and Skolem terms. In addition
   - t in {x | p} is replaced by isSet t and p[t], unless {x | p} is an instance of one of the term
     abbreviations in keep, which are then opaque;
   - isSet t is a literal, and t in s contradicts not isSet t;
   - an equation c = t with a name c rewrites the whole branch. *)
structure BaseTableau =
struct
  local
    open BaseLanguage
    structure D = BaseTrees
    structure K = BasePedestal
  in
    fun fact (name : string) list : D.sequent =
      case List.find (fn (n, _) => n = name) list of
        SOME (_, th) => D.of_thm th | NONE => raise BASE ("no theorem " ^ name)

    (* a list of pairs: variable, term *)
    type bindings = (string * term) list
    fun is_var x = String.isPrefix "?" x
    fun is_name (Free x) = not (is_var x)
      | is_name (App (f, _)) = String.isPrefix "sk" f
      | is_name _ = false
    fun lookup (s : bindings) x = Option.map #2 (List.find (fn (y, _) => y = x) s)
    fun walk s (t as Free x) =
          if is_var x then (case lookup s x of SOME u => walk s u | NONE => t) else t
      | walk _ t = t
    (* x occurs in t under the bindings *)
    fun inside s x t =
      not (all_term (fn _ => fn u => case u of
        Free y => y <> x andalso (case walk s u of Free _ => true | w => not (inside s x w))
                  andalso (case walk s u of Free z => z <> x | _ => true)
      | _ => true) 0 t)
    fun no_loose t = all_term (fn d => fn Bound i => i < d | _ => true) 0 t
    fun unify s (a, b) =
      case (walk s a, walk s b) of
        (Free x, Free y) => if x = y then SOME s else if is_var x then SOME ((x, Free y) :: s)
                            else if is_var y then SOME ((y, Free x) :: s) else NONE
      | (Free x, t) => bind s x t
      | (t, Free x) => bind s x t
      | (Bound i, Bound j) => if i = j then SOME s else NONE
      | (App (f, ts), App (g, us)) =>
          if f = g andalso List.length ts = List.length us
          then ListPair.foldl (fn (t, u, SOME s) => unify s (t, u) | (_, _, NONE) => NONE) (SOME s) (ts, us)
          else NONE
      | (Abs p, Abs q) => unify_form s (p, q)
      | _ => NONE
    and bind s x t =
      if is_var x andalso no_loose t andalso not (inside s x t) then SOME ((x, t) :: s) else NONE
    and unify_form s (p, q) =
      case (p, q) of
        (Bot, Bot) => SOME s
      | (In (a, b), In (c, d)) => unify2 s (a, c) (b, d)
      | (Eq (a, b), Eq (c, d)) => unify2 s (a, c) (b, d)
      | (Imp (a, b), Imp (c, d)) =>
          (case unify_form s (a, c) of SOME s' => unify_form s' (b, d) | NONE => NONE)
      | (All a, All b) => unify_form s (a, b)
      | (Meta (m, ts), Meta (n, us)) => unify s (App (m, ts), App (n, us))
      | _ => NONE
    and unify2 s x y = case unify s x of SOME s' => unify s' y | NONE => NONE

    datatype proof =
        Contradiction of form                    (* p and not p *)
      | Falsity
      | Not_refl of term                         (* not t = t *)
      | Not_sym of term * term                   (* s = t and not t = s *)
      | Not_set of term * term                   (* t in s and not isSet t *)
      | Alpha of form * form * proof             (* from not (a --> b): a, not b *)
      | Beta of form * form * proof * proof      (* from a --> b: not a | b *)
      | Gamma of form * term * proof
      | Delta of form * term * proof
      | Member of term * form * proof            (* t in {x | p}: isSet t, p[t] *)
      | Not_member of term * form * proof        (* not t in {x | p}: isSet t --> not p[t] *)
      | Rewrite of term * term * term * form list * proof

    fun set_of (Imp (All (Imp (In (t, Bound 0), Bot)), Bot)) =
          if all_term (fn d => fn Bound i => i <> d | _ => true) 0 t
          then SOME (map_term (fn d => fn Bound i => if i > d then Bound (i - 1) else Bound i | u => u) 0 t)
          else NONE
      | set_of _ = NONE

    val counter = ref 0
    fun next () = (counter := !counter + 1; Int.toString (!counter))
    val steps = ref 0
    val step_limit = ref 200000
    exception Out_of_steps

    fun replace_term c t p =
      let
        fun go_t u = if u = c then t
                     else case u of App (f, ts) => App (f, List.map go_t ts) | Abs q => Abs (go q) | _ => u
        and go q = case q of
            In (a, b) => In (go_t a, go_t b) | Eq (a, b) => Eq (go_t a, go_t b)
          | Imp (a, b) => Imp (go a, go b) | All a => All (go a)
          | Meta (m, ts) => Meta (m, List.map go_t ts) | Bot => Bot
      in go p end
    fun has_term c t = replace_term c (Free "hole!") (Eq (t, t)) <> Eq (t, t)
    fun resolve s t = map_term (fn _ => fn u => case walk s u of Free x => Free x | w => if w = u then u else resolve s w) 0 t

    (* refute: todo, betas and gammas are formulas not yet used, lits the literals of the branch *)
    fun refute keep (todo, betas, gammas, lits, vars, depth) (s : bindings) (k : bindings * proof -> 'a option) : 'a option =
      let
        val _ = steps := !steps + 1
        val _ = if !steps > !step_limit then raise Out_of_steps else ()
        fun opaque t = List.exists (fn {name, params, body} : term_abbreviation =>
          Option.isSome (unify [] (subst_term (List.map (fn x => (x, Free ("?" ^ x))) params) body,
                                   map_term (fn _ => fn Free x => if is_var x then Free ("!" ^ x) else Free x | u => u) 0 t))) keep
        fun go todo' = refute keep (todo', betas, gammas, lits, vars, depth) s
        fun literal p rest =
          let
            fun try [] = NONE
              | try ((s', pf) :: more) =
                  if List.length s' = List.length s then k (s', pf)     (* nothing bound: no other choice is better *)
                  else (case k (s', pf) of NONE => try more | found => found)
            fun closes q =
              case (p, q) of
                (Imp (a, Bot), b) =>
                  (case unify_form s (a, b) of
                     SOME s' => [(s', Contradiction a)]
                   | NONE =>
                  case (a, set_of a, b) of
                     (_, SOME t, In (u, w)) => (case unify s (t, u) of SOME s' => [(s', Not_set (t, w))] | NONE => [])
                   | (Eq (x, y), _, Eq (z, w)) => (case unify2 s (x, w) (y, z) of SOME s' => [(s', Not_sym (z, w))] | NONE => [])
                   | _ => [])
              | _ => []
            fun both q = (case p of Imp (_, Bot) => if Option.isSome (set_of p) then [] else closes q | _ => []) @
                         (case q of Imp (_, Bot) =>
                             (case (p, q) of (b, Imp (a, Bot)) =>
                                if Option.isSome (set_of q) then [] else
                                (case unify_form s (a, b) of
                                   SOME s' => [(s', Contradiction a)]
                                 | NONE =>
                                 case (set_of a, b, a) of
                                   (SOME t, In (u, w), _) => (case unify s (t, u) of SOME s' => [(s', Not_set (t, w))] | NONE => [])
                                 | (_, Eq (z, w), Eq (x, y)) => (case unify2 s (x, w) (y, z) of SOME s' => [(s', Not_sym (z, w))] | NONE => [])
                                 | _ => [])
                              | _ => [])
                           | _ => [])
            val own = case p of
                        Imp (Eq (a, b), Bot) => (case unify s (a, b) of SOME s' => [(s', Not_refl a)] | NONE => [])
                      | _ => []
            val options = own @ List.concat (List.map both lits)
            val exact = List.filter (fn (s', _) => List.length s' = List.length s) options
            val rewriting =
              case p of
                Eq (a, b) =>
                  let val (a, b) = (resolve s a, resolve s b) in
                    if is_name a andalso not (has_term a b) then SOME (a, b)
                    else if is_name b andalso not (has_term b a) then SOME (b, a) else NONE
                  end
              | _ => NONE
          in
            case exact of
              e :: _ => k e
            | [] =>
              (case try options of
                 NONE =>
                 (case rewriting of
                    SOME (c, t) =>
                      let
                        fun res q = map_terms (fn _ => fn u => resolve s u) 0 q
                        val (todo', betas', gammas', lits') = (List.map res rest, List.map res betas, List.map res gammas, List.map res lits)
                        val hole = replace_term c (Free "hole!")
                        val new = replace_term c t
                        val olds = List.filter (fn q => new q <> q) (todo' @ betas' @ gammas' @ lits')
                        (* rewritten literals are looked at again: they may close the branch now *)
                        val (changed, same) = List.partition (fn q => new q <> q) lits'
                        val Eq (a, b) = res p
                      in refute keep (List.map new (changed @ todo'), List.map new betas', List.map new gammas', same, vars, depth) s
                           (fn (s', pf) => k (s', Rewrite (c, t, if a = c then Bound 0 else Bound 1, List.map hole olds, pf)))
                      end
                  | NONE => refute keep (rest, betas, gammas, p :: lits, vars, depth) s k)
               | found => found)
          end
        fun member t = case walk s t of Abs q => if opaque (Abs q) then NONE else SOME q | _ => NONE
      in
        case todo of
          p :: rest =>
            if List.exists (fn q => q = p) lits then go rest k else
            (case (set_of p, p) of
              (SOME _, _) => literal p rest
            | (_, Imp (q, Bot)) =>
                (case (set_of q, q) of
                   (SOME _, _) => literal p rest
                 | (_, Imp (a, b)) => go (a :: (if b = Bot then rest else neg b :: rest)) (fn (s', pf) => k (s', Alpha (a, b, pf)))
                 | (_, Bot) => go rest k
                 | (_, All b) =>
                     let val c = App ("sk" ^ next (), List.map Free vars)
                     in go (neg (instantiate c b) :: rest) (fn (s', pf) => k (s', Delta (b, c, pf))) end
                 | (_, In (t, u)) =>
                     (case member u of
                        SOME b => go (Imp (set t, neg (instantiate t b)) :: rest) (fn (s', pf) => k (s', Not_member (t, b, pf)))
                      | NONE => literal p rest)
                 | _ => literal p rest)
            | (_, Bot) => k (s, Falsity)
            | (_, Imp _) => refute keep (rest, betas @ [p], gammas, lits, vars, depth) s k
            | (_, All b) => refute keep (rest, betas, gammas @ [p], lits, vars, depth) s k
            | (_, In (t, u)) =>
                (case member u of
                   SOME b => go (instantiate t b :: set t :: rest) (fn (s', pf) => k (s', Member (t, b, pf)))
                 | NONE => literal p rest)
            | _ => literal p rest)
        | [] =>
          case betas of
            _ :: _ =>
              let
                (* a premise that is a literal of the branch, or a conclusion refuted by one, first *)
                fun is_lit q = List.exists (fn r => r = q) lits
                fun atom (Imp _) = false
                  | atom (All _) = false
                  | atom (In (_, t)) = (case member t of SOME _ => false | NONE => true)
                  | atom _ = true
                fun rank (Imp (a, b)) = if is_lit a orelse (b <> Bot andalso is_lit (neg b)) orelse b = Bot then 0 else
                                        (case a of Imp _ => 2 | All _ => 2 | _ => 1)
                  | rank _ = 3
                val best = List.foldl Int.min 9 (List.map rank betas)
                fun take (q :: qs) = if rank q = best then (q, qs) else let val (r, rs) = take qs in (r, q :: rs) end
                  | take [] = raise Empty
                val (q, betas') = take betas
                val (a, b) = case q of Imp ab => ab | _ => raise Empty
                fun left s k = refute keep ([neg a], betas', gammas, lits, vars, depth) s k
                fun right s k = refute keep ([b], betas', gammas, lits, vars, depth) s k
              in
                (* first the side that can close at once: it binds the variables *)
                if is_lit a orelse (atom a andalso not (atom b))
                then left s (fn (s1, p1) => right s1 (fn (s2, p2) => k (s2, Beta (a, b, p1, p2))))
                else right s (fn (s1, p2) => left s1 (fn (s2, p1) => k (s2, Beta (a, b, p1, p2))))
              end
          | [] =>
          case gammas of
            [] => NONE
          | (g as All b) :: rest =>
              if depth = 0 then NONE
              else
                let val x = "?" ^ next ()
                in refute keep ([instantiate (Free x) b], [], rest @ [g], lits, x :: vars, depth - 1) s
                     (fn (s', pf) => k (s', Gamma (b, Free x, pf))) end
          | _ => NONE
      end

    (* replay with the bindings s *)
    fun replay (s : bindings) pf =
      let
        val names : (term * string) list ref = ref []
        fun ground t =
          case t of
            Free x => if is_var x then (case lookup s x of SOME u => ground u | NONE => empty) else t
          | App (f, ts) =>
              if String.isPrefix "sk" f then
                let val t' = App (f, List.map ground ts) in
                  case List.find (fn (u, _) => u = t') (!names) of
                    SOME (_, n) => Free n
                  | NONE => let val n = "e" ^ next () ^ "_" in (names := (t', n) :: !names; Free n) end
                end
              else App (f, List.map ground ts)
          | Abs p => Abs (gr p)
          | Bound _ => t
        and gr p = case p of
            In (a, b) => In (ground a, ground b) | Eq (a, b) => Eq (ground a, ground b)
          | Imp (a, b) => Imp (gr a, gr b) | All a => All (gr a)
          | Meta (m, ts) => Meta (m, List.map ground ts) | Bot => Bot
        fun uses p th = List.exists (fn q => q = p) (D.hyps th)
        (* from |- p and p, H |- Bot *)
        fun cut p th th_bot = if uses p th_bot then D.impE (D.impI p th_bot) (th ()) else th_bot
        fun members t b = D.allE t (D.of_thm (K.inst_meta "F" ["m!"] (instantiate (Free "m!") b) BaseTheorems.comprehension))
        fun go pf =
          case pf of
            Contradiction p => let val p = gr p in D.impE (D.assume (neg p)) (D.assume p) end
          | Falsity => D.assume Bot
          | Not_refl t => let val t = ground t in D.impE (D.assume (neg (eq t t))) (D.refl t) end
          | Not_sym (a, b) =>
              let val (a, b) = (ground a, ground b)
              in D.impE (D.assume (neg (eq b a))) (D.subst "m!" (eq (Free "m!") a) (D.assume (eq a b)) (D.refl a)) end
          | Not_set (t, w) =>
              let val (t, w) = (ground t, ground w)
              in D.impE (D.assume (neg (set t))) (D.exI "m!" (mem t (Free "m!")) w (D.assume (mem t w))) end
          | Alpha (a, b, p) =>
              let
                val (a, b) = (gr a, gr b)
                val h = D.assume (neg (Imp (a, b)))
                val th = go p
                fun pa () = D.raa a (D.impE h (D.impI a (D.raa b (D.impE (D.assume (neg a)) (D.assume a)))))
                fun nb () = D.impI b (D.impE h (D.impI a (D.assume b)))
              in cut a pa (if b = Bot then th else cut (neg b) nb th) end
          | Beta (a, b, p1, p2) =>
              let
                val (a, b) = (gr a, gr b)
                val th2 = go p2
              in
                if not (uses b th2) then th2 else
                let val th1 = go p1 in
                  if not (uses (neg a) th1) then th1
                  else cut b (fn () => D.impE (D.assume (Imp (a, b))) (D.raa a th1)) th2
                end
              end
          | Gamma (b, t, p) =>
              let val (b, t) = (body b, ground t)
              in cut (instantiate t b) (fn () => D.allE t (D.assume (All b))) (go p) end
          | Delta (b, c, p) =>
              let
                val (b, c) = (body b, ground c)
                val x = case c of Free x => x | _ => raise BASE "replay: not a name"
                val q = instantiate c b
                val th = go p
              in if uses (neg q) th then D.impE (D.assume (neg (All b))) (D.allI x (D.raa q th)) else th end
          | Member (t, b, p) =>
              let
                val (t, b) = (ground t, body b)
                fun both () = D.impE (D.conjE1 (members t b)) (D.assume (mem t (Abs b)))
                val q = instantiate t b
              in cut (set t) (fn () => D.conjE1 (both ())) (cut q (fn () => D.conjE2 (both ())) (go p)) end
          | Not_member (t, b, p) =>
              let
                val (t, b) = (ground t, body b)
                val q = instantiate t b
                fun dir () = D.impI (set t) (D.impI q (D.impE (D.assume (neg (mem t (Abs b))))
                               (D.impE (D.conjE2 (members t b)) (D.conjI (D.assume (set t)) (D.assume q)))))
              in cut (Imp (set t, neg q)) dir (go p) end
          | Rewrite (c, t, side, holes, p) =>
              let
                val (c, t) = (ground c, ground t)
                fun e () = if side = Bound 0 then D.assume (eq c t)
                           else D.subst "m!" (eq (Free "m!") t) (D.assume (eq t c)) (D.refl t)
                fun one (h, th) =
                  let val h = gr h
                      val (old, new) = (subst [("hole!", c)] h, subst [("hole!", t)] h)
                  in if old = new then th else cut new (fn () => D.subst "hole!" h (e ()) (D.assume old)) th end
              in List.foldl one (go p) holes end
        and body b = case gr (All b) of All b' => b' | _ => raise BASE "replay"
      in go pf end

    val max_depth = ref 12
    (* the bodies of the hypotheses of the facts are not searched: only their conclusions are used *)
    fun by keep facts goal =
      let
        val _ = steps := 0
        val start = (neg goal) :: List.map D.concl facts
        fun deepen d =
          if d > !max_depth then raise BASE "by: no proof found"
          else
            case refute keep (start, [], [], [], [], d) [] SOME of
              SOME found => found | NONE => deepen (d + 1)
        val (s, pf) = deepen 0 handle Out_of_steps => raise BASE "by: too many steps"
        val bot = replay s pf
        val th = D.raa goal bot
      in
        List.foldl (fn (f, th) => if List.exists (fn q => q = D.concl f) (D.hyps th)
                                  then D.impE (D.impI (D.concl f) th) f else th) th facts
      end
  end
end;
