(* program/mktds/mktds_reasons.ML: the reason "by" of .mktds files: a step that follows from the facts named. Untrusted: every result is a
   value of MKTDSPedestal.thm. What it can do and what not: docs/reference/syntaxes/mktds_file_syntax.tex; choices: mktds_reasons.ML.dev.md.

   The negation of the goal and the facts are taken apart until each case contains a contradiction (a tableau). A fact "for all x, p" is used for
   the terms x at which all parts of p but one are decided by what the case knows already. *)
use "mktds/mktds_prover.ML";
use "mktds/mktds_print.ML";
structure MKTDSReasons =
struct
  local open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver in
    (* what a case knows when nothing else can be done *)
    exception Open of expr list
    val (max_rounds, max_instances, max_work) = (6, 150, 3000000)

    fun negation p = case p of Node ("Not", _, [q]) => q | _ => neg p
    (* a new variable, named after x *)
    fun like x = case (x, fresh ()) of
        (V s, V n) => V (hd (String.fields (fn c => c = #"@") s) ^ n) | (_, w) => w
    fun context ths = List.concat (List.map (fn th => concl th :: hyps th) ths)
    (* the terms in e that are not below a binder, e itself too if it is one *)
    fun subterms e = case e of
        Node (_, [], es) => e :: List.concat (List.map subterms es) | Node _ => [e] | Var _ => [e] | _ => [e]
    fun arguments p = case p of Node ("Not", _, [q]) => arguments q | Node (_, [], es) => List.concat (List.map subterms es) | _ => []
    fun new_in xs ys = List.filter (fn y => not (member y xs)) ys

    fun name_of x = case x of V s => s | MV s => s
    (* the terms args for the first quantifiers of a universal fact; NONE leaves a quantifier. What it demands of a term, isSet(t) or t in a, becomes
       a premise. *)
    fun specialize given args th =
      let
        fun go [] th = th
          | go (arg :: args) th =
              case concl th of
                Node ("All", [x], _) =>
                  (case arg of SOME t => go args (allE t th)
                   | NONE => let val w = like x in allI w (go args (allE (Var w) th)) end)
              | Node ("Imp", _, [a, _]) => impI a (go (arg :: args) (impE th (given (assume a))))
              | Node (s, _, _) => if member s ["AllSet", "AllIn"] then go (arg :: args) (impE (#1 (reduction (concl th))) th) else raise MKTDS "more terms than quantifiers"
              | _ => raise MKTDS "more terms than quantifiers"
        (* [WHY] Two terms are put one after the other. With new names between, no quantifier that is left catches a variable of the first one. *)
        val separate = length args > 1 andalso List.all ground (concl th :: hyps th)
        val ws = List.map (fn SOME _ => SOME (Var (fresh ())) | NONE => NONE) args
      in
        if not separate then go args th
        else
          let
            fun put_all ((SOME (Var w), SOME t) :: more) th = allE t (allI w (put_all more th))
              | put_all (_ :: more) th = put_all more th
              | put_all [] th = th
          in put_all (ListPair.zip (ws, args)) (go ws th) end
      end
    (* the formula with the outermost of the symbols names replaced by their definitions, until none is left outside of binders *)
    fun opened_formula names p =
      case find names p of
        NONE => p
      | SOME (t as Node (s, _, es)) =>
          (case definition_of s of
             NONE => raise MKTDS (s ^ " has no definition to unfold")
           | SOME (d as {args, body, ...}) =>
               let
                 fun free_name y = if List.all (absent [] (V y)) es then V y else free_name (y ^ "'")
                 val body = assign {vars = List.map (fn y => (name_of y, free_name (name_of y))) (auxiliary d), exprs = ListPair.zip (args, es)} body
                 fun replace_ e = if e = t then body else case e of Node (f, [], us) => Node (f, [], List.map replace_ us) | _ => e
               in opened_formula names (replace_ p) end)
      | _ => p

    (* ---- matching: values for the variables vs, with which the pattern is the target ---- *)
    (* [WHY] In a scheme, P stands for a formula that may contain x. So for a variable x of vs, P is P[u/x] exactly if x is u. *)
    fun match known vs =
      let
        fun bind (x, t, s) = case lookup x s of SOME u => if u = t then SOME s else NONE | NONE => SOME ((x, t) :: s)
        fun in_scheme (p, x, u, s) =
          List.foldl (fn (_, NONE) => NONE
                       | (y, SOME s) => if y = x then bind (y, u, s) else if absent known y p then SOME s else bind (y, Var y, s)) (SOME s) vs
        fun go inside (p, t, s) =
          case p of
            Var x => if member x vs andalso not (member x inside) then
                       (case lookup x s of
                          SOME u => if u = t then SOME s else NONE
                        | NONE => if List.all (fn y => absent [] y t) inside then SOME ((x, t) :: s) else NONE)
                     else if p = t then SOME s else NONE
          | Node (f, xs, ps) => (case t of
              Node (g, ys, ts) => if f = g andalso xs = ys andalso length ps = length ts then all_of (xs @ inside) (ps, ts, s) else NONE
            | _ => NONE)
          | Sub (q, u, x) => (case t of
              Sub (r, v, y) => if q = r andalso x = y then go inside (u, v, s) else NONE
            | _ => if q = t then go inside (u, Var x, s) else NONE)
          | Meta _ => (case t of
              Sub (r, u, x) => if p = r then in_scheme (p, x, u, s) else NONE
            | _ => if p = t then in_scheme (p, MV "@", t, s) else NONE)
        and all_of inside (p :: ps, t :: ts, s) = (case go inside (p, t, s) of SOME s => all_of inside (ps, ts, s) | NONE => NONE)
          | all_of _ (_, _, s) = SOME s
      in go [] end
    (* the formula as a list of cases with "or" between their members; what is not taken apart is one member *)
    fun clauses p =
      case p of
        Node ("Imp", _, [a, b]) => List.map (fn c => denied a @ c) (clauses b)
      | Node ("And", _, ps) => List.concat (List.map clauses ps)
      | Node ("Iff", _, [a, b]) => clauses (imp a b) @ clauses (imp b a)
      | Node ("Or", _, ps) => [ps]
      | Node ("Not", _, [Node ("Imp", _, [a, b])]) => clauses a @ clauses (neg b)
      | Node ("Not", _, [Node ("Or", _, ps)]) => List.concat (List.map (clauses o neg) ps)
      | Node ("Not", _, [Node ("Not", _, [q])]) => clauses q
      | Node ("Not", _, [q]) => [denied q]
      | _ => [[p]]
    and denied a = case a of
        Node ("And", _, ps) => List.concat (List.map denied ps) | _ => [negation a]

    (* ---- equations: classes of equal terms ----
       Each term of the list with its representative r and |- term = r. *)
    fun congruent f (us, vs) eqs =     (* |- u = v for each argument; |- f us = f vs *)
      let
        fun go (_, [], _, th) = th
          | go (before_, u :: us, e :: eqs, th) =
              let val z = fresh () val v = definiens e
              in go (before_ @ [v], us, eqs, impE (replace z (eq (Node (f, [], vs_of ())) (Node (f, [], before_ @ Var z :: us))) e) th) end
          | go _ = raise MKTDS "congruent"
        and vs_of () = us
      in go ([], us, eqs, refl (Node (f, [], us))) end
    fun equal_terms equations terms =
      let
        val table = ref (List.map (fn t => (t, refl t)) terms)
        fun find t = case lookup t (!table) of SOME th => th | NONE => refl t
        fun rep t = definiens (find t)
        fun merge th =                            (* |- s = t *)
          case concl th of
            Node (_, _, [s, t]) =>
              let val (r, q) = (rep s, rep t) in
                if r = q then false
                else let val link = trans (sym (find s)) (trans th (find t))
                     in table := List.map (fn (u, e) => (u, if definiens e = r then trans e link else e)) (!table); true end
              end
          | _ => false
        fun pairs [] = [] | pairs (x :: xs) = List.map (fn y => (x, y)) xs @ pairs xs
        fun step (s as Node (f, [], us), t as Node (g, [], vs)) =
              f = g andalso not (null us) andalso length us = length vs andalso rep s <> rep t
              andalso ListPair.all (fn (u, v) => rep u = rep v) (us, vs)
              andalso merge (congruent f (us, vs) (ListPair.map (fn (u, v) => trans (find u) (sym (find v))) (us, vs)))
          | step _ = false
        val applied = pairs terms
        fun close () = if List.foldl (fn (p, b) => step p orelse b) false applied then close () else ()
      in List.app (ignore o merge) equations; close (); find end

    (* what a case knows, for a reader: the first formulas, with short names x', x'' for the variables made here *)
    fun shown_case ps =
      let
        val made = ref [] : (string * string) list ref
        fun name (V s) =
              (case String.fields (fn c => c = #"@") s of
                 [_] => V s
               | base :: _ => (case lookup s (!made) of
                     SOME n => V n
                   | NONE => let val base = if base = "" then "x" else base
                                 fun free_ n = if List.exists (fn (_, m) => m = n) (!made) then free_ (n ^ "'") else n
                                 val n = free_ (base ^ "'") in made := (s, n) :: !made; V n end)
               | [] => V s)
          | name x = x
        fun go e = case e of
            Var x => Var (name x) | Node (s, xs, es) => Node (s, List.map name xs, List.map go es) | Sub (e, t, x) => Sub (go e, go t, name x) | _ => e
        val some = if length ps > 12 then List.take (ps, 12) else ps
      in String.concatWith "; " (List.map (MKTDSPrint.scope o go) some) ^ (if length ps > 12 then "; ..." else "") end

    (* ---- the search ---- *)
    (* vars: the variables of a universal fact; body: what it says of them; fact: |- all vars. body *)
    type universal = {vars : var list, body : expr, fact : thm}
    type state = {literals : thm list, splits : thm list, universals : universal list, made : expr list, round : int}

    fun by {known, opening} facts goal =
      let
        val given = if null known then (fn th => th) else with_conditions known
        val suppose = given o assume
        (* A new variable for the bound variable x. [WHY] In a scheme it is x itself, if nothing else speaks of x: P may stand for a formula with any
           other variable. In a theorem it is x@7 or so, which nothing binds, so that it can be put everywhere. *)
        val is_scheme = List.exists (not o ground) (goal :: context facts)
        fun eigen x es = if is_scheme andalso List.all (absent known x) es then x else like x
        fun generalise x w th = if w = x then allI x th else allI x (allE (Var x) (allI w th))
        val classical = raa_not
        fun usual q = let val (_, f, b) = (fn (f, b) => (definiens f, f, b)) (reduction q) in (f, b) end

        fun unfolded s es =                (* the equation or equivalence that defines s(es), with the names of the definition where they are free *)
          let val d = valOf (definition_of s)
              val ys = List.map (fn y => let val y = V (name_of y) in if List.all (absent known y) es then y else like y end) (auxiliary d)
          in List.foldl (fn (t, th) => allE t th) (given (definition s (List.map (fn _ => fresh ()) es @ ys))) es end
        fun open_symbols q =               (* q with the symbols of opening replaced: |- q --> r, |- r --> q *)
          case find opening q of
            NONE => NONE
          | SOME (t as Node (s, _, es)) =>
              if not (isSome (definition_of s)) then raise MKTDS (s ^ " has no definition to open")
              else let val e = unfolded s es
                       val (f, b, r) = case concl e of
                           Node ("Iff", _, [_, r]) => (iffE1 e, iffE2 e, r)
                         | _ => let val z = fresh () val p = abstract t z q
                                in (replace z p e, replace z p (sym e), put known (definiens e) z p) end
                   in SOME (f, b) end
          | _ => NONE
        (* t in {x | p}:  |- t in {x | p} --> p[t/x],  |- isSet t --> p[t/x] --> t in {x | p} *)
        fun comprehension x p t =
          let fun at name = allE t (allI x (given (axiom name {vars = [("x", x)], exprs = [("P", p), ("T", Var x)]})))
          in (at "comprehension_elim", at "comprehension_intro") end

        (* [WHY] Counted and not timed, so that a file is accepted or refused in the same way on each machine. *)
        val done = ref 0
        fun work n =
          (done := !done + n;
           if !done > max_work then raise MKTDS "the search ends without an answer: name fewer facts, give them terms, or prove a step between with have" else ())
        fun refute (st as {literals, splits, universals, made, round} : state) todo =
         (work (10 + length literals);
          case todo of
            [] => stuck st
          | th :: rest =>
            let
              val p = concl th
              fun next ths = refute st (ths @ rest)
              fun turned (f, b) =           (* |- q --> r and |- r --> q, for p = q and for p = not q *)
                case p of
                  Node ("Not", _, [q]) =>
                    let val r = definiens f in next [notI r (notE th (impE b (assume r)))] end
                | _ => next [impE f th]
              fun opposite p = List.find (fn l => concl l = negation p) (rest @ literals @ splits)
              fun split () = if List.exists (fn s => concl s = p) splits then next []
                             else refute {literals = literals, splits = splits @ [th], universals = universals, made = made, round = round} rest
              fun literal q =
                case List.find (fn l => concl l = negation p) literals of
                  SOME l => (case p of Node ("Not", _, _) => notE th l | _ => notE l th)
                | NONE =>
                  if List.exists (fn l => concl l = p) literals then next []
                  else case open_symbols q of
                    SOME ways => turned ways
                  | NONE =>
                    let fun keep more = refute {literals = th :: literals, splits = splits, universals = universals, made = made, round = round} (more @ rest)
                    in case (p, q) of
                         (Node ("Not", _, _), Node ("Eq", _, [s, t])) => if s = t then notE th (refl s) else keep []
                       | (Node ("Not", _, _), Node ("In", _, [t, Node ("Class", [x], [a])])) =>
                           let val (_, into) = comprehension x a t
                               val a' = case concl into of Node (_, _, [_, Node (_, _, [a', _])]) => a' | _ => raise MKTDS "by"
                               val both = conj (set t) a'
                           in keep [notI both (notE th (impEs into [andE1 (assume both), andE2 (assume both)]))] end
                       | (_, Node ("In", _, [t, b])) =>
                           if p <> q then keep []
                           else keep (impE (at [t, b] member_is_set) th ::
                                      (case b of Node ("Class", [x], [a]) => [impE (#1 (comprehension x a t)) th] | _ => []))
                       | _ => keep [] end
            in
              case opposite p of
                SOME other => (case p of Node ("Not", _, _) => notE th other | _ => notE other th)
              | NONE => case p of
                Node ("Bot", _, _) => th
              | Node ("And", _, _) => next (andEs th)
              | Node ("Iff", _, _) => next [iffE1 th, iffE2 th]
              | Node ("Or", _, _) => split ()
              | Node ("Imp", _, _) => split ()
              | Node ("All", _, _) => universal st th rest
              | Node ("Ex", _, _) => if is_scheme then split () else some st th rest
              | Node (s, _, _) =>
                  if member s ["AllSet", "AllIn", "ExIn", "ExUnique"] then turned (usual p)
                  else (case p of
                    Node ("Not", _, [q]) =>
                      (case q of
                         Node ("Bot", _, _) => next []
                       | Node ("Not", _, [a]) => next [classical a (notE th (assume (neg a)))]
                       | Node ("Imp", _, [a, b]) =>
                           next [classical a (notE th (impI a (classical b (notE (assume (neg a)) (assume a))))), notI b (notE th (impI a (assume b)))]
                       | Node ("Or", _, ps) => next (List.map (fn (i, a) => notI a (notE th (into i ps (assume a)))) (numbered ps))
                       | Node ("And", _, _) => split ()
                       | Node ("Iff", _, _) => split ()
                       | Node ("All", _, _) => if is_scheme then split () else some st th rest
                       | Node ("Ex", [x], [a]) => next [allI x (notI a (notE th (exI x a (Var x) (assume a))))]
                       | Node (s, _, _) => if member s ["AllSet", "AllIn", "ExIn", "ExUnique"] then turned (usual q) else literal q
                       | _ => literal q)
                  | _ => literal p)
              | _ => literal p
            end)

        (* |- some x. q, or |- not (all x. a): x gets a new name.
           [WHY] In a scheme only x itself can be this name, and only once. So there it waits until nothing else is left to do, and goes if x is taken. *)
        and some (st as {literals, splits, universals, ...}) th rest =
          let
            val others = context (th :: rest @ literals @ splits @ List.map #fact universals)
            fun next (x, q) k =
              let val w = eigen x others val q' = put known (Var w) x q
              in if is_scheme andalso w <> x then refute st rest
                 else let val no = refute st (suppose q' :: rest) in if member q' (hyps no) then k (w, q', no) else no end end
          in
            case concl th of
              Node ("Ex", [x], [q]) =>
                next (x, q) (fn (w, q', no) => if w = x then exE th no else exE (exE th (exI w q' (Var x) (suppose q))) no)
            | Node (_, _, [Node (_, [x], [a])]) =>
                next (x, neg a) (fn (w, _, no) => notE th (generalise x w (classical (put known (Var w) x a) no)))
            | _ => raise MKTDS "by: some"
          end

        (* a universal fact with all its quantifiers in front *)
        and universal {literals, splits, universals, made, round} th rest =
          let
            fun strip vars hs th =
              case concl th of
                Node ("All", [x], _) =>
                  let val w = eigen x (context [th] @ List.map Var vars) in strip (vars @ [w]) hs (allE (Var w) th) end
              | Node ("Imp", _, [a, b]) => if quantified b then strip vars (hs @ [a]) (impE th (suppose a)) else (vars, impIs hs th)
              | Node (s, _, _) => if member s ["AllSet", "AllIn"] then strip vars hs (impE (#1 (usual (concl th))) th) else (vars, impIs hs th)
              | _ => (vars, impIs hs th)
            and quantified p = case p of
                Node ("Imp", _, [_, b]) => quantified b | Node (s, _, _) => member s ["All", "AllSet", "AllIn"] | _ => false
            val (vars, body) = strip [] [] th
            val fact = List.foldr (fn (x, th) => allI x th) body vars
            val new = if List.exists (fn u : universal => #body u = concl body) universals then []
                      else [{vars = vars, body = concl body, fact = fact}]
          in refute {literals = literals, splits = splits, universals = universals @ new, made = made, round = round} rest end

        (* the members of a split, each a list of formulas *)
        and branches p = case p of
            Node ("Or", _, ps) => List.map (fn q => [q]) ps
          | Node ("Imp", _, [a, b]) => [[neg a], [b]]
          | Node ("Not", _, [Node ("And", _, ps)]) => List.map (fn q => [neg q]) ps
          | Node ("Not", _, [Node ("Iff", _, [a, b])]) => [[a, neg b], [b, neg a]]
          | _ => raise MKTDS "by: no split"
        and stuck (st as {literals, splits, universals, made, round}) =
          let
            fun refuted p = case p of
                Node ("Not", _, [Node ("Not", _, [q])]) => refuted q
              | Node ("Not", _, [Node ("Eq", _, [s, t])]) => s = t orelse List.exists (fn l => concl l = eq s t) literals
              | Node ("Bot", _, _) => true
              | _ => List.exists (fn l => concl l = negation p) literals
            fun waits th = case concl th of Node ("Ex", _, _) => true | Node ("Not", _, [Node ("All", _, _)]) => true | _ => false
            fun open_cases th = if waits th then 100 else length (List.filter (not o List.exists refuted) (branches (concl th)))
            val counted = List.map (fn s => (open_cases s, s)) splits
            fun least [] best = best
              | least ((n, s) :: more) best = least more (case best of SOME (m, _) => if n < m then SOME (n, s) else best | NONE => SOME (n, s))
            fun use th =
              let val left = {literals = literals, splits = List.filter (fn s => concl s <> concl th) splits, universals = universals, made = made, round = round}
              in if waits th then some left th [] else cases left th end
          in
            case least counted NONE of
              SOME (n, th) => if n <= 1 then use th
                              else (case by_equations literals of SOME no => no | NONE => use th)
            | NONE => (case by_equations literals of SOME no => no | NONE => instances st)
          end
        and cases st th =
          let
            exception Done of thm
            (* a branch that does not need its formulas is a contradiction for the whole *)
            fun branch qs =
              let val no = refute st (List.map suppose qs)
              in if List.exists (fn q => member q (hyps no)) qs then no else raise Done no end
          in
            (case (concl th, List.map branch (branches (concl th))) of
               (Node ("Or", _, _), nos) => orE (bot ()) th nos
             | (Node ("Imp", _, [a, b]), [no, yes]) => impE (impI b yes) (impE th (classical a no))
             | (Node ("Not", _, [Node ("And", _, ps)]), nos) => notE th (andI (ListPair.map (fn (a, no) => classical a no) (ps, nos)))
             | (Node ("Not", _, [Node ("Iff", _, [a, b])]), [n1, n2]) => notE th (iffI (impI a (classical b n1)) (impI b (classical a n2)))
             | _ => raise MKTDS "by: cases")
            handle Done no => no
          end

        (* falsity from literals that are the same up to equations *)
        and by_equations literals =
          let val equations = List.filter (fn l => case concl l of Node ("Eq", _, _) => true | _ => false) literals in
            if null equations then NONE
            else
              let
                val terms = List.foldl (fn (t, ts) => if member t ts then ts else t :: ts) [] (List.concat (List.map (arguments o concl) literals))
                val _ = work (length terms * length terms)
                val find = equal_terms equations terms
                fun same (u, v) = definiens (find u) = definiens (find v)
                fun link (u, v) = trans (find u) (sym (find v))
                fun moved (l, us, vs, f) =            (* |- f us gives |- f vs *)
                  let fun go (_, [], [], th) = th
                        | go (before_, u :: us, v :: vs, th) =
                            let val z = fresh () in go (before_ @ [v], us, vs, if u = v then th else impE (replace z (Node (f, [], before_ @ Var z :: us)) (link (u, v))) th) end
                        | go _ = raise MKTDS "by_equations"
                  in go ([], us, vs, l) end
                fun first [] = NONE | first (x :: xs) = (case x () of NONE => first xs | r => r)
                val (nos, yeses) = List.partition (fn l => case concl l of Node ("Not", _, _) => true | _ => false) literals
              in
                first (List.map (fn no => fn () =>
                  case concl no of
                    Node ("Not", _, [Node ("Eq", _, [s, t])]) => if same (s, t) then SOME (notE no (link (s, t))) else NONE
                  | Node ("Not", _, [Node (f, [], vs)]) =>
                      first (List.map (fn yes => fn () =>
                        case concl yes of
                          Node (g, [], us) => if f = g andalso length us = length vs andalso ListPair.all same (us, vs) then SOME (notE no (moved (yes, us, vs, f))) else NONE
                        | _ => NONE) yeses)
                  | _ => NONE) nos)
              end
          end

        and instances (st as {literals, splits, universals, made, round}) =
          let
            fun give_up () = raise Open (List.rev (List.map concl literals))
            val _ = if round >= max_rounds orelse length made > max_instances then give_up () else ()
            val seen = List.concat (List.map (arguments o concl) literals)
            val solid = List.filter (fn Node _ => true | _ => false)
            (* the values of vars for which all members of the clause but some, at most n, are refuted; those members *)
            fun solutions n clause =
              let
                fun go vars ([], free, s) = [(s, free)]
                  | go vars (m :: ms, free, s) =
                      (work (length literals);
                      List.concat (List.mapPartial (fn l => Option.map (fn s => go vars (ms, free, s)) (match known vars (negation m, concl l, s))) literals)
                      @ (if length free < n then go vars (ms, m :: free, s) else []))
              in fn vars => go vars (clause, [], []) end
            fun value s x = valOf (lookup x s)
            fun instance ({vars, body, fact} : universal) s =
              let val ts = List.map (value s) vars
                  fun caught (x :: xs, t :: ts) = List.exists (fn y => not (absent known y t)) xs orelse caught (xs, ts) | caught _ = false
                  val fact = if caught (vars, ts) then renamed (length vars) fact else fact
              in List.foldl (fn (t, th) => allE t th) fact ts end
            fun say s e = List.foldl (fn ((x, t), e) => put known t x e) e (List.map (fn (x, t) => (x, t)) s)
            fun bound_to vars s = List.all (fn x => isSome (lookup x s)) vars
            fun all_from n = List.concat (List.map (fn u : universal => List.map (fn (s, free) => (u, s, free))
              (List.concat (List.map (fn c => solutions n c (#vars u)) (clauses (#body u))))) universals)
            fun made_of found =
              List.foldl (fn ((u, s), (ths, made)) =>
                if length ths > 40 then (ths, made)
                else let val th = instance u s in if member (concl th) made then (ths, made) else (th :: ths, concl th :: made) end
                     handle MKTDS _ => (ths, made)) ([], made) found                       (* a bound variable would catch a term *)
            (* [WHY] A fact such as "a pair of sets is a set" gives new terms without end. So an instance waits if a member that stays open has a
               term that the case does not know. *)
            fun ready n known_terms =
              List.mapPartial (fn (u : universal, s, free) =>
                if bound_to (#vars u) s andalso (not known_terms orelse List.all (fn m => null (new_in seen (solid (arguments (say s m))))) free)
                then SOME (u, s) else NONE) (all_from n)
            (* the last way: each variable without a value gets each term that the case knows *)
            fun filled () =
              let
                val terms = List.foldl (fn (t, ts) => if member t ts then ts else ts @ [t]) [] seen
                val terms = if null terms then [Var (fresh ())] else terms
                fun fill (x, ss) = List.concat (List.map (fn s => if isSome (lookup x s) then [s] else List.map (fn t => (x, t) :: s) terms) ss)
              in List.concat (List.map (fn (u, s, _) => List.map (fn s => (u, s)) (List.foldl fill [s] (#vars u))) (all_from 1)) end
            fun first_of [] = ([], made)
              | first_of (way :: ways) = (case made_of (way ()) of ([], _) => first_of ways | found => found)
            (* from t in s and s = {x | p}, or the other way round: t in {x | p} *)
            val in_classes = List.concat (List.map (fn e => case concl e of
                Node ("Eq", _, [s, t]) =>
                  let
                    fun moved (e, s, t as Node ("Class", _, _)) =
                          List.mapPartial (fn l =>
                            let val z = fresh () val u = abstract s z (concl l)
                                fun is_in p = (case p of Node ("Not", _, [q]) => is_in q | Node ("In", _, [_, c]) => c = s | _ => false)
                            in if is_in (concl l) then SOME (impE (replace z u e) l) else NONE end) literals
                      | moved _ = []
                  in moved (e, s, t) @ (case s of Node ("Class", _, _) => moved (sym e, t, s) | _ => []) end
              | _ => []) literals)
            val in_classes = List.filter (fn th => not (member (concl th) made)) in_classes
            val (ths, made') = if not (null in_classes) then (in_classes, List.map concl in_classes @ made) else first_of [fn () => ready 1 true, fn () => ready 2 true, fn () => ready 1 false, filled]
          in
            if null ths then give_up ()
            else refute {literals = literals, splits = splits, universals = universals, made = made', round = round + 1} (List.rev ths)
          end

        val start = {literals = [], splits = [], universals = [], made = [], round = 0}
        val th = case goal of
            Node ("Bot", _, _) => refute start facts
          | _ => classical goal (refute start (suppose (neg goal) :: facts))
      in given th end
      handle Open known => raise MKTDS (case known of
          [] => "it does not follow from the facts named"
        | _ => "it does not follow from the facts named; open case: " ^ shown_case known)
  end
end;
