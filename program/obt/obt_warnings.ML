(**
  set_theory_prover/program/obt/obt_warnings.ML
  Warnings about the rules of a theory file that the type checker accepts, after obt_type_checker.ML and
  obt_files.ML: a rule that no proof can use, a case that no rule of a constant fits, two rules that fit
  one term and may disagree, and a constant whose rules may prove anything.

  [WHY] A warning is no verdict: a missing case can be intended, and a theorem holds under the equations
  of the file. What is looked at, and what is not: obt_warnings.ML.dev.md.
**)

structure ObtWarnings =
struct
  open ObtTypeChecker

  type Warning = { block : string, problem : string }
  (* a computation rule: the block it stands in and its number there, as the type checker counts it *)
  type Numbered = { block : string, number : int, own : bool, rule : Rule }

  (* introductions: the introduction rules. elements: the rules that show that a type has an element.
     types: the abbreviations of types. *)
  type Declared = { introductions : Rule list, elements : Rule list, types : (string * (string list * Tm)) list,
                    computations : Numbered list }

  fun number own block rules =
    List.map (fn (i, r) => { block = block, number = i + 1, own = own, rule = r })
      (ListPair.zip (List.tabulate (length rules, fn i => i), rules))

  fun rulesOf own (TypeBlock (name, sections)) =
        List.concat (List.map (fn ("Computation", rs) => number own name rs | _ => []) sections)
    | rulesOf own (ConstBlock (typings, rs)) = number own (#1 (hd typings)) rs
    | rulesOf _ _ = []

  fun declared (used : Block list, own : Block list) : Declared =
    let
      val all = used @ own
      fun introduced (TypeBlock (_, sections)) =
            List.concat (List.map (fn ("Introduction", rs) => List.filter (fn { subject = Sym _, ... } : Rule => true | _ => false) rs
                                    | _ => []) sections)
        | introduced _ = []
      fun named (n, st) = { premises = [], subject = Sym (n, []), other = NONE, ty = st } : Rule
      fun single (ConstBlock (typings, _)) = List.filter (null o #premises) (List.map #2 typings)
        | single (AxiomBlock (n, [], st)) = [named (n, st)]
        | single (TheoremBlock (n, st, _)) = [named (n, st)]
        | single _ = []
      fun abbreviated (AbbrevBlock ("abbrevType", n, ps, _, body)) = SOME (n, (List.map #name ps, body))
        | abbreviated _ = NONE
      val introductions = List.concat (List.map introduced all)
    in { introductions = introductions, elements = introductions @ List.concat (List.map single all),
         types = List.mapPartial abbreviated all,
         computations = List.concat (List.map (rulesOf false) used) @ List.concat (List.map (rulesOf true) own) } end

  (* ---- terms ---- *)

  fun solved (sol : Solution) m = List.exists (fn (n, _) => n = m) sol

  (* t with what stands for its Metas, and again in what is put there; the other Metas stay.
     [WHY] What is put has no free variables but the names of its arguments, so it is not captured. *)
  fun resolve (sol : Solution) (t : Tm) : Tm =
    case t of
        Var _ => t
      | Sym (f, args) => Sym (f, List.map (fn (xs, u) => (xs, resolve sol u)) args)
      | Par (m, args) => Par (m, List.map (resolve sol) args)
      | Meta (m, args) =>
          (case List.find (fn (n, _) => n = m) sol of
               SOME (_, (xs, u)) => resolve sol (subst (ListPair.zip (xs, args)) u)
             | NONE => Meta (m, List.map (resolve sol) args))

  fun renamed (f : string -> string) (t : Tm) : Tm =
    case t of
        Var _ => t
      | Sym (s, args) => Sym (s, List.map (fn (xs, u) => (xs, renamed f u)) args)
      | Par (m, args) => Par (m, List.map (renamed f) args)
      | Meta (m, args) => Meta (f m, List.map (renamed f) args)

  (* The terms as a message shows them: different premises have different names, without %. *)
  fun shown (ts : Tm list) : string list =
    let
      fun new base used i =
        let val x = if i = 0 then base else base ^ Int.toString i
        in if List.exists (fn (_, y) => y = x) used then new base used (i + 1) else x end
      fun name (m, used) =
        if List.exists (fn (n, _) => n = m) used then used
        else (m, new (hd (String.fields (fn c => c = #"%") m)) used 0) :: used
      val names = List.foldl name [] (List.concat (List.map metas ts))
      fun find m = #2 (valOf (List.find (fn (n, _) => n = m) names))
    in List.map (show o renamed find) ts end

  (* ---- a case that no rule fits ---- *)

  val nothing : Context = { vars = [], pars = [] }

  (* a type without the abbreviations at its root *)
  fun plain (d : Declared) (ty : Tm) : Tm =
    case ty of
        Sym (n, args) =>
          (case List.find (fn (m, _) => m = n) (#types d) of
               SOME (_, (ps, body)) => plain d (instantiate (ListPair.zip (ps, args)) body)
             | NONE => ty)
      | _ => ty

  (* What stands for the premises of a rule, when its type is ty; NONE if that is not certain. *)
  fun fitting (d : Declared) (r : Rule) (ty : Tm) : Solution option =
    case (plain d (#ty r), ty) of
        (p as Sym _, Sym _) => (case matchForm empty nothing (p, ty) ([], ([], [])) of SOME (sol, []) => SOME sol | _ => NONE)
      | _ => NONE

  (* The premises that sol does not determine get new names. *)
  fun open' (premises : Premise list) (sol : Solution) : Solution =
    sol @ List.mapPartial (fn { name, params, ... } : Premise =>
      if solved sol name then NONE
      else SOME (name, (List.map #1 params, Meta (fresh name, List.map (Var o #1) params)))) premises

  (* Is it certain that the type has an element, for some choice of its premise variables? *)
  fun inhabited (d : Declared) (above : Tm list) (ty : Tm) : bool =
    case plain d ty of
        t as Sym _ =>
          same t isType orelse
          (length above < 10 andalso not (List.exists (same t) above) andalso
           List.exists (fn r =>
             case fitting d r t of
                 NONE => false
               | SOME sol =>
                   let val all = open' (#premises r) sol
                   in List.all (fn p : Premise => solved sol (#name p) orelse inhabited d (t :: above) (instantiate all (#ty p)))
                        (#premises r) end) (#elements d))
      | _ => true

  (* the arguments are different premises: (c a (x. (b x))) *)
  fun free (args : (string list * Tm) list) : bool =
    let
      fun name (arg as (_, Meta (m, us))) = if direct arg andalso length us = length (#1 arg) then SOME m else NONE
        | name _ = NONE
      val names = List.mapPartial name args
      fun distinct [] = true
        | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
    in length names = length args andalso distinct names end

  fun computed (d : Declared) f = List.exists (fn { rule, ... } : Numbered => about rule = f) (#computations d)

  (* The introduction rules of a type, if each element of it that is made by one of them is made in one way:
     (T A B) with parameters only, and forms that do not compute. Otherwise []: the type is not analysed. *)
  fun forms (d : Declared) (ty : Tm) : Rule list =
    case ty of
        Sym (t, _) =>
          let
            fun gives r = (case plain d (#ty r) of Sym (s, _) => s = t | _ => false)
            fun simple (r : Rule) =
              case (#subject r, plain d (#ty r)) of
                  (Sym (c, args), Sym (_, parameters)) => free args andalso free parameters andalso not (computed d c)
                | _ => false
            val rs = List.filter gives (#introductions d)
          in if not (computed d t) andalso List.all simple rs then rs else [] end
      | _ => []

  type Column = { name : string, params : string list, ty : Tm }
  val anything = ([] : string list, Meta ("_", []))

  (* Arguments of the types of the columns that no row fits; every row has a pattern for each column.
     [WHY] What is not analysed, a function or a binder in a pattern, a premise that occurs twice, counts as a
     pattern that fits everything: then a case can be missing without a warning, and no warning is false. *)
  fun missing (d : Declared) (columns : Column list) (rows : (string list * Tm) list list) : (string list * Tm) list option =
    case columns of
        [] => if null rows then SOME [] else NONE
      | { name, params, ty } :: others =>
          let
            val ty' = plain d ty
            val rules = if null params then forms d ty' else []
            fun form ([], Sym (s, args)) =
                  if List.exists (fn r => about r = s) rules then SOME (s, args) else NONE
              | form _ = NONE
            fun try [] = NONE
              | try (r :: rest) =
                  (case fitting d r ty' of
                       NONE => try rest
                     | SOME sol =>
                         let
                           val all = open' (#premises r) sol
                           val args = case #subject r of Sym (_, args) => args | _ => []
                           (* [WHY] (cons Nat h t) : (List Nat): the type determines the first argument, so it is no case *)
                           fun given (_, Meta (m, _)) = solved sol m
                             | given _ = false
                           fun column (_, Meta (m, _)) =
                                 let val { params, ty, ... } = valOf (List.find (fn p : Premise => #name p = m) (#premises r))
                                 in case List.find (fn (n, _) => n = m) all of
                                        SOME (_, (_, Meta (new, _))) =>
                                          { name = new, params = List.map #1 params, ty = instantiate all ty }
                                      | _ => { name = m, params = [], ty = ty } end
                             | column _ = raise ObtError "an introduction form with a pattern"
                           val open'' = List.filter (not o given) args
                           fun row (p :: ps) =
                                 (case form p of
                                      SOME (s, us) =>
                                        if s <> about r then NONE
                                        else SOME (List.mapPartial (fn (a, u) => if given a then NONE else SOME u) (ListPair.zip (args, us)) @ ps)
                                    | NONE => SOME (List.map (fn _ => anything) open'' @ ps))
                             | row [] = NONE
                           val term = instantiate all (#subject r)
                           fun later { name = n, params, ty } : Column = { name = n, params = params, ty = resolve [(name, ([], term))] ty }
                         in
                           case missing d (List.map column open'' @ List.map later others) (List.mapPartial row rows) of
                               NONE => try rest
                             | SOME found =>
                                 let
                                   fun fill (a :: rest, us) =
                                         if given a then (#1 a, instantiate all (#2 a)) :: fill (rest, us) else hd us :: fill (rest, tl us)
                                     | fill ([], _) = []
                                   val n = length open''
                                 in SOME (([], Sym (about r, fill (args, List.take (found, n)))) :: List.drop (found, n)) end
                         end)
          in
            if List.exists (fn p :: _ => isSome (form p) | [] => false) rows then try rules
            else if inhabited d [] ty then
              Option.map (fn found => (params, Meta (name, List.map Var params)) :: found) (missing d others (List.map tl rows))
            else NONE
          end

  (* The constant (f a ...) with at least one computation rule about it. *)
  fun missingCase (d : Declared) (f : string, typing : Rule) : Warning option =
    let
      val rows = List.mapPartial (fn { rule = { subject = Sym (g, args), ... }, ... } : Numbered => if f = g then SOME args else NONE
                                   | _ => NONE) (#computations d)
      fun column (_, Meta (m, _)) =
            Option.map (fn { name, params, ty } : Premise => { name = name, params = List.map #1 params, ty = ty })
              (List.find (fn p => #name p = m) (#premises typing))
        | column _ = NONE
    in
      case #subject typing of
          Sym (_, args) =>
            if null rows orelse not (free args) orelse List.exists (fn row => length row <> length args) rows then NONE
            else Option.map (fn found => { block = f, problem = "no computation rule fits " ^ hd (shown [Sym (f, found)]) })
                   (missing d (List.mapPartial column args) rows)
        | _ => NONE
    end

  (* ---- two rules that fit one term ---- *)

  (* What makes t and u the same term. NONE: nothing, or it was not found: a premise with parameters is
     solved only where its arguments are different bound names. *)
  fun unify (bound : string list) (t : Tm, u : Tm) (sol : Solution) : Solution option =
    let
      fun solve' (m, args) v other =
        let
          val names = List.mapPartial (fn Var x => if List.exists (fn y => y = x) bound then SOME x else NONE | _ => NONE) args
          fun distinct [] = true
            | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
        in
          if length names = length args andalso distinct names
             andalso not (List.exists (fn n => n = m) (metas v))
             andalso List.all (fn x => not (occurs x v) orelse List.exists (fn y => y = x) names) bound
          then SOME ((m, (names, v)) :: sol)
          else other ()
        end
      fun none () = NONE
      val t = resolve sol t
      val u = resolve sol u
    in
      if same t u then SOME sol
      else
        case (t, u) of
            (Meta p, Meta q) => solve' p u (fn () => solve' q t none)
          | (Meta p, _) => solve' p u none
          | (_, Meta q) => solve' q t none
          | (Sym (f, xs), Sym (g, ys)) =>
              if f <> g orelse length xs <> length ys then NONE
              else
                List.foldl (fn (((x, v), (y, w)), SOME st) =>
                                 if length x <> length y then NONE
                                 else let val zs = List.map fresh x
                                          val vs = List.map Var zs
                                      in unify (zs @ bound) (subst (ListPair.zip (x, vs)) v, subst (ListPair.zip (y, vs)) w) st end
                             | (_, NONE) => NONE) (SOME sol) (ListPair.zip (xs, ys))
          | _ => NONE
    end

  (* Two premises that are one have one type; if that is not found, the type checker decides. *)
  fun sameTypes (premises : Premise list) (sol : Solution) : Solution =
    let
      fun one ({ name, params = [], ty } : Premise, sol) =
            (case resolve sol (Meta (name, [])) of
                 Meta (m, []) =>
                   (case List.find (fn p => #name p = m) premises of
                        SOME p => getOpt (unify [] (ty, #ty p) sol, sol)
                      | NONE => sol)
               | _ => sol)
        | one (_, sol) = sol
    in List.foldl one sol premises end

  (* the rule with new names for its premises *)
  fun apart ({ premises, subject, other, ty } : Rule) : Rule =
    let
      val names = List.map (fn p : Premise => (#name p, fresh (#name p))) premises
      fun new m = case List.find (fn (n, _) => n = m) names of SOME (_, k) => k | NONE => m
    in { premises = List.map (fn { name, params, ty } : Premise =>
                      { name = new name, params = List.map (fn (x, a) => (x, renamed new a)) params, ty = renamed new ty }) premises,
         subject = renamed new subject, other = Option.map (renamed new) other, ty = renamed new ty } end

  (* t computed at its root and then in its arguments, as long as something computes.
     [WHY] The type checker compares terms lazily and never needs this form. Here it finds that two results are equal when a
     name for a function, (fn (x : A) => (f x)), appears only after computing inside. If it does not end, the limit of
     the type checker stops it. *)
  fun computedForm (th : Theory) (ctx : Context) (t : Tm) : Tm =
    case (step (); reduce th ctx t) of
        SOME u => computedForm th ctx u
      | NONE =>
          (case t of
               Sym (f, args) =>
                 let
                   fun one (under, (xs, u)) =
                     let val zs = List.map fresh xs
                     in (zs, computedForm th (under zs) (subst (ListPair.zip (xs, List.map Var zs)) u)) end
                   val u = Sym (f, ListPair.map one (binders th ctx t, args))
                 in case reduce th ctx u of SOME v => computedForm th ctx v | NONE => u end
             | _ => t)

  (* A term that both rules fit, and what they make of it, unless that is equal.
     [WHY] The type checker itself says whether a rule applies, premises included, and whether the results are
     equal by computation; its theory is asked for only when the forms do not settle it. *)
  fun disagreement (theory : unit -> Theory) (r : Rule, r' : Rule) : (Tm * Tm * Tm) option =
    let
      val s = apart r'
      val premises = #premises r @ #premises s
    in
      case (#other r, #other s, unify [] (#subject r, #subject s) []) of
          (SOME u, SOME v, SOME found) =>
            let
              val sol = sameTypes premises found
              val put = resolve sol
              val (t, a, b) = (put (#subject r), put u, put v)
              val ctx = { vars = [],
                          pars = List.mapPartial (fn { name, params, ty } : Premise =>
                                   if solved sol name then NONE
                                   else SOME { name = name, params = List.map (fn (x, c) => (x, rigid (put c))) params, ty = rigid (put ty) })
                                   premises }
              fun start () = (steps := 0; memory := [])
              fun attempt f = (start (); f ()) handle ObtError _ => false
              fun fits th q = attempt (fn () => (ignore (solve th ctx q (rigid t) NONE); true))
              fun differ' th =
                not (attempt (fn () => equal th ctx (rigid a) (rigid b))
                     orelse attempt (fn () => same (computedForm th ctx (rigid a)) (computedForm th ctx (rigid b))))
            in
              if same a b then NONE
              else let val th = theory () in if fits th r andalso fits th s andalso differ' th then SOME (t, a, b) else NONE end
            end
        | _ => NONE
    end

  fun overlaps theory (d : Declared) : Warning list =
    let
      fun name (x : Numbered, y : Numbered) =
        if #block x = #block y then "Computation " ^ Int.toString (#number x) ^ " and " ^ Int.toString (#number y)
        else "Computation " ^ Int.toString (#number x) ^ " of " ^ #block x ^ " and " ^ Int.toString (#number y) ^ " of " ^ #block y
      fun pair x y =
        if not (#own x orelse #own y) orelse about (#rule x) <> about (#rule y) then NONE
        else
          Option.map (fn (t, a, b) =>
            case shown [t, a, b] of
                [t, a, b] => { block = about (#rule x),
                               problem = name (x, y) ^ " both fit " ^ t ^ " and may disagree: " ^ a ^ " and " ^ b ^ "; the first is used" }
              | _ => raise ObtError "three terms") (disagreement theory (#rule x, #rule y))
      fun go [] = []
        | go (x :: rest) = List.mapPartial (pair x) rest @ go rest
    in go (#computations d) end

  (* ---- a rule that cannot be used ---- *)

  (* The premises that nothing determines when the rule is used: neither its term nor, for a typing, its type
     mentions them, and no type of a premise that is found does. The type checker then says "cannot find". *)
  fun undetermined ({ premises, subject, other, ty } : Rule) : string list =
    let
      fun mentioned ({ params, ty, ... } : Premise) = List.concat (List.map (metas o #2) params) @ metas ty
      fun isIn names n = List.exists (fn m => m = n) names
      fun close names =
        let val new = List.filter (not o isIn names)
                        (List.concat (List.map mentioned (List.filter (isIn names o #name) premises)))
        in if null new then names else close (new @ names) end
      val found = close (metas subject @ (if Option.isSome other then [] else metas ty))
    in List.filter (not o isIn found) (List.map #name premises) end

  fun useless (ConstBlock (typings, rules)) : Warning list = useless (TypeBlock (#1 (hd typings), [("Computation", rules)]))
    | useless (TypeBlock (name, sections)) =
        List.concat (List.map (fn (section, rules) =>
          List.mapPartial (fn (i, r) =>
            case undetermined r of
                [] => NONE
              | names => SOME { block = name,
                                problem = section ^ " " ^ Int.toString (i + 1) ^ " can never be used: nothing determines "
                                          ^ String.concatWith ", " names ^ " in " ^ hd (shown [#subject r]) })
            (ListPair.zip (List.tabulate (length rules, fn i => i), rules))) sections)
    | useless _ = []

  (* ---- a constant whose rules may prove anything ---- *)

  (* the first with this property *)
  fun first f xs = case List.mapPartial f xs of x :: _ => SOME x | [] => NONE

  (* What the left side of the typing rule of a constant leaves open: (k) with (A : prop) |- k : A has every type A,
     and an equation about k is compared with one of them only. *)
  fun leftOpen (name, typing : Rule) : Warning option =
    case undetermined { premises = #premises typing, subject = #subject typing, other = SOME (#ty typing), ty = #ty typing } of
        [] => NONE
      | names => SOME { block = name, problem = "nothing in " ^ hd (shown [#subject typing]) ^ " determines " ^ String.concatWith ", " names
                                                ^ ", so it has more than one type, and its computation rules are checked at one" }

  (* What a term is about: the symbol it begins with, in (f a b) the constant f. *)
  fun head (Sym ("app", (_, f) :: _)) = head f
    | head (Sym (f, _)) = SOME f
    | head _ = NONE

  (* A computation rule of a constant that rewrites a type with rules of its own, or an element that these rules make.
     [WHY] The rules of the type are then no longer all that holds of it: (And c c) =COMP= False. A symbol without such rules,
     such as the membership of a class theory, gets its meaning from the constants, (In x c) =COMP= ..., and no warning. *)
  fun foreignHead (all : Block list) (names : string list) ({ number, rule, ... } : Numbered) : string option =
    let
      fun ruled (TypeBlock (_, sections)) =
            let
              fun rules s = List.concat (List.map (fn (t, rs) => if t = s then rs else []) sections)
              fun subjects rs = List.mapPartial (fn { subject = Sym (f, _), ... } : Rule => SOME f | _ => NONE) rs
              val made = rules "Introduction"
              fun some rs = not (null (subjects rs))
            in (if some made orelse some (rules "Elimination") then subjects (rules "Formation") else []) @ subjects made end
        | ruled _ = []
    in
      case head (#subject rule) of
          SOME f => if List.exists (fn n => n = f) names orelse not (List.exists (List.exists (fn g => g = f) o ruled) all) then NONE
                    else SOME ("Computation " ^ Int.toString number ^ " rewrites " ^ hd (shown [#subject rule]) ^ ", and " ^ f ^ " has rules of its own")
        | NONE => NONE
    end

  (* The universes into which the Elimination rules of a block take an element apart: the S of each premise (C : S) or
     (C(x : A) : S) whose elements are types. [] if one of them is open, such as (Sort v): then nothing is excluded. *)
  fun limits (th : Theory) (sections : (string * Rule list) list) : Tm list =
    let
      fun universe s = not (same s isType) andalso
                       List.exists (fn { subject, ... } : Rule => isSome (matchForm empty nothing (subject, s) ([], ([], [])))) (#sorts th)
                       handle ObtError _ => false
      fun rules s = List.concat (List.map (fn (t, rs) => if t = s then rs else []) sections)
      (* the parameters of the block, such as (A : (Sort u)), are premises of each of its rules *)
      val parameters = List.concat (List.map (List.map #name o #premises) (rules "Formation"))
      fun results ({ premises, ... } : Rule) =
        List.mapPartial (fn { name, ty, ... } : Premise =>
          if List.exists (fn n => n = name) parameters orelse not (universe ty) then NONE else SOME ty) premises
      val into = List.concat (List.map results (rules "Elimination"))
    in if List.exists (not o null o metas) into then [] else into end

  (* A rule that takes an element apart, which the Elimination rules of its type do only for results in some universe, or about
     which an axiom speaks. [WHY] In a theory where the proofs of a proposition are equal, a function that takes the witness out
     of (Nonempty_intro a) gives 0 = 1; and Quot_sound makes elements equal that a rule on (Quot_mk r a) can tell apart. *)
  fun takesApart (theory : unit -> Theory) (all : Block list) ({ number, rule, ... } : Numbered) : string option =
    let
      fun forms t = case t of
                        Sym (_, args) => List.concat (List.map (fn (_, u) => (case u of Sym (c, _) => [(c, u)] | _ => []) @ forms u) args)
                      | _ => []
      fun made c (TypeBlock (name, sections)) =
            if List.exists (fn ("Introduction", rs) => List.exists (fn { subject = Sym (f, _), ... } : Rule => f = c | _ => false) rs | _ => false) sections
            then SOME (name, sections) else NONE
        | made _ _ = NONE
      fun axiom c (AxiomBlock (n, _, st)) = if mentions [c] st then SOME n else NONE
        | axiom _ _ = NONE
      fun one (c, t) =
        case first (made c) all of
            NONE => NONE
          | SOME (name, sections) =>
              let
                val say = "Computation " ^ Int.toString number ^ " takes " ^ hd (shown [t]) ^ " apart, "
                val th = theory ()
                fun inside s =
                  (steps := 0; memory := [];
                   check th (declarePremises th (#premises rule)) (rigid (#ty rule)) (rigid s); true) handle ObtError _ => false
              in
                case limits th sections of
                    s :: rest =>
                      if List.exists inside (s :: rest) then NONE
                      else SOME (say ^ "which the Elimination rules of " ^ name ^ " do only for a result in " ^ hd (shown [s]))
                  | [] => Option.map (fn n => say ^ "about which the axiom " ^ n ^ " speaks") (first (axiom c) all)
              end
    in first one (forms (#subject rule)) end

  fun risky theory (all : Block list) (ConstBlock (typings, rules)) : Warning list =
        let
          val names = List.map #1 typings
          fun about' f r = Option.map (fn m => { block = hd names, problem = m }) (f r)
          val numbered = number true (hd names) rules
        in List.mapPartial leftOpen typings @ List.mapPartial (about' (foreignHead all names)) numbered
           @ List.mapPartial (about' (takesApart theory all)) numbered end
    | risky _ _ _ = []

  (* ---- a file ---- *)

  (* The warnings on the file `text`, which uses the files that `used` stands for; the type checker accepts them all. *)
  fun warnings (used : ObtFiles.Kept, text : string) : Warning list =
    let
      val { cited, theory = usedTheory, ... } = ObtFiles.lastOf used
      val before' = List.concat (List.map (#blocks o #2) used)
      val own = readAfter cited text
      val d = declared (before', own)
      val made = ref (NONE : Theory option)
      fun theory () =
        case !made of
            SOME th => th
          | NONE => let val th = #1 (checkFrom usedTheory (List.map ObtFiles.withoutProof own)) in made := SOME th; th end
      fun constants (ConstBlock (typings, _)) = typings
        | constants _ = []
    in List.concat (List.map useless own) @ List.concat (List.map (risky theory (before' @ own)) own) @ List.mapPartial (missingCase d) (List.concat (List.map constants own)) @ overlaps theory d end
end;
