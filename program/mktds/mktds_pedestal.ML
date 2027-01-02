(* program/mktds/mktds_pedestal.ML: the pedestal of MKTDS, the schematic system: Morse-Kelley class theory with
   global choice and Tarski's axiom, with schemes of axioms and theorems, and without quotation and antiquotation. Design and choices: mktds_pedestal.ML.dev.md. Trusted: this whole file. It loads nothing. *)

structure MKTDSLanguage =
struct
  exception MKTDS of string

  (* A variable is a name, or in a scheme a metavariable that stands for a variable. *)
  datatype var = V of string | MV of string
  datatype sort = Term | Form
  (* Node (s, xs, es): the symbol s applied to es; it binds each of xs in all of es. Meta: a metavariable for a
     class term or a formula. Sub (e, t, x) is e with t put for x, literally, where e is not yet known. *)
  datatype expr =
      Var of var | Node of string * var list * expr list | Meta of string * sort | Sub of expr * expr * var
  (* the side conditions: x and y are different variables; x is not free in e; t is free for x in e *)
  datatype cond = Distinct of var * var | NotFree of var * expr | FreeFor of expr * var * expr

  fun bot () = Node ("Bot", [], [])
  fun imp p q = Node ("Imp", [], [p, q])
  fun mem s t = Node ("In", [], [s, t])
  fun eq s t = Node ("Eq", [], [s, t])
  fun all x p = Node ("All", [x], [p])
  fun class x p = Node ("Class", [x], [p])                       (* {x | p} *)
  fun choice t = Node ("choice", [], [t])

  (* the arguments of a symbol: a fixed list of sorts, or any finite number of arguments of one sort *)
  datatype arity = Fixed of sort list | Any of sort
  type symbol = {name : string, vars : int, args : arity, result : sort}
  local
    fun symbol name vars args result : symbol = {name = name, vars = vars, args = Fixed args, result = result}
    fun of_list name : symbol = {name = name, vars = 0, args = Any Form, result = Form}
  in
    val primitives =
      [symbol "Class" 1 [Form] Term, symbol "choice" 0 [Term] Term,
       symbol "In" 0 [Term, Term] Form, symbol "Eq" 0 [Term, Term] Form,
       symbol "Bot" 0 [] Form, symbol "Not" 0 [Form] Form, of_list "And", of_list "Or",
       symbol "Imp" 0 [Form, Form] Form, symbol "Iff" 0 [Form, Form] Form,
       symbol "All" 1 [Form] Form, symbol "Ex" 1 [Form] Form, symbol "ExUnique" 1 [Form] Form,
       (* for all sets x; for all x in a; for some x in a. x is not free in a *)
       symbol "AllSet" 1 [Form] Form, symbol "AllIn" 1 [Term, Form] Form, symbol "ExIn" 1 [Term, Form] Form]
  end

  (* The language is the primitives and the defined symbols: constants, function symbols and predicate symbols. A
     definition: name(args) stands for body, where Meta stands for an argument. The variables that body binds are
     auxiliary: any that are different may be taken. *)
  type definition = {name : string, args : string list, body : expr, result : sort}

  fun distinct [] = true
    | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
  fun member x xs = List.exists (fn y => y = x) xs

  (* the variables that the body of a definition binds, in the order of the body *)
  fun bound e =
    case e of Node (_, xs, es) => xs @ List.concat (List.map bound es) | _ => []
  fun auxiliary ({body, ...} : definition) =
    List.rev (List.foldl (fn (x, xs) => if member x xs then xs else x :: xs) [] (bound body))

  (* no metavariable *)
  fun ground e =
    case e of
      Var (V _) => true
    | Node (_, xs, es) => List.all (fn V _ => true | _ => false) xs andalso List.all ground es
    | _ => false
  fun ground_cond c =
    case c of
      Distinct (x, y) => ground (Var x) andalso ground (Var y)
    | NotFree (x, e) => ground (Var x) andalso ground e
    | FreeFor (t, x, e) => ground t andalso ground (Var x) andalso ground e

  (* Two variables: SOME true if they are the same, SOME false if they differ in every instance that satisfies the
     conditions known, NONE if that is open. *)
  fun same known (x, y) =
    if x = y then SOME true
    else case (x, y) of
      (V _, V _) => SOME false
    | _ => if member (Distinct (x, y)) known orelse member (Distinct (y, x)) known then SOME false else NONE
  fun differ known x y = same known (x, y) = SOME false

  (* The conditions that are left of a condition; together they imply it: [] if it holds in every instance that satisfies
     known. A condition without metavariables is decided: it holds, or MKTDS is raised.
     [HOW I KNOW] docs/reference/models/mktds_model.tex, "lem:rest", on paper. *)
  fun refuse c = raise MKTDS ("side condition: " ^ (case c of
      Distinct (V x, _) => x ^ " twice"
    | NotFree (V x, _) => x ^ " is free"
    | FreeFor (_, V x, _) => "the term is not free for " ^ x
    | _ => "false"))
  fun keep c = if ground_cond c then refuse c else [c]
  fun rest known c =
    if member c known then []
    else case c of
      Distinct (x, y) => (case same known (x, y) of SOME false => [] | SOME true => refuse c | NONE => [c])
    | NotFree (x, Var y) => rest known (Distinct (x, y))
    | NotFree (x, Node (_, ys, es)) =>
        if member x ys then []
        else if List.all (differ known x) ys then List.concat (List.map (fn e => rest known (NotFree (x, e))) es)
        else keep c
    | FreeFor (_, _, Var _) => []
    | FreeFor (t, x, Node (_, ys, es)) =>
        if t = Var x orelse member x ys orelse holds known (NotFree (x, Node ("Eq", ys, es))) then []
        else if List.all (fn y => holds known (NotFree (y, t))) ys
        then List.concat (List.map (fn e => rest known (FreeFor (t, x, e))) es)
        else keep c
    | FreeFor (t, x, e) => if t = Var x orelse holds known (NotFree (x, e)) then [] else [c]
    | _ => [c]
  and holds known c =
    case c of NotFree (x, e) => absent known x e | _ => null (rest known c) handle MKTDS _ => false
  (* rest known (NotFree (x, e)) = []. [WHY] This question is asked most, and the answer no needs neither a list nor an exception. *)
  and absent known x e =
    (not (null known) andalso member (NotFree (x, e)) known) orelse
    (case e of
       Var y => differ known x y
     | Node (_, ys, es) => member x ys orelse (List.all (differ known x) ys andalso List.all (absent known x) es)
     | _ => false)

  (* t for x in e, literally: a bound variable may catch a variable of t. That it does not is the condition FreeFor.
     Where it is open whether two variables are the same, Sub stays. *)
  fun put known t x e =
    if t = Var x then e
    else case e of
      Var y => (case same known (x, y) of SOME true => t | SOME false => e | NONE => Sub (e, t, x))
    | Node (s, ys, es) =>
        if member x ys then e
        else if List.all (differ known x) ys then Node (s, ys, List.map (put known t x) es)
        else Sub (e, t, x)
    | _ => if holds known (NotFree (x, e)) then e else Sub (e, t, x)
  fun has_sub e = case e of Node (_, _, es) => List.exists has_sub es | Sub _ => true | _ => false
  (* [WHY] Without Sub nothing changes, and the same value in the memory is compared at once. *)
  fun evaluate known e =
    if not (has_sub e) then e
    else case e of
      Node (s, xs, es) => Node (s, xs, List.map (evaluate known) es)
    | Sub (e, t, x) => put known (evaluate known t) x (evaluate known e)
    | _ => e

  (* the metavariables of the kinds "variable" and "class term or formula", with what is put for them, all at once *)
  type assignment = {vars : (string * var) list, exprs : (string * expr) list}
  fun lookup x pairs = Option.map #2 (List.find (fn (y, _) => y = x) pairs)
  fun assign_var ({vars, ...} : assignment) x =
    case x of MV m => (case lookup m vars of SOME y => y | NONE => x) | V _ => x
  fun assign (a as {exprs, ...} : assignment) e =
    case e of
      Var x => Var (assign_var a x)
    | Node (s, xs, es) => Node (s, List.map (assign_var a) xs, List.map (assign a) es)
    | Meta (m, _) => (case lookup m exprs of SOME t => t | NONE => e)
    | Sub (e, t, x) => Sub (assign a e, assign a t, assign_var a x)
  fun assign_cond a c =
    case c of
      Distinct (x, y) => Distinct (assign_var a x, assign_var a y)
    | NotFree (x, e) => NotFree (assign_var a x, evaluate [] (assign a e))
    | FreeFor (t, x, e) => FreeFor (evaluate [] (assign a t), assign_var a x, evaluate [] (assign a e))
  fun metas e =
    let
      fun before_ (e, ms) = case e of                                  (* the metavariables of e, then ms *)
          Var _ => ms
        | Node (_, _, es) => all_before (es, ms)
        | Meta m => m :: ms
        | Sub (e, t, _) => before_ (e, before_ (t, ms))
      and all_before ([], ms) = ms | all_before (e :: es, ms) = before_ (e, all_before (es, ms))
    in before_ (e, []) end
  fun metas_cond c = case c of Distinct _ => [] | NotFree (_, e) => metas e | FreeFor (t, _, e) => metas t @ metas e
end;

(* [HOW I KNOW] Every instance of a scheme that satisfies its conditions has a proof without schemes, on paper:
   docs/reference/models/mktds_model.tex, "thm:schemes". Of a checker written as a theory file, not of this file,
   it is machine-checked that it reports only what the rules prove:
   program/obt/checkers/mktds_checker_correct.obt, "checker_correct". *)
signature MKTDS_PEDESTAL =
sig
  type thm
  (* conditions, hypotheses, conclusion. Without conditions and metavariables a theorem, else a theorem scheme: each
     instance that satisfies the conditions is a theorem. *)
  val conds : thm -> MKTDSLanguage.cond list
  val hyps : thm -> MKTDSLanguage.expr list
  val concl : thm -> MKTDSLanguage.expr
  val is_theorem : thm -> bool                        (* no metavariable, no condition left *)
  val definitions : unit -> MKTDSLanguage.definition list                          (* in order of definition *)
  val definition_of : string -> MKTDSLanguage.definition option                    (* the one with this name *)
  val axioms : (string * MKTDSLanguage.cond list * MKTDSLanguage.expr) list
  val sort_of : MKTDSLanguage.expr -> MKTDSLanguage.sort            (* refuses what is not well-formed *)
  (* an instance of an axiom; its conditions are decided, or stay if metavariables are left *)
  val axiom : string -> MKTDSLanguage.assignment -> thm
  val define : MKTDSLanguage.definition -> unit
  (* The sentence that defines a function or predicate symbol: all a b. s(a, b) = body, or all a b. s(a, b) <-> body.
     The list names its bound variables: the arguments, then the auxiliary variables. They are different. *)
  val definition : string -> MKTDSLanguage.var list -> thm
  (* natural deduction *)
  val assume : MKTDSLanguage.expr -> thm                                     (* p |- p *)
  val impI : MKTDSLanguage.expr -> thm -> thm                                (* H, p |- q   gives   H |- p --> q *)
  val impE : thm -> thm -> thm                                (* H |- p --> q  and  K |- p   give   H, K |- q *)
  val allI : MKTDSLanguage.var -> thm -> thm               (* H |- p   gives   H |- all x. p,   x not free in H *)
  val allE : MKTDSLanguage.expr -> thm -> thm              (* H |- all x. p  gives  H |- p[t/x], t free for x in p *)
  val notI : MKTDSLanguage.expr -> thm -> thm                                (* H, p |- Bot   gives   H |- not p *)
  val notE : thm -> thm -> thm                                (* H |- not p  and  K |- p   give   H, K |- Bot *)
  (* And and Or take a finite list of formulas, also an empty one. The members are counted from 1. *)
  val andI : thm list -> thm                   (* H1 |- p1, ..., Hn |- pn   give   H1, ..., Hn |- And [p1, ..., pn] *)
  val andE : int -> thm -> thm                                (* i:  H |- And [p1, ..., pn]   gives   H |- pi *)
  (* i, the other members in their order:  H |- pi   gives   H |- Or [p1, ..., pn] *)
  val orI : int -> MKTDSLanguage.expr list -> thm -> thm
  (* r:  H |- Or [p1, ..., pn]  and  K1, p1 |- r, ..., Kn, pn |- r   give   H, K1, ..., Kn |- r *)
  val orE : MKTDSLanguage.expr -> thm -> thm list -> thm
  val iffI : thm -> thm -> thm            (* H |- p --> q  and  K |- q --> p   give   H, K |- p <-> q *)
  val iffE1 : thm -> thm                  (* H |- p <-> q   gives   H |- p --> q;  iffE2: H |- q --> p *)
  val iffE2 : thm -> thm
  (* x, p, t:  H |- p[t/x]  gives  H |- ex x. p,  t free for x in p *)
  val exI : MKTDSLanguage.var -> MKTDSLanguage.expr -> MKTDSLanguage.expr -> thm -> thm
  (* H |- ex x. p  and  K, p |- q   give   H, K |- q,   x not free in q and K *)
  val exE : thm -> thm -> thm
  (* x, p, t:  H |- p[t/x]  and  K, p |- x = t   give   H, K |- ex! x. p,   t free for x in p, x not free in t and K *)
  val exUniqueI : MKTDSLanguage.var -> MKTDSLanguage.expr -> MKTDSLanguage.expr -> thm -> thm -> thm
  val exUniqueE1 : thm -> thm                                 (* H |- ex! x. p   gives   H |- ex x. p *)
  (* s, t:  H |- ex! x. p  and  K |- p[s/x]  and  L |- p[t/x]   give   H, K, L |- s = t,   s and t free for x in p *)
  val exUniqueE2 : MKTDSLanguage.expr -> MKTDSLanguage.expr -> thm -> thm -> thm -> thm
  (* In the rules of AllIn and ExIn x is not free in a. *)
  val allSetI : MKTDSLanguage.var -> thm -> thm      (* H, isSet x |- p   gives   H |- all x set. p,   x not free in H *)
  val allSetE : thm -> thm -> thm      (* H |- all x set. p  and  K |- isSet t   give   H, K |- p[t/x],   t free for x in p *)
  (* x, a:  H, x in a |- p   gives   H |- all x in a. p,   x not free in H *)
  val allInI : MKTDSLanguage.var -> MKTDSLanguage.expr -> thm -> thm
  val allInE : thm -> thm -> thm       (* H |- all x in a. p  and  K |- t in a   give   H, K |- p[t/x],   t free for x in p *)
  (* x, p:  H |- t in a  and  K |- p[t/x]   give   H, K |- ex x in a. p,   t free for x in p *)
  val exInI : MKTDSLanguage.var -> MKTDSLanguage.expr -> thm -> thm -> thm
  (* H |- ex x in a. p  and  K, x in a, p |- q   give   H, K |- q,   x not free in q and K *)
  val exInE : thm -> thm -> thm
  (* schemes *)
  val with_conditions : MKTDSLanguage.cond list -> thm -> thm       (* adds conditions and evaluates under them *)
  val instantiate : MKTDSLanguage.assignment -> thm -> thm          (* its conditions stay, also those that hold *)
  val statement : MKTDSLanguage.cond -> MKTDSLanguage.expr          (* a condition about codes, as a formula *)
  val discharge : thm -> thm -> thm               (* a theorem |- statement c removes the condition c *)
end;

structure MKTDSPedestal :> MKTDS_PEDESTAL =
struct
  open MKTDSLanguage
  datatype thm = Thm of cond list * expr list * expr
  fun conds (Thm (c, _, _)) = c
  fun hyps (Thm (_, h, _)) = h
  fun concl (Thm (_, _, p)) = p
  fun is_theorem (Thm (c, h, p)) = null c andalso List.all ground (p :: h)
  fun join xs ys = xs @ List.filter (fn y => not (member y xs)) ys
  fun need known cs = List.foldl (fn (c, ds) => join ds (rest known c)) [] cs

  (* ---- symbols and definitions ---- *)
  val defined : definition list ref = ref []                       (* the last one first *)
  fun definitions () = List.rev (!defined)
  (* [WHY] The same definitions, in 1024 lists by a number computed from the name: sort_of looks up the symbol of each node,
     and a search through the one list of 500 definitions took 97% of the time of a proof. A bad number only costs time. *)
  val by_name : definition list Array.array = Array.array (1024, [])
  fun place name = CharVector.foldl (fn (c, n) => (31 * n + Char.ord c) mod 1024) 0 name
  fun definition_of name = List.find (fn d : definition => #name d = name) (Array.sub (by_name, place name))
  (* the symbols in the same way: the primitive ones, and one for each definition *)
  val symbols : symbol list Array.array = Array.array (1024, [])
  fun enter_symbol (s : symbol) = Array.update (symbols, place (#name s), s :: Array.sub (symbols, place (#name s)))
  val () = List.app enter_symbol primitives
  fun symbol_of name = List.find (fn s : symbol => #name s = name) (Array.sub (symbols, place name))
  fun sort_of e =
    case e of
      Var _ => Term
    | Meta (_, s) => s
    | Sub (e, t, _) => if sort_of t = Term then sort_of e else raise MKTDS "a formula is put for a variable"
    | Node (s, xs, es) =>
        (case symbol_of s of
           SOME {vars, args, result, ...} =>
             if vars = length xs andalso distinct xs andalso takes args es then result
             else raise MKTDS ("the arguments of " ^ s)
         | NONE => raise MKTDS ("no symbol " ^ s))
  and takes (Any sort) es = List.all (fn e => sort_of e = sort) es
    | takes (Fixed sorts) es = ListPair.allEq (fn (s, e) => sort_of e = s) (sorts, es)
  fun checked s e = if sort_of e = s then e else raise MKTDS "a formula and a term confused"
  (* one sort for each metavariable *)
  fun one_sort ms = List.all (fn (m, s) => List.all (fn (n, r) => n <> m orelse r = s) ms) ms
  fun make (c, h, p) =
    if one_sort (List.concat (List.map metas (p :: h) @ List.map metas_cond c)) then Thm (c, h, p)
    else raise MKTDS "a metavariable with two sorts"

  fun pairwise_distinct [] = []
    | pairwise_distinct (x :: rest) = List.map (fn y => Distinct (x, y)) rest @ pairwise_distinct rest
  (* The only function that writes a definition: the name is new, and is entered, in one step.
     [WHY] GitHub #317: when define tested the name and entered it later, two threads could both pass the test, one name had two
     definitions, and falsity followed. The symbol comes first: after an interruption in between, the name is used up and
     has no definition. Threads are an addition of Poly/ML; Standard ML without them needs no lock. *)
  local val lock = Thread.Mutex.mutex () in
    fun enter (d as {name, args, result, ...} : definition) : unit =
      ThreadLib.protect lock (fn () =>
        if symbol_of name <> NONE then raise MKTDS ("defined before: " ^ name)
        else
          (enter_symbol {name = name, vars = 0, args = Fixed (List.map (fn _ => Term) args), result = result};
           defined := d :: !defined; Array.update (by_name, place name, d :: Array.sub (by_name, place name)))) ()
  end
  (* [WHY] What is free in the body is an argument, so the new symbol can be eliminated. *)
  fun define (d as {name, args, body, result}) =
    let
      fun ok scope e =
        case e of
          Var (V x) => raise MKTDS ("definition of " ^ name ^ ": the name " ^ x ^ " instead of a metavariable")
        | Var x => member x scope
        | Meta (a, s) => s = Term andalso member a args
        | Node (_, xs, es) => List.all (fn MV _ => true | V _ => false) xs andalso List.all (ok (xs @ scope)) es
        | Sub _ => false
    in
      if symbol_of name <> NONE then raise MKTDS ("defined before: " ^ name)
      else if distinct args andalso sort_of body = result andalso ok [] body then enter d
      else raise MKTDS ("not a definition: " ^ name)
    end
  (* [WHY] The arguments are variables and differ from all variables that the body binds, so nothing is captured and
     the sentence needs no other condition. An instance for terms is made by allE. *)
  fun definition name xs =
    case definition_of name of
      NONE => raise MKTDS ("not defined: " ^ name)
    | SOME (d as {args, body, result, ...}) =>
        let
          val n = length args
          val _ = if length xs = n + length (auxiliary d) then () else raise MKTDS ("the bound variables of the definition of " ^ name)
          val (ys, zs) = (List.take (xs, n), List.drop (xs, n))
          fun name_of (MV y) = y | name_of (V y) = y
          val a = {vars = ListPair.zip (List.map name_of (auxiliary d), zs), exprs = ListPair.zip (args, List.map Var ys)}
          val (left, right) = (Node (name, [], List.map Var ys), assign a body)
          val p = if result = Form then Node ("Iff", [], [left, right]) else eq left right
        in make (need [] (pairwise_distinct xs), [], List.foldr (fn (y, p) => all y p) p ys) end
  (* ---- natural deduction ---- *)
  fun assume p = let val p = checked Form p in make ([], [p], p) end
  fun impI p (Thm (c, h, q)) = make (c, List.filter (fn r => r <> p) h, imp (checked Form p) q)
  fun impE (Thm (c, h, Node ("Imp", _, [p, q]))) (Thm (d, k, r)) =
        if p = r then make (join c d, join h k, q) else raise MKTDS "impE: not the premise"
    | impE _ _ = raise MKTDS "impE: not an implication"
  fun allI x (Thm (c, h, p)) = make (join c (need c (List.map (fn q => NotFree (x, q)) h)), h, all x p)
  fun allE t (Thm (c, h, Node ("All", [x], [p]))) =
        make (join c (need c [FreeFor (checked Term t, x, p)]), h, put c t x p)
    | allE _ _ = raise MKTDS "allE: not a universal formula"

  (* ---- connectives and quantifiers ----
     [WHY] Each rule holds if the symbol is read as its usual abbreviation by Bot, Imp and All, so the rules add no
     strength; that they are enough is tested (tests/mktds_pedestal.ML). *)
  fun node s ps = Node (s, [], ps)
  fun without p h = List.filter (fn r => r <> p) h
  fun not_free x es = List.map (fn e => NotFree (x, e)) es
  (* the conditions c, with t free for x in p, and p[t/x] *)
  fun put_under c t x p = let val c = join c (need c [FreeFor (checked Term t, x, p)]) in (c, put c t x p) end
  fun is_instance (c, q) r = evaluate c r = evaluate c q orelse raise MKTDS "not the instance of the formula"

  fun notI p (Thm (c, h, Node ("Bot", _, _))) = make (c, without p h, node "Not" [checked Form p])
    | notI _ _ = raise MKTDS "notI: not falsity"
  fun notE (Thm (c, h, Node ("Not", _, [p]))) (Thm (d, k, q)) =
        if p = q then make (join c d, join h k, bot ()) else raise MKTDS "notE: another formula"
    | notE _ _ = raise MKTDS "notE: not a negation"
  fun unions xss = List.foldr (fn (xs, ys) => join xs ys) [] xss
  fun andI ths = make (unions (List.map conds ths), unions (List.map hyps ths), node "And" (List.map concl ths))
  fun andE i (Thm (c, h, Node ("And", _, ps))) =
        if 1 <= i andalso i <= length ps then make (c, h, List.nth (ps, i - 1)) else raise MKTDS "andE: no such member"
    | andE _ _ = raise MKTDS "andE: not a conjunction"
  fun orI i others (Thm (c, h, p)) =
    if 1 <= i andalso i <= length others + 1 then
      let val others = List.map (checked Form) others
      in make (c, h, node "Or" (List.take (others, i - 1) @ p :: List.drop (others, i - 1))) end
    else raise MKTDS "orI: no such member"
  (* [WHY] r is given, because the disjunction of no formulas has no case that shows it. *)
  fun orE r (Thm (c, h, Node ("Or", _, ps))) cases =
        if length ps <> length cases then raise MKTDS "orE: not one case for each member"
        else if List.exists (fn th => concl th <> r) cases then raise MKTDS "orE: another conclusion"
        else make (unions (c :: List.map conds cases),
                   unions (h :: ListPair.map (fn (p, th) => without p (hyps th)) (ps, cases)), checked Form r)
    | orE _ _ _ = raise MKTDS "orE: not a disjunction"
  fun iffI (Thm (c, h, Node ("Imp", _, [p, q]))) (Thm (d, k, Node ("Imp", _, [r, s]))) =
        if p = s andalso q = r then make (join c d, join h k, node "Iff" [p, q]) else raise MKTDS "iffI: not the converse"
    | iffI _ _ = raise MKTDS "iffI: not implications"
  fun iffE1 (Thm (c, h, Node ("Iff", _, [p, q]))) = make (c, h, imp p q) | iffE1 _ = raise MKTDS "iffE1: not an equivalence"
  fun iffE2 (Thm (c, h, Node ("Iff", _, [p, q]))) = make (c, h, imp q p) | iffE2 _ = raise MKTDS "iffE2: not an equivalence"

  fun exI x p t (Thm (c, h, q)) =
    let val i as (c, _) = put_under c t x (checked Form p) val _ = is_instance i q in make (c, h, Node ("Ex", [x], [p])) end
  fun exE (Thm (c, h, Node ("Ex", [x], [p]))) (Thm (d, k, q)) =
        let val (c, k) = (join c d, without p k) in make (join c (need c (not_free x (q :: k))), join h k, q) end
    | exE _ _ = raise MKTDS "exE: not an existential formula"
  fun exUniqueI x p t (Thm (c, h, q)) (Thm (d, k, Node ("Eq", _, [y, u]))) =
        if y <> Var x orelse u <> t then raise MKTDS "exUniqueI: not the equation"
        else
          let
            val i as (c, _) = put_under (join c d) t x (checked Form p)
            val _ = is_instance i q
            val k = without p k
          in make (join c (need c (not_free x (t :: k))), join h k, Node ("ExUnique", [x], [p])) end
    | exUniqueI _ _ _ _ _ = raise MKTDS "exUniqueI: not an equation"
  fun exUniqueE1 (Thm (c, h, Node ("ExUnique", [x], [p]))) = make (c, h, Node ("Ex", [x], [p]))
    | exUniqueE1 _ = raise MKTDS "exUniqueE1: not a formula of unique existence"
  fun exUniqueE2 s t (Thm (c, h, Node ("ExUnique", [x], [p]))) (Thm (d, k, q)) (Thm (e, l, r)) =
        let
          val i as (c, _) = put_under (join c (join d e)) s x p
          val j as (c, _) = put_under c t x p
          val _ = is_instance i q andalso is_instance j r
        in make (c, join h (join k l), eq s t) end
    | exUniqueE2 _ _ _ _ _ = raise MKTDS "exUniqueE2: not a formula of unique existence"

  fun allSetI x (Thm (c, h, p)) =
    let val h = without (node "isSet" [Var x]) h in make (join c (need c (not_free x h)), h, Node ("AllSet", [x], [p])) end
  fun allSetE (Thm (c, h, Node ("AllSet", [x], [p]))) (Thm (d, k, Node ("isSet", _, [t]))) =
        let val (c, q) = put_under (join c d) t x p in make (c, join h k, q) end
    | allSetE _ _ = raise MKTDS "allSetE"
  (* [WHY] AllIn and ExIn bind x in a too, as Node binds in every argument. So their rules demand that x is not free in a. *)
  fun allInI x a (Thm (c, h, p)) =
    let val h = without (mem (Var x) (checked Term a)) h
    in make (join c (need c (not_free x (a :: h))), h, Node ("AllIn", [x], [a, p])) end
  fun allInE (Thm (c, h, Node ("AllIn", [x], [a, p]))) (Thm (d, k, Node ("In", _, [t, b]))) =
        if a <> b then raise MKTDS "allInE: another class"
        else let val (c, q) = put_under (join c d) t x p in make (join c (need c (not_free x [a])), join h k, q) end
    | allInE _ _ = raise MKTDS "allInE"
  fun exInI x p (Thm (c, h, Node ("In", _, [t, a]))) (Thm (d, k, q)) =
        let val i as (c, _) = put_under (join c d) t x (checked Form p) val _ = is_instance i q
        in make (join c (need c (not_free x [a])), join h k, Node ("ExIn", [x], [a, p])) end
    | exInI _ _ _ _ = raise MKTDS "exInI: not a membership"
  fun exInE (Thm (c, h, Node ("ExIn", [x], [a, p]))) (Thm (d, k, q)) =
        let val (c, k) = (join c d, without p (without (mem (Var x) a) k))
        in make (join c (need c (not_free x (a :: q :: k))), join h k, q) end
    | exInE _ _ = raise MKTDS "exInE"

  (* ---- schemes ---- *)
  fun with_conditions new (Thm (c, h, p)) =
    let
      fun ok c = case c of
          Distinct _ => c
        | NotFree (_, e) => (sort_of e; c)
        | FreeFor (t, _, e) => (checked Term t; sort_of e; c)
      val c = join c (List.map ok new)
    in make (c, List.map (evaluate c) h, evaluate c p) end
  fun put_in (a as {exprs, ...} : assignment) e = let val q = evaluate [] (assign a e) in (sort_of q; q) end
  fun fits (a as {exprs, ...} : assignment) es =
    List.all (fn (m, s) => case lookup m exprs of SOME t => sort_of t = s | NONE => true) (List.concat (List.map metas es))
    orelse raise MKTDS "an instance of the wrong sort"
  (* [WHY] The conditions of a theorem scheme are not decided here, also not without metavariables: a theorem that
     uses the scheme counts when each of them is proved (discharge). *)
  fun instantiate a (Thm (c, h, p)) =
    let val _ = fits a (p :: h @ List.map (fn m => Meta m) (List.concat (List.map metas_cond c)))
    in make (List.foldl (fn (c, cs) => join cs [assign_cond a c]) [] c, List.map (put_in a) h, put_in a p) end

  (* ---- the definitions that the axioms and the codes use ---- *)
  local
    val P = Meta ("P", Form)
    val (A, B, C, F, T, U) = (Meta ("A", Term), Meta ("B", Term), Meta ("C", Term), Meta ("F", Term), Meta ("T", Term), Meta ("U", Term))
    val (x, y, z, u, r) = (MV "x", MV "y", MV "z", MV "u", MV "r")
    val (vx, vy, vz, vu, vr) = (Var x, Var y, Var z, Var u, Var r)
    fun def result (name, args, body) = define {name = name, args = args, body = body, result = result}
    val (form, term) = (def Form, def Term)
    fun sy s es = Node (s, [], es)
    fun bi s x es = Node (s, [x], es)
    fun neg p = sy "Not" [p]
    fun conj p q = sy "And" [p, q]
    fun disj p q = sy "Or" [p, q]
    fun iff p q = sy "Iff" [p, q]
    fun ex x p = bi "Ex" x [p]
    fun set t = sy "isSet" [t]
    fun all_set x p = bi "AllSet" x [p]
    fun all_in x a p = bi "AllIn" x [a, p]
    fun ex_in x a p = bi "ExIn" x [a, p]
    fun sub a b = sy "Subclass" [a, b]
    fun pair a b = sy "pair" [a, b]
    fun imps ps q = List.foldr (fn (p, q) => imp p q) q ps
    fun conjs [p] = p | conjs (p :: ps) = conj p (conjs ps) | conjs [] = raise MKTDS "conjs"
    val (a, b, c, f, t, u') = ("A", "B", "C", "F", "T", "U")
  in
    val () = List.app form
      [("isSet", [a], ex y (mem A vy)),
       ("Subclass", [a, b], all_in x A (mem vx B))]
    val () = List.app term
      [("empty_class", [], class x (bot ())),
       ("upair", [a, b], class x (disj (eq vx A) (eq vx B))),
       ("singleton", [a], sy "upair" [A, A]),
       (* Kuratowski: (a, b) = {{a}, {a, b}} *)
       ("pair", [a, b], sy "upair" [sy "singleton" [A], sy "upair" [A, B]]),
       ("union", [a], class x (ex_in y A (mem vx vy))),
       ("power", [a], class x (sub vx A)),
       ("image", [f, a], class y (ex_in x A (mem (pair vx vy) F))),
       ("successor", [a], class x (disj (mem vx A) (eq vx A)))]
    val () = List.app form
      [("isSingleValued", [f], all_set x (all_set y (all_set z
          (imp (conj (mem (pair vx vy) F) (mem (pair vx vz) F)) (eq vy vz))))),
       ("isIndClass", [a], conj (mem (sy "empty_class" []) A) (all_in x A (mem (sy "successor" [vx]) A)))]
    val () = term ("omega", [], class x (all y (imp (sy "isIndClass" [vy]) (mem vx vy))))
    val () = List.app form
      [("isOneToOne", [f], all_set x (all_set y (all_set z
          (imp (conj (mem (pair vx vz) F) (mem (pair vy vz) F)) (eq vx vy))))),
       ("Injects", [a, b], ex z (conj (sy "isSingleValued" [vz]) (conj (sy "isOneToOne" [vz])
          (all_in x A (ex_in y B (mem (pair vx vy) vz)))))),
       ("isTransClass", [u'], all_in x U (sub vx U)),
       ("isHereditary", [u'], all_in x U (all y (imp (sub vy vx) (mem vy U)))),
       ("isPowerful", [u'], all_in x U (mem (sy "power" [vx]) U)),
       ("isPairful", [u'], all_in x U (all_in y U (mem (sy "upair" [vx, vy]) U))),
       ("isTight", [u'], all y (imp (sub vy U) (iff (neg (sy "Injects" [U, vy])) (mem vy U)))),
       ("isClassUniverse", [u'], conjs [mem (sy "omega" []) U, sy "isTransClass" [U], sy "isHereditary" [U],
                                              sy "isPowerful" [U], sy "isTight" [U], sy "isPairful" [U]])]
    (* Codes. A name is the list of the bits of its characters. A code is a variable, a constant, an application or
       a binder: pairs whose first component is one of four different sets. *)
    fun tag 0 = sy "empty_class" [] | tag n = sy "singleton" [tag (n - 1)]
    val () = List.app term
      [("bit0", [a], pair (tag 0) A), ("bit1", [a], pair (tag 1) A),
       ("code_var", [a], pair (tag 0) A), ("code_const", [a], pair (tag 1) A),
       ("code_app", [a, b], pair (tag 2) (pair A B)), ("code_bind", [a, b], pair (tag 3) (pair A B))]
    (* The least class with the closure properties. X is the code of a name, T and C are codes. *)
    val X = Meta ("X", Term)
    val x' = "X"
    fun inr t = mem t vr
    val () = List.app form
      [("NotFreeIn", [x', c], all r (imp (conjs
          [all_set y (imp (neg (eq X vy)) (inr (sy "code_var" [vy]))),
           all_set y (inr (sy "code_const" [vy])),
           all y (all z (imps [inr vy, inr vz] (inr (sy "code_app" [vy, vz])))),
           all_set y (inr (sy "code_bind" [X, vy])),
           all_set y (all z (imp (inr vz) (inr (sy "code_bind" [vy, vz]))))]) (inr C))),
       ("FreeForIn", [t, x', c], all r (imp (conjs
          [all_set y (imp (sy "NotFreeIn" [X, vy]) (inr vy)),
           all_set y (inr (sy "code_var" [vy])),
           all y (all z (imps [inr vy, inr vz] (inr (sy "code_app" [vy, vz])))),
           all_set y (all z (imps [sy "NotFreeIn" [vy, T], inr vz] (inr (sy "code_bind" [vy, vz]))))]) (inr C)))]

    (* ---- the axioms: conditions and statement ---- *)
    val axioms =
      let
        val (s, t) = (Meta ("S", Term), T)
        val (a, b, f, x', u', y') = (V "a", V "b", V "f", V "x", V "u", V "y")
        val (va, vb, vf, vx', vu', vy') = (Var a, Var b, Var f, Var x', Var u', Var y')
      in
        [("double_negation", [], imp (imp (imp P (bot ())) (bot ())) P),
         ("refl", [], eq t t),
         ("leibniz", [FreeFor (s, x, P), FreeFor (t, x, P)], imps [eq s t, Sub (P, s, x)] (Sub (P, t, x))),
         ("comprehension_elim", [FreeFor (t, x, P)], imp (mem t (class x P)) (Sub (P, t, x))),
         ("comprehension_intro", [FreeFor (t, x, P)], imps [set t, Sub (P, t, x)] (mem t (class x P))),
         ("extensionality", [], all a (all b (imp (all x' (iff (mem vx' va) (mem vx' vb))) (eq va vb)))),
         ("set_exists", [], ex x' (set vx')),
         ("replacement", [], all f (imp (sy "isSingleValued" [vf]) (all_set a (set (sy "image" [vf, va]))))),
         ("union_set", [], all_set a (set (sy "union" [va]))),
         ("regularity", [], all a (imp (ex u' (mem vu' va))
            (ex_in u' va (neg (ex x' (conj (mem vx' vu') (mem vx' va))))))),
         ("global_choice", [], all_set x' (imp (ex y' (mem vy' vx')) (mem (choice vx') vx'))),
         ("tarski", [], all_set x' (ex u' (conj (set vu') (conj (mem vx' vu') (sy "isClassUniverse" [vu'])))))]
      end
    val () = List.app (fn (_, _, p) => ignore (checked Form p)) axioms
  end
  fun axiom name a =
    case List.find (fn (n, _, _) => n = name) axioms of
      NONE => raise MKTDS ("no axiom " ^ name)
    | SOME (_, c, p) =>
        let val _ = fits a (p :: List.map (fn m => Meta m) (List.concat (List.map metas_cond c)))
        in make (need [] (List.map (assign_cond a) c), [], put_in a p) end

  (* ---- side conditions as formulas ---- *)
  local
    fun sy s es = Node (s, [], es)
    fun bits c = List.tabulate (8, fn i => Word.andb (Word.>> (Word.fromInt (Char.ord c), Word.fromInt (7 - i)), 0w1) = 0w1)
    fun name x = List.foldr (fn (b, t) => sy (if b then "bit1" else "bit0") [t]) (sy "empty_class" [])
                            (List.concat (List.map bits (String.explode x)))
    fun var_name (V x) = name x | var_name (MV _) = raise MKTDS "statement: a metavariable"
    fun code e =
      case e of
        Var x => sy "code_var" [var_name x]
      | Node (s, xs, es) =>
          List.foldr (fn (x, b) => sy "code_bind" [var_name x, b])
            (List.foldl (fn (e, f) => sy "code_app" [f, code e]) (sy "code_const" [name s]) es) xs
      | _ => raise MKTDS "statement: a metavariable"
  in
    fun statement c =
      case c of
        Distinct (x, y) => sy "Not" [eq (var_name x) (var_name y)]
      | NotFree (x, e) => sy "NotFreeIn" [var_name x, code e]
      | FreeFor (t, x, e) => sy "FreeForIn" [code t, var_name x, code e]
  end
  (* [HOW I KNOW] The formula `statement c` has a proof only if c holds: docs/reference/models/mktds_model.tex, "thm:statement", on paper,
     where the theory is consistent. *)
  fun discharge (lemma as Thm (_, k, q)) (Thm (c, h, p)) =
    if not (is_theorem lemma andalso null k) then raise MKTDS "discharge: not a theorem without hypotheses"
    else case List.partition (fn d => ground_cond d andalso statement d = q) c of
      ([], _) => raise MKTDS "discharge: no condition has this statement"
    | (_, left) => make (left, h, p)
end;
