(* program/mktds/mktds_kernel.ML: the kernel of MKTDS, the schematic system: Morse-Kelley class theory with
   global choice and Tarski's axiom, with schemes of axioms and theorems, and without quotation and antiquotation. Design and choices: mktds_kernel.ML.dev.md. Trusted: this whole file. It loads nothing. *)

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

  type symbol = {name : string, vars : int, args : sort list, result : sort}
  val primitives : symbol list =
    [{name = "Bot", vars = 0, args = [], result = Form}, {name = "In", vars = 0, args = [Term, Term], result = Form},
     {name = "Eq", vars = 0, args = [Term, Term], result = Form}, {name = "Imp", vars = 0, args = [Form, Form], result = Form},
     {name = "All", vars = 1, args = [Form], result = Form}, {name = "Class", vars = 1, args = [Form], result = Term},
     {name = "choice", vars = 0, args = [Term], result = Term}]

  (* The language is the primitives and the defined symbols. A definition: name(vars; args) stands for body. The other variables that body binds are auxiliary: any
     that satisfy the side conditions may be taken. apart: (x, a) demands that x is not free in the argument a. *)
  type definition = {name : string, vars : string list, args : (string * sort) list,
                     apart : (string * string) list, body : expr, result : sort}

  (* A symbol that binds no variable and has only class terms as arguments is a function or predicate symbol: one
     sentence defines it. A connective or a quantifier has formulas as arguments, so its definition is a scheme. *)
  fun is_scheme ({vars, args, ...} : definition) = not (null vars andalso List.all (fn (_, s) => s = Term) args)

  fun distinct [] = true
    | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
  fun member x xs = List.exists (fn y => y = x) xs

  (* the variables that the body of a definition binds besides vars, in the order of the body *)
  fun bound e =
    case e of Node (_, xs, es) => xs @ List.concat (List.map bound es) | _ => []
  fun auxiliary ({vars, body, ...} : definition) =
    List.rev (List.foldl (fn (x, xs) => if member x xs orelse member x (List.map MV vars) then xs else x :: xs) [] (bound body))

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

  (* The conditions that are left of a condition, each of them exact: [] if it holds in every instance that satisfies
     known. A condition without metavariables is decided: it holds, or MKTDS is raised. *)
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
  and holds known c = null (rest known c) handle MKTDS _ => false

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
  fun evaluate known e =
    case e of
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
    case e of
      Var _ => []
    | Node (_, _, es) => List.concat (List.map metas es)
    | Meta m => [m]
    | Sub (e, t, _) => metas e @ metas t
  fun metas_cond c = case c of Distinct _ => [] | NotFree (_, e) => metas e | FreeFor (t, _, e) => metas t @ metas e
end;

signature MKTDS_KERNEL =
sig
  type thm
  (* conditions, hypotheses, conclusion. Without conditions and metavariables a theorem, else a theorem scheme: each
     instance that satisfies the conditions is a theorem. *)
  val conds : thm -> MKTDSLanguage.cond list
  val hyps : thm -> MKTDSLanguage.expr list
  val concl : thm -> MKTDSLanguage.expr
  val is_theorem : thm -> bool                        (* no metavariable, no condition left *)
  val definitions : unit -> MKTDSLanguage.definition list                          (* in order of definition *)
  val axioms : (string * MKTDSLanguage.cond list * MKTDSLanguage.expr) list
  val sort_of : MKTDSLanguage.expr -> MKTDSLanguage.sort            (* refuses what is not well-formed *)
  (* an instance of an axiom; its conditions are decided, or stay if metavariables are left *)
  val axiom : string -> MKTDSLanguage.assignment -> thm
  val define : MKTDSLanguage.definition -> unit
  (* The sentence that defines a function or predicate symbol: all a b. s(a, b) = body, or all a b. s(a, b) <-> body.
     The list names its bound variables: the arguments, then the auxiliary variables. They are different. *)
  val definition : string -> MKTDSLanguage.var list -> thm
  (* an instance of the definition scheme of a connective or quantifier, with names for the auxiliary variables *)
  val scheme_conditions : MKTDSLanguage.definition -> MKTDSLanguage.cond list
  val unfold_scheme : MKTDSLanguage.var list -> MKTDSLanguage.expr -> thm                     (* p --> body, or t = body *)
  val fold_scheme : MKTDSLanguage.var list -> MKTDSLanguage.expr -> thm                       (* body --> p *)
  (* natural deduction *)
  val assume : MKTDSLanguage.expr -> thm                                     (* p |- p *)
  val impI : MKTDSLanguage.expr -> thm -> thm                                (* H, p |- q   gives   H |- p --> q *)
  val impE : thm -> thm -> thm                                (* H |- p --> q  and  K |- p   give   H, K |- q *)
  val allI : MKTDSLanguage.var -> thm -> thm               (* H |- p   gives   H |- all x. p,   x not free in H *)
  val allE : MKTDSLanguage.expr -> thm -> thm              (* H |- all x. p  gives  H |- p[t/x], t free for x in p *)
  (* schemes *)
  val with_conditions : MKTDSLanguage.cond list -> thm -> thm       (* adds conditions and evaluates under them *)
  val instantiate : MKTDSLanguage.assignment -> thm -> thm          (* its conditions stay, also those that hold *)
  val statement : MKTDSLanguage.cond -> MKTDSLanguage.expr          (* a condition about codes, as a formula *)
  val discharge : thm -> thm -> thm               (* a theorem |- statement c removes the condition c *)
end;

structure MKTDSKernel :> MKTDS_KERNEL =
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
  fun definition_of name = List.find (fn d : definition => #name d = name) (!defined)
  fun symbol_of name =
    case List.find (fn s : symbol => #name s = name) primitives of
      SOME s => SOME s
    | NONE => Option.map (fn d : definition => {name = name, vars = length (#vars d), args = List.map #2 (#args d),
                                                result = #result d}) (definition_of name)
  fun sort_of e =
    case e of
      Var _ => Term
    | Meta (_, s) => s
    | Sub (e, t, _) => if sort_of t = Term then sort_of e else raise MKTDS "a formula is put for a variable"
    | Node (s, xs, es) =>
        (case symbol_of s of
           SOME {vars, args, result, ...} =>
             if vars = length xs andalso distinct xs andalso args = List.map sort_of es then result
             else raise MKTDS ("the arguments of " ^ s)
         | NONE => raise MKTDS ("no symbol " ^ s))
  fun checked s e = if sort_of e = s then e else raise MKTDS "a formula and a term confused"
  (* one sort for each metavariable *)
  fun one_sort ms = List.all (fn (m, s) => List.all (fn (n, r) => n <> m orelse r = s) ms) ms
  fun make (c, h, p) =
    if one_sort (List.concat (List.map metas (p :: h) @ List.map metas_cond c)) then Thm (c, h, p)
    else raise MKTDS "a metavariable with two sorts"

  fun pairwise_distinct [] = []
    | pairwise_distinct (x :: rest) = List.map (fn y => Distinct (x, y)) rest @ pairwise_distinct rest
  (* [WHY] The auxiliary variables are free in no argument, so the choice among them does not matter: the bodies
     differ only in names of bound variables. *)
  fun scheme_conditions (d as {vars, args, apart, ...} : definition) =
    let
      val (xs, ys) = (List.map MV vars, auxiliary d)
      fun arg a = Meta (a, valOf (lookup a args))
    in pairwise_distinct (xs @ ys) @ List.concat (List.map (fn y => List.map (fn a => NotFree (y, Meta a)) args) ys) @
       List.map (fn (x, a) => NotFree (MV x, arg a)) apart end
  (* [WHY] What is free in the body is free in the arguments outside the binders vars, so the new symbol can be
     eliminated, also under a substitution that is free for its variable. *)
  fun define (d as {name, vars, args, apart, body, result}) =
    let
      fun ok scope e =
        case e of
          Var (V x) => raise MKTDS ("definition of " ^ name ^ ": the name " ^ x ^ " instead of a metavariable")
        | Var x => member x scope
        | Meta (a, s) => member (a, s) args andalso List.all (fn x => member (MV x) scope orelse member (x, a) apart) vars
        | Node (_, xs, es) => List.all (fn MV _ => true | V _ => false) xs andalso List.all (ok (xs @ scope)) es
        | Sub _ => false
    in
      if symbol_of name <> NONE then raise MKTDS ("defined before: " ^ name)
      else if distinct vars andalso distinct (List.map #1 args) andalso
              List.all (fn (x, a) => member x vars andalso lookup a args <> NONE) apart andalso
              sort_of body = result andalso ok [] body
      then defined := d :: !defined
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
          val _ = if is_scheme d then raise MKTDS ("defined by a scheme: " ^ name) else ()
          val _ = if length xs = n + length (auxiliary d) then () else raise MKTDS ("the bound variables of the definition of " ^ name)
          val (ys, zs) = (List.take (xs, n), List.drop (xs, n))
          fun name_of (MV y) = y | name_of (V y) = y
          val a = {vars = ListPair.zip (List.map name_of (auxiliary d), zs), exprs = ListPair.zip (List.map #1 args, List.map Var ys)}
          val (left, right) = (Node (name, [], List.map Var ys), assign a body)
          val p = if result = Form then Node ("Iff", [], [left, right]) else eq left right
        in make (need [] (pairwise_distinct xs), [], List.foldr (fn (y, p) => all y p) p ys) end
  fun instance_of ys e =
    case e of
      Node (s, xs, es) =>
        (case definition_of s of
           NONE => raise MKTDS ("not defined: " ^ s)
         | SOME d =>
             let
               val _ = sort_of e
               val _ = if is_scheme d then () else raise MKTDS ("defined by a sentence: " ^ s)
               val own = auxiliary d
               val _ = if length own = length ys then () else raise MKTDS ("the auxiliary variables of " ^ s)
               fun name_of (MV y) = y | name_of (V y) = y
               val a = {vars = ListPair.zip (#vars d, xs) @ ListPair.zip (List.map name_of own, ys),
                        exprs = ListPair.zip (List.map #1 (#args d), es)}
             in (need [] (List.map (assign_cond a) (scheme_conditions d)), assign a (#body d), #result d) end)
    | _ => raise MKTDS "no defined symbol"
  fun unfold_scheme ys e =
    let val (c, body, s) = instance_of ys e in make (c, [], if s = Form then imp e body else eq e body) end
  fun fold_scheme ys e =
    let val (c, body, s) = instance_of ys e
    in if s = Form then make (c, [], imp body e) else raise MKTDS "fold_scheme: a term; use unfold_scheme" end

  (* ---- natural deduction ---- *)
  fun assume p = make ([], [checked Form p], checked Form p)
  fun impI p (Thm (c, h, q)) = make (c, List.filter (fn r => r <> p) h, imp (checked Form p) q)
  fun impE (Thm (c, h, Node ("Imp", _, [p, q]))) (Thm (d, k, r)) =
        if p = r then make (join c d, join h k, q) else raise MKTDS "impE: not the premise"
    | impE _ _ = raise MKTDS "impE: not an implication"
  fun allI x (Thm (c, h, p)) = make (join c (need c (List.map (fn q => NotFree (x, q)) h)), h, all x p)
  fun allE t (Thm (c, h, Node ("All", [x], [p]))) =
        make (join c (need c [FreeFor (checked Term t, x, p)]), h, put c t x p)
    | allE _ _ = raise MKTDS "allE: not a universal formula"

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
    val (P, Q) = (Meta ("P", Form), Meta ("Q", Form))
    val (A, B, C, F, T, U) = (Meta ("A", Term), Meta ("B", Term), Meta ("C", Term), Meta ("F", Term), Meta ("T", Term), Meta ("U", Term))
    val (x, y, z, u, r) = (MV "x", MV "y", MV "z", MV "u", MV "r")
    val (vx, vy, vz, vu, vr) = (Var x, Var y, Var z, Var u, Var r)
    fun def result (name, vars, args, apart, body) =
      define {name = name, vars = vars, args = args, apart = apart, body = body, result = result}
    val (form, term) = (def Form, def Term)
    fun sy s es = Node (s, [], es)
    fun bi s x es = Node (s, [x], es)
    fun neg p = sy "Not" [p]
    fun conj p q = sy "And" [p, q]
    fun disj p q = sy "Or" [p, q]
    fun iff p q = sy "Iff" [p, q]
    fun ex x p = bi "Ex" x [p]
    fun set t = sy "Set" [t]
    fun all_set x p = bi "AllSet" x [p]
    fun all_in x a p = bi "AllIn" x [a, p]
    fun ex_in x a p = bi "ExIn" x [a, p]
    fun sub a b = sy "Sub" [a, b]
    fun pair a b = sy "pair" [a, b]
    fun imps ps q = List.foldr (fn (p, q) => imp p q) q ps
    fun conjs [p] = p | conjs (p :: ps) = conj p (conjs ps) | conjs [] = raise MKTDS "conjs"
    val (p, q, a, b, c, f, t, u') = (("P", Form), ("Q", Form), ("A", Term), ("B", Term), ("C", Term), ("F", Term), ("T", Term), ("U", Term))
  in
    val () = List.app form
      [("Not", [], [p], [], imp P (bot ())),
       ("And", [], [p, q], [], neg (imp P (neg Q))),
       ("Or", [], [p, q], [], imp (neg P) Q),
       ("Iff", [], [p, q], [], conj (imp P Q) (imp Q P)),
       ("Ex", ["x"], [p], [], neg (all x (neg P))),
       ("ExUnique", ["x"], [p], [], ex y (all x (iff P (eq vx vy)))),
       ("Set", [], [a], [], ex y (mem A vy)),
       ("AllSet", ["x"], [p], [], all x (imp (set vx) P)),
       ("AllIn", ["x"], [a, p], [("x", "A")], all x (imp (mem vx A) P)),
       ("ExIn", ["x"], [a, p], [("x", "A")], ex x (conj (mem vx A) P)),
       ("Sub", [], [a, b], [], all_in x A (mem vx B))]
    val () = List.app term
      [("empty_class", [], [], [], class x (bot ())),
       ("upair", [], [a, b], [], class x (disj (eq vx A) (eq vx B))),
       ("singleton", [], [a], [], sy "upair" [A, A]),
       (* Kuratowski: (a, b) = {{a}, {a, b}} *)
       ("pair", [], [a, b], [], sy "upair" [sy "singleton" [A], sy "upair" [A, B]]),
       ("union", [], [a], [], class x (ex_in y A (mem vx vy))),
       ("power", [], [a], [], class x (sub vx A)),
       ("image", [], [f, a], [], class y (ex_in x A (mem (pair vx vy) F))),
       ("successor", [], [a], [], class x (disj (mem vx A) (eq vx A)))]
    val () = List.app form
      [("SingleValued", [], [f], [], all_set x (all_set y (all_set z
          (imp (conj (mem (pair vx vy) F) (mem (pair vx vz) F)) (eq vy vz))))),
       ("Inductive", [], [a], [], conj (mem (sy "empty_class" []) A) (all_in x A (mem (sy "successor" [vx]) A)))]
    val () = term ("omega", [], [], [], class x (all y (imp (sy "Inductive" [vy]) (mem vx vy))))
    val () = List.app form
      [("OneToOne", [], [f], [], all_set x (all_set y (all_set z
          (imp (conj (mem (pair vx vz) F) (mem (pair vy vz) F)) (eq vx vy))))),
       ("Injects", [], [a, b], [], ex z (conj (sy "SingleValued" [vz]) (conj (sy "OneToOne" [vz])
          (all_in x A (ex_in y B (mem (pair vx vy) vz)))))),
       ("Transitive", [], [u'], [], all_in x U (sub vx U)),
       ("Hereditary", [], [u'], [], all_in x U (all y (imp (sub vy vx) (mem vy U)))),
       ("Powerful", [], [u'], [], all_in x U (mem (sy "power" [vx]) U)),
       ("Pairful", [], [u'], [], all_in x U (all_in y U (mem (sy "upair" [vx, vy]) U))),
       ("Tight", [], [u'], [], all y (imp (sub vy U) (iff (neg (sy "Injects" [U, vy])) (mem vy U)))),
       ("ClassUniverse", [], [u'], [], conjs [mem (sy "omega" []) U, sy "Transitive" [U], sy "Hereditary" [U],
                                              sy "Powerful" [U], sy "Tight" [U], sy "Pairful" [U]])]
    (* Codes. A name is the list of the bits of its characters. A code is a variable, a constant, an application or
       a binder: pairs whose first component is one of four different sets. *)
    fun tag 0 = sy "empty_class" [] | tag n = sy "singleton" [tag (n - 1)]
    val () = List.app term
      [("bit0", [], [a], [], pair (tag 0) A), ("bit1", [], [a], [], pair (tag 1) A),
       ("code_var", [], [a], [], pair (tag 0) A), ("code_const", [], [a], [], pair (tag 1) A),
       ("code_app", [], [a, b], [], pair (tag 2) (pair A B)), ("code_bind", [], [a, b], [], pair (tag 3) (pair A B))]
    (* The least class with the closure properties. X is the code of a name, T and C are codes. *)
    val X = Meta ("X", Term)
    val x' = ("X", Term)
    fun inr t = mem t vr
    val () = List.app form
      [("NotFreeIn", [], [x', c], [], all r (imp (conjs
          [all_set y (imp (neg (eq X vy)) (inr (sy "code_var" [vy]))),
           all_set y (inr (sy "code_const" [vy])),
           all y (all z (imps [inr vy, inr vz] (inr (sy "code_app" [vy, vz])))),
           all_set y (inr (sy "code_bind" [X, vy])),
           all_set y (all z (imp (inr vz) (inr (sy "code_bind" [vy, vz]))))]) (inr C))),
       ("FreeForIn", [], [t, x', c], [], all r (imp (conjs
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
         ("replacement", [], all f (imp (sy "SingleValued" [vf]) (all_set a (set (sy "image" [vf, va]))))),
         ("union", [], all_set a (set (sy "union" [va]))),
         ("regularity", [], all a (imp (ex u' (mem vu' va))
            (ex_in u' va (neg (ex x' (conj (mem vx' vu') (mem vx' va))))))),
         ("global_choice", [], all_set x' (imp (ex y' (mem vy' vx')) (mem (choice vx') vx'))),
         ("tarski", [], all_set x' (ex u' (conj (set vu') (conj (mem vx' vu') (sy "ClassUniverse" [vu'])))))]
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
  fun discharge (lemma as Thm (_, k, q)) (Thm (c, h, p)) =
    if not (is_theorem lemma andalso null k) then raise MKTDS "discharge: not a theorem without hypotheses"
    else case List.partition (fn d => ground_cond d andalso statement d = q) c of
      ([], _) => raise MKTDS "discharge: no condition has this statement"
    | (_, left) => make (left, h, p)
end;
