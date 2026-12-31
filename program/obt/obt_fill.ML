(**
  set_theory_prover/program/obt/obt_fill.ML
  Writes out the arguments that a proof of a theory file (.obt) leaves out, before the type checker reads the proof.

    (fle_trans p q)         for (fle_trans K x y z p q): the types of p and q show the rest
    add_comm                for (add_comm G x y), where the formula to be proved shows G, x and y
    (exists_intro _ t p)    _ stands for one argument, or for the type of a bound variable: (fn (x : _) => t)

  [WHY] It is not trusted. The type checker gets the complete proof with the statement as it is written, so a mistake
  here can refuse a proof, but proves nothing false. Only proofs may leave something out: a reader, and a file that uses this one,
  sees each statement, rule and definition as it is written.
  Loaded after obt_type_checker.ML. Method: obt_fill.ML.dev.md. Decision mktd3/left-out-arguments.
**)

structure ObtFill =
struct
  open ObtTypeChecker

  (* [WHY] ObtError: this rule does not fit, another one may. Missing: something inside an argument was not found, and no other
     rule for the symbol around it would find it; trying them all would double the time with every level. *)
  exception Missing of string

  fun isHole (Sym ("_", [])) = true
    | isHole _ = false

  (* ---- which arguments may be left out ---- *)

  (* A term of the form t shows what stands for m: m occurs with bound variables only, and in no argument of a premise variable. *)
  fun shows (m : string) (bound : string list) (t : Tm) : bool =
    let
      fun different [] = true
        | different (Var x :: rest) =
            List.exists (fn y => y = x) bound andalso not (List.exists (fn Var y => y = x | _ => false) rest) andalso different rest
        | different _ = false
    in
      case t of
          Meta (n, args) => n = m andalso different args
        | Sym (_, args) => List.exists (fn (xs, u) => shows m (xs @ bound) u) args
        | _ => false
    end

  (* The premises that the arguments of a rule stand for; NONE for a left side that is not the symbol with premise variables alone. *)
  fun argumentNames ({ subject = Sym (_, args), ... } : Rule) : string list option =
        if List.all (fn a as (_, Meta _) => direct a | _ => false) args
        then SOME (List.mapPartial (fn (_, Meta (m, _)) => SOME m | _ => NONE) args) else NONE
    | argumentNames _ = NONE

  (* The arguments that must be written: those that no type of a later premise shows, and of these those that the type of the whole
     does not show either. They depend on the rule or the statement alone, so a reader can tell them without the proof. *)
  fun needed (rule as { premises, ty, ... } : Rule) (names : string list) : string list * string list =
    let
      fun later _ [] = false
        | later m ({ name, ... } :: rest : Premise list) =
            if name = m then List.exists (fn { params, ty, ... } : Premise => shows m (List.map #1 params) ty) rest else later m rest
      val first = List.filter (fn m => not (later m premises)) names
    in (first, List.filter (fn m => not (shows m [] ty)) first) end

  (* What the arguments stand for, without the holes; NONE: not as many as this rule can have. *)
  fun placed (rule : Rule) (args : (string list * Tm) list) : (string * (string list * Tm)) list option =
    case argumentNames rule of
        NONE => NONE
      | SOME names =>
          let
            val (first, second) = needed rule names
            fun into ns = SOME (List.filter (fn (_, (_, u)) => not (isHole u)) (ListPair.zip (ns, args)))
            val n = length args
          in
            if n = length names then into names else if n = length first then into first
            else if n = length second then into second else NONE
          end

  fun arity ({ subject = Sym (_, args), ... } : Rule) = length args
    | arity _ = 0

  (* Does t leave something out? A symbol without rules is no matter of this file: the type checker refuses it. *)
  fun leavesOut (theory : Theory) (t : Tm) : bool =
    case t of
        Var _ => false
      | Meta (_, args) => List.exists (leavesOut theory) args
      | Par (_, args) => List.exists (leavesOut theory) args
      | Sym (f, args) =>
          isHole t orelse List.exists (leavesOut theory o #2) args orelse
          (case rulesOf (#typingsOf theory) f of
               [] => false
             | rules => not (List.exists (fn r => arity r = length args) rules))

  (* ---- finding them ---- *)

  fun listed names = String.concatWith " " names

  (* why no rule of f takes these arguments *)
  fun wrongNumber theory f args =
    let
      fun one rule =
        case argumentNames rule of
            NONE => NONE
          | SOME names =>
              let
                val (first, second) = needed rule names
                val ways = names :: (if first = names then [] else [first]) @ (if second = first then [] else [second])
              in SOME (String.concatWith " or " (List.map (fn [] => f | ns => "(" ^ f ^ " " ^ listed ns ^ ")") ways)) end
      val forms = List.mapPartial one (rulesOf (#typingsOf theory) f)
    in
      f ^ " has " ^ Int.toString (length args) ^ " argument(s) here" ^
      (case forms of [] => "" | form :: _ => ": write " ^ form)
    end

  (* All steps of the type checker that one proof may take here. *)
  val allowed = 20 * limit

  fun complete (theory : Theory) (context : Context) (proof : Tm) (statement : Tm) : Tm =
    let
      val used = ref 0
      fun rest () =
        (used := !used + !steps; steps := 0;
         if !used > allowed then raise Missing ("gave up after " ^ Int.toString allowed ^ " steps") else ())

      (* the term t, written out, and its type; expected: the type that it must have, if it is known *)
      fun term (ctx : Context) (t : Tm) (expected : Tm option) : Tm * Tm =
        let
          val _ = rest ()
          (* the type checker states no type of `type`, and a rule for a type is found by its symbol alone *)
          val form = case expected of SOME b => if same b isType then NONE else expected | NONE => NONE
          fun typed t' a = (t', getOpt (expected, a))
        in
          if not (leavesOut theory t) then
            (t, case expected of SOME b => b | NONE => (infer theory ctx t handle ObtError m => raise Missing m))
          else
            case t of
                Par (m, args) =>
                  (case List.find (fn p : Premise => #name p = m) (#pars ctx) of
                       NONE => raise Missing ("unknown premise " ^ m)
                     | SOME { params, ty, ... } =>
                         let
                           fun go ([], [], s, done) = typed (Par (m, List.rev done)) (subst s ty)
                             | go ((x, a) :: ps, u :: us, s, done) =
                                 let val (u', _) = term ctx u (SOME (subst s a)) in go (ps, us, (x, u') :: s, u' :: done) end
                             | go _ = raise Missing (m ^ " has " ^ Int.toString (length params) ^ " argument(s)")
                         in go (params, args, [], []) end)
              (* [WHY] ((fn (h : A) => t) p) is a named step of a proof: `have h : A by p`, then t. The type of t is the type of the
                 whole, which the rule of app does not show: it says (B x) for an x that is p. *)
              | Sym ("app", [([], Sym ("fn", [([], a), ([x], body)])), ([], p)]) =>
                  if isHole a then
                    let val (p', a') = term ctx p NONE in step' ctx x a' body p' expected end
                  else
                    let
                      val (a', _) = term ctx a (SOME isType)
                      val (p', _) = term ctx p (SOME a')
                    in step' ctx x a' body p' expected end
              | Sym (f, args) =>
                  if isHole t then
                    raise Missing ("_ stands here for a whole term" ^ (case expected of SOME b => " of type " ^ show b | NONE => "") ^
                                   ": only an argument that its neighbours or the statement show can be left out")
                  else
                    let
                      val fitting = List.mapPartial (fn r => Option.map (fn given => (r, given)) (placed r args)) (rulesOf (#typingsOf theory) f)
                      val (types, others) = List.partition (fn (r, _) => same (#ty r) isType) fitting
                      val rules = if isSome expected andalso not (isSome form) then fitting else others @ types
                      (* [WHY] Without an expected type, the type of an argument is the same for each rule: it is looked for once. *)
                      val seen = ref ([] : (Tm * (Tm * Tm)) list)
                      fun alone ctx' u =
                        case List.find (fn (v, _) => same u v) (!seen) of
                            SOME (_, answer) => answer
                          | NONE => let val answer = term ctx' u NONE in seen := (u, answer) :: !seen; answer end
                      fun try [] problem = raise Missing (getOpt (problem, wrongNumber theory f args))
                        | try ((r, given) :: rs) problem =
                            rule ctx t alone (r, given) form (length rules > 1)
                            handle ObtError m => (rest (); try rs (if isSome problem then problem else SOME m))
                      val (t', a) = try rules NONE
                    in typed t' a end
              | _ => raise Missing ("cannot write out " ^ show t)
        end

      and step' ctx x a body p expected =
        let
          val y = fresh x
          val (body', b) = term (extend ctx y a) (subst [(x, Var y)] body) expected
        in (Sym ("app", [([], Sym ("fn", [([], a), ([y], body')])), ([], p)]), subst [(y, p)] b) end

      (* t by one rule for its symbol. given: the arguments that are written; choose: other rules may fit too *)
      and rule ctx t alone ({ premises, subject, ty, ... } : Rule, given) expected choose =
        let
          val found = ref ([] : Solution)
          (* what stopped a written argument: its type has another form than this rule asks for, or it lacks something itself *)
          val problem = ref (NONE : exn option)
          fun note e = if isSome (!problem) then () else problem := SOME e
          fun known m = List.find (fn (n, _) => n = m) (!found)
          fun written m = List.find (fn (n, _) => n = m) given
          fun put m u = found := (m, u) :: List.filter (fn (n, _) => n <> m) (!found)
          (* learns from: a, with premise variables, is the type b or one that contains it. [WHY] The equations that `match`
             leaves for later are not looked at: the type checker decides them. *)
          fun learn ctx' ys (a, b) =
            case match theory ctx' (a, b) (ys, (!found, [])) of
                SOME (sol, _) => (found := sol; true)
              | NONE => isWide theory a andalso List.exists (fn b' => learn ctx' ys (a, b')) (wider theory ctx' b)
          val _ =
            case expected of
                NONE => ()
              | SOME b =>
                  if learn ctx [] (ty, b) orelse computes theory ty orelse isWide theory b then ()
                  else raise ObtError (show t ^ " has a type of the form " ^ show ty ^ ", expected " ^ show b)

          (* the premise with new names for its own variables: the context inside it, the names, its type *)
          fun inside ({ params, ty, ... } : Premise) xs =
            let
              val ys = List.map fresh (if length xs = length params then xs else List.map #1 params)
              val renamed = ListPair.zip (List.map #1 params, List.map Var ys)
              val ctx' = ListPair.foldl (fn ((_, a), y, c) => extend c y (instantiate (!found) (subst renamed a))) ctx (params, ys)
            in (ctx', ys, subst renamed ty) end
          fun opened (p : Premise) (xs, u) =
            if length xs <> length (#params p) then raise ObtError ("the form of " ^ show t ^ " is not " ^ show subject)
            else let val (ctx', ys, a) = inside p xs in (ctx', ys, a, subst (ListPair.zip (xs, List.map Var ys)) u) end

          (* Three ways to finish a premise; false: it must wait for others. *)
          (* a written argument whose type is known already *)
          fun checked (p : Premise) =
            case written (#name p) of
                NONE => false
              | SOME (m, arg) =>
                  let
                    val (ctx', ys, a, u) = opened p arg
                    val a' = instantiate (!found) a
                  in put m (ys, #1 (term ctx' u (SOME a'))); true end
                  handle Unsolved _ => false
          (* an argument that was found: its type may show others *)
          fun looked (p : Premise) =
            if isSome (written (#name p)) then false
            else
              case known (#name p) of
                  NONE => false
                | SOME (_, arg) =>
                    let val (ctx', ys, a, u) = opened p arg
                    in (ignore (instantiate (!found) a) handle Unsolved _ => ignore (learn ctx' ys (a, infer theory ctx' u))); true end
                    handle Unsolved _ => false | ObtError _ => true
          (* a written argument whose type shows others *)
          fun inferred (p : Premise) =
            case written (#name p) of
                NONE => false
              | SOME (m, arg) =>
                  let
                    val (ctx', ys, a, u) = opened p arg
                    val (u', b) = if null ys then alone ctx' u else term ctx' u NONE
                    fun fits v b =
                      learn ctx' ys (a, b) orelse
                      (isWide theory a andalso
                       (case reduce theory ctx' v of SOME v' => fits v' (infer theory ctx' v') | NONE => false))
                  in
                    if fits u' b then (put m (ys, u'); true)
                    else (note (ObtError (show u' ^ " has type " ^ show b ^ ", expected the form " ^ show a)); false)
                  end
                  handle Unsolved _ => false | e as Missing _ => (note e; false)

          fun without _ [] = []
            | without (p : Premise) (q :: qs) = if #name q = #name p then qs else q :: without p qs
          fun loop [] = ()
            | loop waiting =
                (case List.find checked waiting of
                     SOME p => loop (without p waiting)
                   | NONE =>
                 case List.find looked waiting of
                     SOME p => loop (without p waiting)
                   | NONE =>
                 case List.find inferred waiting of
                     SOME p => (problem := NONE; loop (without p waiting))
                   | NONE =>
                       (case !problem of
                            SOME e => raise e
                          | NONE =>
                              let val names = List.mapPartial (fn { name, ... } : Premise => if isSome (written name) then NONE else SOME name) waiting
                              in raise Missing ("cannot find " ^ String.concatWith ", " names ^ " in " ^ show t ^ ": write " ^
                                 (if length names = 1 then "this argument" else "these arguments")) end))
          val _ = loop premises

          (* [WHY] fn makes elements of Forall and of Pi. Without an expected type only the types of the found arguments tell
             which: the type of the body is a formula or not. *)
          val _ =
            if choose andalso not (isSome expected) then
              List.app (fn p : Premise =>
                if isSome (written (#name p)) then ()
                else let val (ctx', _, a, u) = opened p (#2 (valOf (known (#name p)))) in check theory ctx' u (instantiate (!found) a) end) premises
            else ()
          fun argument (_, Meta (m, _)) = #2 (valOf (known m))
            | argument a = a
        in
          case subject of
              Sym (f, args) => (Sym (f, List.map argument args), instantiate (!found) ty)
            | _ => raise ObtError "no symbol"
        end
    in
      steps := 0; memory := [];
      #1 (term context proof (SOME statement)) handle Missing m => raise ObtError m | Unsolved m => raise ObtError ("cannot find " ^ m)
    end

  (* A term as the reader reads it back. [WHY] `show` of the type checker is for messages: two variables with one name look alike there. *)
  fun written (t : Tm) : string =
    let
      fun names (Var x) = [x]
        | names (Sym (f, args)) = f :: List.concat (List.map (names o #2) args)
        | names (Meta (m, args)) = m :: List.concat (List.map names args)
        | names (Par (m, args)) = m :: List.concat (List.map names args)
      fun base x = case hd (String.fields (fn c => c = #"%") x) of "_" => "x" | y => y
      (* taken: the names that x must not have inside t *)
      fun apart taken x =
        let
          fun free y = not (List.exists (fn z => z = y) taken)
          fun next i = let val y = base x ^ Int.toString i in if free y then y else next (i + 1) end
        in if free (base x) then base x else next 1 end
      fun listed ws = "(" ^ String.concatWith " " ws ^ ")"
      (* puts: the names of the bound variables *)
      fun go puts t =
        case t of
            Var x => (case List.find (fn (y, _) => y = x) puts of SOME (_, y) => y | NONE => x)
          | Sym ("app", [([], f), ([], a)]) =>
              (case f of Sym (g, []) => listed ["(" ^ g ^ ")", go puts a] | _ => listed [go puts f, go puts a])
          | Sym ("app", _) => "app"
          | Sym (f, []) => f
          | Sym (f, [([], a), ([x], b)]) =>      (* f (x : A) -> b; the reader takes the three signs as one *)
              let val y = hd (named puts [x] b)
              in listed [f, "(" ^ y ^ " : " ^ go puts a ^ ")",
                         if takesBar f then "|" else if f = "fn" then "=>" else if f = "Forall" orelse f = "Pi" then "->" else "*",
                         go ((x, y) :: puts) b] end
          | Sym (f, args) => listed (f :: List.map (argument puts) args)
          | Meta (m, []) => m
          | Meta (m, args) => listed (m :: List.map (go puts) args)
          | Par (m, args) => go puts (Meta (m, args))
      and named puts xs b =
        let val around = List.mapPartial (fn n => case List.find (fn (y, _) => y = n) puts of SOME (_, y) => SOME y
                                                    | NONE => if List.exists (fn x => x = n) xs then NONE else SOME n) (names b)
        in List.rev (List.foldl (fn (x, ys) => apart (ys @ around) x :: ys) [] xs) end
      and argument puts ([], u) = go puts u
        | argument puts (xs, u) =
            let val ys = named puts xs u
            in "(" ^ String.concat (List.map (fn y => y ^ ". ") ys) ^ go (ListPair.zip (xs, ys) @ puts) u ^ ")" end
    in go [] t end

  (* the premise variables of a declaration, which `rigid` made to stand for themselves *)
  fun flexible (t : Tm) : Tm =
    case t of
        Var _ => t
      | Sym (f, args) => Sym (f, List.map (fn (xs, u) => (xs, flexible u)) args)
      | Meta (m, args) => Meta (m, List.map flexible args)
      | Par (m, args) => Meta (m, List.map flexible args)

  (* The block with a complete proof; ObtError if something cannot be found. A block that leaves nothing out stays as it is. *)
  fun fill (theory : Theory) (block : Block) : Block =
    let
      fun inFull what t =
        if leavesOut theory t then raise ObtError (what ^ " leaves out an argument in " ^ show t ^ ": only a proof may do so") else ()
      fun proof name premises st pr =
        (List.app (fn { params, ty, ... } : Premise => (List.app (inFull "the parameter" o #2) params; inFull "the parameter" ty)) premises;
         inFull "the statement" st;
         if leavesOut theory pr then
           flexible (complete theory
             { vars = [], pars = List.foldl (fn ({ name, params, ty }, ps) =>
                 { name = name, params = List.map (fn (x, a) => (x, rigid a)) params, ty = rigid ty } :: ps) [] premises }
             (rigid pr) (rigid st))
         else pr)
    in
      case block of
          TheoremBlock (n, st, pr) => TheoremBlock (n, st, proof n [] st pr)
        | SchemaBlock (n, ps, st, pr) => SchemaBlock (n, ps, st, proof n ps st pr)
        | AbbrevBlock ("abbrevPrf", n, ps, SOME st, pr) => AbbrevBlock ("abbrevPrf", n, ps, SOME st, proof n ps st pr)
        | AbbrevBlock (_, _, _, _, body) => (inFull "the definition" body; block)
        | AxiomBlock (_, _, st) => (inFull "the axiom" st; block)
        | _ => block
    end
end;
