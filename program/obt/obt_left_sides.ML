(**
  set_theory_prover/program/obt/obt_left_sides.ML
  Left sides that a program cannot decide: the computation rules that the type checker of theory files applies by
  something that no value shows. After obt_type_checker.ML, obt_files.ML, obt_warnings.ML and obt_extract.ML.

  [WHY] The program that obt_extract.ML writes looks at the form of the arguments and at nothing else, and the type
  checker looks at the premises too. Where the two differ, the program would give another value than the file proves, so
  `./obelisk extract`, `run` and `compile -o` refuse the file. Method: obt_extract.ML.dev.md.
**)

structure ObtLeftSides =
struct
  open ObtTypeChecker

  type Problem = { function : string, problem : string }

  (* What is known about the premise variables: what stands for them, and the types of all of them. *)
  type State = Solution * Premise list

  (* t and u become the same term. A state without the equation if it is not certain that this is impossible.
     [WHY] More states are more general terms: then a rule can be refused without need, and none is missed. *)
  fun equate (th : Theory) (t : Tm, u : Tm) ((sol, types) : State) : State list =
    case ObtWarnings.unify [] (t, u) sol of
        SOME sol' => [(sol', types)]
      | NONE => if differ th (ObtWarnings.resolve sol t, ObtWarnings.resolve sol u) andalso null (#inclusions th) then [] else [(sol, types)]

  (* The most general types that a pattern (f p ...) can have by the typing rules of f, and what they say about the
     premises in it. One result for each choice of typing rules, since a symbol such as fn may have several. *)
  fun typed (th : Theory) (pattern : Tm) (state : State) : (Tm * State) list =
    case pattern of
        Sym (f, args) =>
          let
            fun by rule =
              let
                val { premises, subject, ty, ... } = ObtWarnings.apart rule
                val places = case subject of Sym (_, places) => places | _ => []
                fun place (((_, Meta (m, _)), (xs, p)), (sol, types) : State) : State list =
                      let
                        val { params, ty = a, ... } = valOf (List.find (fn q : Premise => #name q = m) premises)
                        val state = ((m, (xs, p)) :: sol, types)
                      in
                        case (xs, p) of
                            ([], Sym _) => List.concat (List.map (fn (b, st) => equate th (b, a) st) (typed th p state))
                          | (_, Meta (q, _)) =>
                              (case List.find (fn r : Premise => #name r = q) types of
                                   NONE => [(#1 state, { name = q, params = params, ty = a } :: types)]
                                 | SOME { ty = b, ... } => if null xs then equate th (b, a) state else [state])
                          | _ => [state]
                      end
                  | place (_, state) = [state]
                val states = List.foldl (fn (x, sts) => List.concat (List.map (fn st => place (x, st)) sts))
                                        [(#1 state, premises @ #2 state)] (ListPair.zip (places, args))
              in List.map (fn st => (ty, st)) states end
            fun fits ({ subject = Sym (g, places), ... } : Rule) = f = g andalso length places = length args andalso ObtWarnings.free places
              | fits _ = false
          in List.concat (List.map by (List.filter fits (#typings th))) end
      | _ => []

  (* What the types of the terms say that stand for premises: with (ap_type X A d) for E : (Id U A0 A1), what A0 and A1 are. *)
  fun refined (th : Theory) (state as (_, types) : State) : State list =
    let
      fun one ({ name, params = [], ty } : Premise, st as (sol, _) : State) =
            (case ObtWarnings.resolve sol (Meta (name, [])) of
                 t as Sym _ => (case typed th t st of
                                    [] => [st]
                                  | found => List.concat (List.map (fn (b, st') => equate th (b, ty) st') found))
               | _ => [st])
        | one (_, st) = [st]
    in List.foldl (fn (p, sts) => List.concat (List.map (fn st => one (p, st)) sts)) [state] types end

  (* t and u, with what is known about their premises, are equal for the type checker. *)
  fun agree (th : Theory) (t : Tm, u : Tm) ((sol, types) : State) : bool =
    let
      val sol = ObtWarnings.sameTypes types sol
      val put = rigid o ObtWarnings.resolve sol
      val pars = List.mapPartial (fn { name, params, ty } : Premise =>
                   if ObtWarnings.solved sol name then NONE
                   else SOME { name = name, params = List.map (fn (x, a) => (x, put a)) params, ty = put ty }) types
      val _ = (steps := 0; memory := [])
      val (ctx, t, u) = ({ vars = [], pars = pars } : Context, put t, put u)
    in
      (* [WHY] One step from a left side gives its right side as it stands. `equal` computes the right side too before it compares, and a
         closed term in it, such as a table, can take more steps than its limit. *)
      ((case reduce th ctx t of SOME t' => same t' u | NONE => false) handle ObtError _ => false)
      orelse (steps := 0; equal th ctx t u handle ObtError _ => false)
    end

  (* On every term with the form of the left side, the type checker computes what the rule says: the program does.
     [WHY] The most general of these terms stands for all of them, and the type checker itself computes it, premises
     included. Another rule may compute it too: the function of Forall and that of Pi are both applied by substitution. *)
  fun forEveryType (th : Theory) (rule : Rule) : bool =
    let
      val { subject, other, ... } = ObtWarnings.apart rule
      val holds = agree th (subject, valOf other)
      val found = typed th subject ([], [])
    in not (null found) andalso List.all (fn (_, st) => holds st orelse List.all holds (refined th st)) found end

  (* The arguments of t at any depth below symbols, each with the term that has another argument in its place. *)
  fun inner (t : Tm) : (Tm * (Tm -> Tm)) list =
    case t of
        Sym (f, args) =>
          let
            fun go (_, []) = []
              | go (before', (arg as (xs, u)) :: rest) =
                  let fun back v = Sym (f, List.revAppend (before', (xs, v) :: rest))
                  in (if null xs then (u, back) :: List.map (fn (v, b) => (v, back o b)) (inner u) else []) @ go (arg :: before', rest) end
          in go ([], args) end
      | _ => []

  (* A rule computes an argument that the left side looks at, and what comes out of the left side is then another value.
     [WHY] The type checker uses the rule first, and the program computes the argument first. *)
  fun disturbed (th : Theory) (rule : Rule) : Tm option =
    let
      val { premises, subject, other, ... } = ObtWarnings.apart rule
      fun by (t as Sym (f, _), back) (rule' : Rule) =
            if about rule' <> f then NONE
            else
              let val r' = ObtWarnings.apart rule'
                  fun state sol = (sol, premises @ #premises r')
              in
                case ObtWarnings.unify [] (t, #subject r') [] of
                    SOME sol =>
                      if agree th (t, valOf (#other r')) (state sol) andalso agree th (subject, valOf other) (state sol)
                         andalso not (agree th (valOf other, back (valOf (#other r'))) (state sol))
                      then SOME (ObtWarnings.resolve sol subject) else NONE
                  | NONE => NONE
              end
        | by _ _ = NONE
      fun first [] = NONE
        | first (x :: rest) = (case List.mapPartial (by x) (#equations th) of t :: _ => SOME t | [] => first rest)
    in first (inner subject) end

  fun isPattern (rule : Rule) = (ignore (ObtExtract.clause (fn _ => NONE) "" rule); true) handle ObtExtract.ExtractError _ => false

  (* the problems of the definitions that the symbols `entries` need, of all definitions if there are none *)
  fun problems (entries : string list) (blocks : Block list) : Problem list =
    let
      val all = ObtExtract.definitions blocks
      val defs = if null entries then all else ObtExtract.needed entries all
      val th = #1 (checkFrom empty (List.map ObtFiles.withoutProof blocks))
      fun look (f, ObtExtract.Rules rules) =
            List.mapPartial (fn r =>
              let val { subject, ... } = r
              in
                (* the extractor itself refuses a left side that is no pattern *)
                if not (isPattern r) then NONE
                else if not (forEveryType th r) then
                  SOME { function = f, problem = "the rule for " ^ show subject ^ " is not for every type, and its left side does not show for which" }
                else
                  Option.map (fn t => { function = f, problem = "an argument of " ^ hd (ObtWarnings.shown [t]) ^ " computes, and the rule for " ^ show subject
                                                                ^ " gives another value than the rules for the result" }) (disturbed th r)
              end) rules
        | look _ = []
    in List.concat (List.map look defs) end
end
