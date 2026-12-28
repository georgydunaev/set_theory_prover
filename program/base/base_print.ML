(* program/base/base_print.ML: terms and formulas of BASE as text, with the abbreviations folded back.
   Load after base_pedestal.ML, shared/libs/unicodedefs.ML, notation.ML and marked_names.ML. Untrusted: display only.
   A name like \Gamma_{12} is marked (marked_names.ML).
   Design and axiom choices: base_pedestal.ML.dev.md. *)

structure BasePrint =
struct
  local open BaseLanguage in
    (* match pattern formula d binds: the parameters (free names of the pattern) that make the
       pattern equal to the formula. d counts the binders passed; a parameter cannot stand for
       a term with a variable bound inside the pattern. *)
    fun outside d t =
      if all_term (fn k => fn Bound i => i < k orelse i >= k + d | _ => true) 0 t
      then SOME (map_term (fn k => fn Bound i => if i < k then Bound i else Bound (i - d) | s => s) 0 t)
      else NONE
    fun match_term _ _ NONE = NONE
      | match_term d (p, t) (SOME binds) =
          case (p, t) of
            (Bound i, _) => if t = Bound i then SOME binds else NONE
          | (App (f, ps), App (g, ts)) =>
              if f = g andalso List.length ps = List.length ts
              then ListPair.foldl (fn (p, t, b) => match_term d (p, t) b) (SOME binds) (ps, ts) else NONE
          | (Abs a, Abs b) => match (d + 1) (a, b) (SOME binds)
          | (Free x, _) =>
              (case (outside d t, List.find (fn (y, _) => y = x) binds) of
                 (NONE, _) => NONE
               | (SOME u, NONE) => SOME ((x, u) :: binds)
               | (SOME u, SOME (_, w)) => if u = w then SOME binds else NONE)
          | _ => NONE
    and match d (p, q) binds =
      case (p, q) of
        (Bot, Bot) => binds
      | (In (a, b), In (s, t)) => match_term d (b, t) (match_term d (a, s) binds)
      | (Eq (a, b), Eq (s, t)) => match_term d (b, t) (match_term d (a, s) binds)
      | (Imp (a, b), Imp (s, t)) => match d (b, t) (match d (a, s) binds)
      | (All a, All b) => match (d + 1) (a, b) binds
      | _ => NONE

    (* the name of the binder at depth n, not a free name of the formula *)
    fun binder_name p n =
      let
        val letters = ["x", "y", "z", "u", "v", "w", "s", "t"]
        fun name i = if i < 8 then List.nth (letters, i) else "x" ^ Int.toString (i - 7)
        fun pick i k = if occurs (name i) p then pick (i + 1) k
                       else if k = 0 then name i else pick (i + 1) (k - 1)
      in pick 0 n end

    (* a function symbol or term abbreviation applied to arguments already shown *)
    fun application name args =
      case (name, args) of
        ("upair", [a, b]) => "{" ^ a ^ ", " ^ b ^ "}"
      | ("singleton", [a]) => "{" ^ a ^ "}"
      | ("pair", [a, b]) => s_l_math_angle ^ a ^ ", " ^ b ^ s_r_math_angle
      | ("image", [f, a]) => f ^ "[" ^ a ^ "]"
      | ("union", [a]) => s_union ^ a
      | ("power", [a]) => s_pow ^ a
      | ("omega", []) => s_omega
      | ("choice", [a]) => s_eps_set ^ "(" ^ a ^ ")"
      | ("empty_class", []) => s_empty_set
      | ("universal_class", []) => "V"
      | _ => name ^ (if List.null args then "" else "(" ^ String.concatWith ", " args ^ ")")

    (* (show a term, show a formula), with the abbreviations tabbrs and abbrs folded back, the
       latest first; whole is the formula whose free names the binders avoid *)
    fun printer (tabbrs : term_abbreviation list) (abbrs : abbreviation list) whole =
      let
        fun first f [] = NONE
          | first f (a :: rest) = (case f a of NONE => first f rest | found => found)
        fun args env binds params = List.map (fn x =>
          case List.find (fn (y, _) => y = x) binds of SOME (_, u) => term env u | NONE => "?") params
        (* env names the bound variables *)
        and term env t =
          case (first (fn {name, params, body} =>
                  Option.map (fn binds => application name (args env binds params))
                             (match_term 0 (body, t) (SOME []))) (List.rev tabbrs), t) of
            (SOME s, _) => s
          | (NONE, Bound i) => List.nth (env, i)
          | (NONE, Free x) => MarkedNames.mark x
          | (NONE, App (g, ts)) => application g (List.map (term env) ts)
          | (NONE, Abs p) =>
              let val x = binder_name whole (List.length env)
              in "{" ^ x ^ " | " ^ scope (x :: env) p ^ "}" end
        and folded env p =
          first (fn {name, params, body} =>
            Option.map (fn binds => name ^ "(" ^ String.concatWith ", " (args env binds params) ^ ")")
                       (match 0 (body, p) (SOME []))) (List.rev abbrs)
        and binary env sign a b = "(" ^ operand env a ^ " " ^ sign ^ " " ^ operand env b ^ ")"
        (* a relation inside a connective stands in parentheses, as in the outlines of MKTD1A, MKTD2 and MKTD3 (operator, 2026-12-26) *)
        and operand env p =
          case (folded env p, p) of
            (NONE, In _) => "(" ^ plain env p ^ ")"
          | (NONE, Eq _) => "(" ^ plain env p ^ ")"
          | (NONE, Imp (Eq _, Bot)) => "(" ^ plain env p ^ ")"
          | (NONE, Imp (In _, Bot)) => "(" ^ plain env p ^ ")"
          | _ => show env p
        and quantified env sign a =
              let val x = binder_name whole (List.length env)
              in sign ^ x ^ ". " ^ scope (x :: env) a end
        (* without the outer parentheses of a quantified formula *)
        and scope env p =
          case (folded env p, p) of
            (NONE, All a) => quantified env g_for_all a
          | (NONE, Imp (All (Imp (a, Bot)), Bot)) => quantified env s_exis a
          | _ => show env p
        and plain env p =
          case p of
            Bot => s_bot
          | Meta (m, ts) =>
              MarkedNames.mark m ^ (if List.null ts then "" else "(" ^ String.concatWith ", " (List.map (term env) ts) ^ ")")
          | In (s, t) => term env s ^ " " ^ s_in ^ " " ^ term env t
          | Eq (s, t) => term env s ^ " = " ^ term env t
          | All _ => "(" ^ scope env p ^ ")"
          | Imp (Imp (a, Imp (b, Bot)), Bot) =>
              (case (a, b) of
                 (Imp (c, d), Imp (e, f)) =>
                   if c = f andalso d = e then binary env s_iff c d else binary env s_and a b
               | _ => binary env s_and a b)
          | Imp (All (Imp (a, Bot)), Bot) => "(" ^ scope env p ^ ")"
          | Imp (In _, Bot) => negated env p
          | Imp (Eq _, Bot) => negated env p
          | Imp (a as Imp (Eq _, Bot), Bot) => s_neg ^ operand env a
          | Imp (a as Imp (In _, Bot), Bot) => s_neg ^ operand env a
          | Imp (a, Bot) => s_neg ^ show env a
          | Imp (Imp (Imp (a, Bot), Bot), b) => binary env s_impl (neg (neg a)) b
          | Imp (Imp (a, Bot), b) =>
              (* (not a) --> b is "a or b", unless "not a" itself has a shorter reading *)
              if is_negation env (Imp (a, Bot)) then binary env s_or a b
              else binary env s_impl (Imp (a, Bot)) b
          | Imp (a, b) => binary env s_impl a b
        and negated env (Imp (Eq (s, t), _)) = term env s ^ " " ^ s_neq ^ " " ^ term env t
          | negated env (Imp (In (s, t), _)) = term env s ^ " " ^ g_not_an_element_of ^ " " ^ term env t
          | negated env (Imp (a, _)) = s_neg ^ "(" ^ plain env a ^ ")"
          | negated env p = show env p
        and is_negation env p =
          not (Option.isSome (folded env p)) andalso
          (case p of
             Imp (Imp (_, Imp (_, Bot)), _) => false
           | Imp (All (Imp (_, Bot)), _) => false
           | _ => true)
        and show env p =
          case folded env p of SOME s => s | NONE => plain env p
      in (term [], scope []) end

    fun formula p = #2 (printer term_abbreviations abbreviations p) p
    fun show_term t = #1 (printer term_abbreviations abbreviations (Eq (t, t))) t
    (* the sides (left, right) of each abbreviation; the right side uses only earlier ones of its
       kind, and all those of the other kind *)
    fun definitions_with left right =
      let fun go _ [] = []
            | go earlier (a :: rest) = (left a, right earlier a) :: go (earlier @ [a]) rest
      in go [] end
    fun term_definitions_of tabbrs abbrs = definitions_with
      (fn (a : term_abbreviation) => application (#name a) (List.map MarkedNames.mark (#params a)))
      (fn earlier => fn a => #1 (printer earlier abbrs (Eq (#body a, #body a))) (#body a)) tabbrs
    fun definitions_of tabbrs abbrs = definitions_with
      (fn (a : abbreviation) => #name a ^ "(" ^ String.concatWith ", " (List.map MarkedNames.mark (#params a)) ^ ")")
      (fn earlier => fn a => #2 (printer tabbrs earlier (#body a)) (#body a)) abbrs
    fun theorem_with tabbrs abbrs th =
      let val p = BasePedestal.concl th in s_derives ^ " " ^ #2 (printer tabbrs abbrs p) p end
    val theorem = theorem_with term_abbreviations abbreviations
    (* a derived sequent H |- p *)
    fun sequent s =
      let val h = BaseDeduction.hyps s
      in String.concatWith ", " (List.map formula h) ^ (if List.null h then "" else " ") ^
         s_derives ^ " " ^ formula (BaseDeduction.concl s) end
  end
end;
