(* program/nbgt/nbgt_print.ML: formulas of NBGT as text, with the abbreviations folded back.
   Load after nbgt_kernel.ML, libs/unicodedefs.ML and libs/notation.ML. Untrusted: display only.
   FROZEN: see nbgt_kernel.ML.dev.md before changing anything. *)

structure NBGTPrint =
struct
  local open NBGTLanguage in
    (* match pattern formula d binds: the parameters (free names of the pattern) that make the
       pattern equal to the formula. d counts the binders passed; a parameter cannot stand for
       a variable bound inside the pattern. *)
    fun match_term d (s, t) NONE = NONE
      | match_term d (Bound i, t) (SOME binds) = if t = Bound i then SOME binds else NONE
      | match_term d (Free x, t) (SOME binds) =
          let val outside = case t of Bound i => if i < d then NONE else SOME (Bound (i - d))
                                    | Free y => SOME (Free y)
          in case (outside, List.find (fn (y, _) => y = x) binds) of
               (NONE, _) => NONE
             | (SOME u, NONE) => SOME ((x, u) :: binds)
             | (SOME u, SOME (_, v)) => if u = v then SOME binds else NONE
          end
    fun match d (p, q) binds =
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

    fun fold_with (abbrs : abbreviation list) whole =
      let
        val latest_first = List.rev abbrs
        fun term env t = case t of Bound i => List.nth (env, i) | Free x => x
        fun folded env p [] = NONE
          | folded env p ({name, params, body} :: rest) =
              (case match 0 (body, p) (SOME []) of
                 NONE => folded env p rest
               | SOME binds =>
                   SOME (name ^ "(" ^ String.concatWith ", " (List.map (fn x =>
                     case List.find (fn (y, _) => y = x) binds of
                       SOME (_, t) => term env t | NONE => "?") params) ^ ")"))
        fun binary env sign a b = "(" ^ show env a ^ " " ^ sign ^ " " ^ show env b ^ ")"
        and quantified env sign a =
              let val x = binder_name whole (List.length env)
              in sign ^ x ^ ". " ^ scope (x :: env) a end
        (* without the outer parentheses of a quantified formula *)
        and scope env p =
          case (folded env p latest_first, p) of
            (NONE, All a) => quantified env g_for_all a
          | (NONE, Imp (All (Imp (a, Bot)), Bot)) => quantified env s_exis a
          | _ => show env p
        and plain env p =
          case p of
            Bot => s_bot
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
          | Imp (a, Bot) => s_neg ^ show env a
          | Imp (Imp (a, Bot), b) =>
              (* (not a) --> b is "a or b", unless "not a" itself has a shorter reading *)
              if is_negation env (Imp (a, Bot)) then binary env s_or a b
              else binary env s_impl (Imp (a, Bot)) b
          | Imp (a, b) => binary env s_impl a b
        and negated env (Imp (a, _)) = s_neg ^ "(" ^ plain env a ^ ")"
          | negated env p = show env p
        and is_negation env p =
          not (Option.isSome (folded env p latest_first)) andalso
          (case p of
             Imp (Imp (_, Imp (_, Bot)), _) => false
           | Imp (All (Imp (_, Bot)), _) => false
           | _ => true)
        and show env p =
          case folded env p latest_first of SOME s => s | NONE => plain env p
      in scope [] whole end

    val formula = fold_with abbreviations
    (* an abbreviation, with its body written by means of the earlier ones: (left, right) side *)
    val definitions =
      let
        fun go earlier [] = []
          | go earlier ((a : abbreviation) :: rest) =
              (#name a ^ "(" ^ String.concatWith ", " (#params a) ^ ")",
               fold_with earlier (#body a)) :: go (earlier @ [a]) rest
      in go [] abbreviations end
    fun theorem th = s_derives ^ " " ^ formula (NBGTKernel.concl th)
    (* a derived sequent H |- p *)
    fun sequent s =
      let val h = NBGTDeduction.hyps s
      in String.concatWith ", " (List.map formula h) ^ (if List.null h then "" else " ") ^
         s_derives ^ " " ^ formula (NBGTDeduction.concl s) end
  end
end;
