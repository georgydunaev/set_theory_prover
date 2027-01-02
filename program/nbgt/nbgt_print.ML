(* program/nbgt/nbgt_print.ML: terms and formulas of NBGT as text, with the abbreviations folded back.
   Load after nbgt_pedestal.ML, shared/libs/unicodedefs.ML, notation.ML and marked_names.ML. Untrusted: display only.
   In the Unicode notation a name like \Gamma_{12} is marked (marked_names.ML); the ASCII notation keeps the name.
   Design and axiom choices: nbgt_pedestal.ML.dev.md. *)

structure NBGTPrint =
struct
  local open NBGTLanguage in
    (* match pattern formula d binds: the parameters (free names of the pattern) that make the
       pattern equal to the formula. d counts the binders passed; a parameter cannot stand for
       a term with a variable bound inside the pattern. *)
    fun outside d t =
      case t of
        Bound i => if i < d then NONE else SOME (Bound (i - d))
      | Free _ => SOME t
      | App (g, ts) =>
          let val us = List.mapPartial (outside d) ts
          in if List.length us = List.length ts then SOME (App (g, us)) else NONE end
    fun match_term d (s, t) NONE = NONE
      | match_term d (Bound i, t) (SOME binds) = if t = Bound i then SOME binds else NONE
      | match_term d (App (f, ps), App (g, ts)) binds =
          if f = g andalso List.length ps = List.length ts
          then ListPair.foldl (fn (p, t, b) => match_term d (p, t) b) binds (ps, ts) else NONE
      | match_term d (App _, _) _ = NONE
      | match_term d (Free x, t) (SOME binds) =
          case (outside d t, List.find (fn (y, _) => y = x) binds) of
            (NONE, _) => NONE
          | (SOME u, NONE) => SOME ((x, u) :: binds)
          | (SOME u, SOME (_, w)) => if u = w then SOME binds else NONE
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

    type signs =
      {pair : string * string -> string, inter : string, compl : string -> string,
       times : string, union : string -> string, power : string -> string, omega : string,
       choice : string -> string, empty : string, bot : string, impl : string, iff : string,
       and_ : string, or_ : string, neg : string, neq : string option, notin : string option, in_ : string, forall : string, exists : string,
       derives : string, name : string -> string}

    val unicode_signs : signs =
      {pair = fn (a, b) => s_l_math_angle ^ a ^ ", " ^ b ^ s_r_math_angle,
       inter = s_bin_inter, compl = fn a => s_complement ^ a, times = s_times,
       union = fn a => s_union ^ a, power = fn a => s_pow ^ a, omega = s_omega,
       choice = fn a => s_eps_set ^ "(" ^ a ^ ")", empty = s_empty_set,
       bot = s_bot, impl = s_impl, iff = s_iff, and_ = s_and, or_ = s_or, neg = s_neg, neq = SOME s_neq, notin = SOME g_not_an_element_of,
       in_ = s_in, forall = g_for_all, exists = s_exis, derives = s_derives, name = MarkedNames.mark}

    (* ASCII notation of NOTATION.txt for NBGT.nbgt (#8482): opairK for Kuratowski pairs,
       n+ for binary intersection, Union/Power/EmptySet/omega, compl/choice as function calls. *)
    val ascii_signs : signs =
      {pair = fn (a, b) => "opairK(" ^ a ^ ", " ^ b ^ ")",
       inter = "n+", compl = fn a => "compl(" ^ a ^ ")", times = "*",
       union = fn a => "Union(" ^ a ^ ")", power = fn a => "Power(" ^ a ^ ")", omega = "omega",
       choice = fn a => "choice(" ^ a ^ ")", empty = "EmptySet",
       bot = "Bot", impl = "-->", iff = "<-->", and_ = "/\\", or_ = "\\/", neg = "~", neq = NONE, notin = NONE,
       in_ = "in", forall = "forall ", exists = "exists ", derives = "|-", name = fn x => x}

    (* a function symbol or term abbreviation applied to arguments already shown *)
    fun application_with (sg : signs) name args =
      case (name, args) of
        ("upair", [a, b]) => "{" ^ a ^ ", " ^ b ^ "}"
      | ("singleton", [a]) => "{" ^ a ^ "}"
      | ("pair", [a, b]) => #pair sg (a, b)
      | ("mem_rel", []) => "E"
      | ("inter", [a, b]) => "(" ^ a ^ " " ^ #inter sg ^ " " ^ b ^ ")"
      | ("compl", [a]) => #compl sg a
      | ("cross_v", [a]) => "(" ^ a ^ " " ^ #times sg ^ " V)"
      | ("image", [f, a]) => f ^ "[" ^ a ^ "]"
      | ("union", [a]) => #union sg a
      | ("power", [a]) => #power sg a
      | ("omega", []) => #omega sg
      | ("choice", [a]) => #choice sg a
      | ("universe", [a]) => "U(" ^ a ^ ")"
      | ("empty_class", []) => #empty sg
      | ("universal_class", []) => "V"
      | _ => name ^ (if List.null args then "" else "(" ^ String.concatWith ", " args ^ ")")

    (* a term, with the term abbreviations tabbrs folded back; env names the bound variables *)
    fun term_with_signs (sg : signs) (tabbrs : term_abbreviation list) env t =
      let
        fun args binds params = List.map (fn x =>
          case List.find (fn (y, _) => y = x) binds of
            SOME (_, u) => term_with_signs sg tabbrs env u | NONE => "?") params
        fun fold [] = NONE
          | fold ({name, params, body} :: rest) =
              (case match_term 0 (body, t) (SOME []) of
                 SOME binds => SOME (application_with sg name (args binds params))
               | NONE => fold rest)
      in
        case (fold (List.rev tabbrs), t) of
          (SOME s, _) => s
        | (NONE, Bound i) => List.nth (env, i)
        | (NONE, Free x) => #name sg x
        | (NONE, App (g, ts)) => application_with sg g (List.map (term_with_signs sg tabbrs env) ts)
      end

    fun fold_with_signs (sg : signs) (abbrs : abbreviation list) whole =
      let
        val latest_first = List.rev abbrs
        val term = term_with_signs sg term_abbreviations
        fun folded env p [] = NONE
          | folded env p ({name, params, body} :: rest) =
              (case match 0 (body, p) (SOME []) of
                 NONE => folded env p rest
               | SOME binds =>
                   SOME (name ^ "(" ^ String.concatWith ", " (List.map (fn x =>
                     case List.find (fn (y, _) => y = x) binds of
                       SOME (_, t) => term env t | NONE => "?") params) ^ ")"))
        fun binary env sign a b = "(" ^ operand env a ^ " " ^ sign ^ " " ^ operand env b ^ ")"
        (* a relation inside a connective stands in parentheses, as in the outlines of MKTD1A, MKTD2 and MKTD3 (operator, 2026-12-26) *)
        and operand env p =
          case (folded env p latest_first, p) of
            (NONE, In _) => "(" ^ plain env p ^ ")"
          | (NONE, Eq _) => "(" ^ plain env p ^ ")"
          | (NONE, Imp (Eq _, Bot)) => if Option.isSome (#neq sg) then "(" ^ plain env p ^ ")" else plain env p
          | (NONE, Imp (In _, Bot)) => if Option.isSome (#notin sg) then "(" ^ plain env p ^ ")" else plain env p
          | _ => show env p
        and quantified env sign a =
              let val x = binder_name whole (List.length env)
              in sign ^ x ^ ". " ^ scope (x :: env) a end
        (* without the outer parentheses of a quantified formula *)
        and scope env p =
          case (folded env p latest_first, p) of
            (NONE, All a) => quantified env (#forall sg) a
          | (NONE, Imp (All (Imp (a, Bot)), Bot)) => quantified env (#exists sg) a
          | _ => show env p
        and plain env p =
          case p of
            Bot => #bot sg
          | In (s, t) => term env s ^ " " ^ #in_ sg ^ " " ^ term env t
          | Eq (s, t) => term env s ^ " = " ^ term env t
          | All _ => "(" ^ scope env p ^ ")"
          | Imp (Imp (a, Imp (b, Bot)), Bot) =>
              (case (a, b) of
                 (Imp (c, d), Imp (e, f)) =>
                   if c = f andalso d = e then binary env (#iff sg) c d else binary env (#and_ sg) a b
               | _ => binary env (#and_ sg) a b)
          | Imp (All (Imp (a, Bot)), Bot) => "(" ^ scope env p ^ ")"
          | Imp (In _, Bot) => negated env p
          | Imp (Eq _, Bot) => negated env p
          | Imp (a as Imp (Eq _, Bot), Bot) => #neg sg ^ operand env a
          | Imp (a as Imp (In _, Bot), Bot) => #neg sg ^ operand env a
          | Imp (a, Bot) => #neg sg ^ show env a
          | Imp (Imp (a, Bot), b) =>
              (* (not a) --> b is "a or b", unless "not a" itself has a shorter reading *)
              if is_negation env (Imp (a, Bot)) then binary env (#or_ sg) a b
              else binary env (#impl sg) (Imp (a, Bot)) b
          | Imp (a, b) => binary env (#impl sg) a b
        and negated env (Imp (a, _)) =
              (case (a, #neq sg, #notin sg) of
                 (Eq (s, t), SOME sign, _) => term env s ^ " " ^ sign ^ " " ^ term env t
               | (In (s, t), _, SOME sign) => term env s ^ " " ^ sign ^ " " ^ term env t
               | _ => #neg sg ^ "(" ^ plain env a ^ ")")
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

    val application = application_with unicode_signs
    val term_with = term_with_signs unicode_signs
    val fold_with = fold_with_signs unicode_signs
    val formula = fold_with abbreviations
    fun show_term t = term_with term_abbreviations [] t
    val ascii_formula = fold_with_signs ascii_signs abbreviations
    fun ascii_term t = term_with_signs ascii_signs term_abbreviations [] t

    (* an abbreviation, with its body written by means of the earlier ones: (left, right) side *)
    fun term_definitions_with sg =
      let
        fun go earlier [] = []
          | go earlier ((a : term_abbreviation) :: rest) =
              (application_with sg (#name a) (List.map (#name (sg : signs)) (#params a)), term_with_signs sg earlier [] (#body a)) ::
              go (earlier @ [a]) rest
      in go [] term_abbreviations end
    fun definitions_with sg =
      let
        fun go earlier [] = []
          | go earlier ((a : abbreviation) :: rest) =
              (#name a ^ "(" ^ String.concatWith ", " (List.map (#name (sg : signs)) (#params a)) ^ ")",
               fold_with_signs sg earlier (#body a)) :: go (earlier @ [a]) rest
      in go [] abbreviations end
    val term_definitions = term_definitions_with unicode_signs
    val definitions = definitions_with unicode_signs
    val ascii_term_definitions = term_definitions_with ascii_signs
    val ascii_definitions = definitions_with ascii_signs

    fun theorem th = s_derives ^ " " ^ formula (NBGTPedestal.concl th)
    (* a derived sequent H |- p *)
    fun sequent s =
      let val h = NBGTDeduction.hyps s
      in String.concatWith ", " (List.map formula h) ^ (if List.null h then "" else " ") ^
         s_derives ^ " " ^ formula (NBGTDeduction.concl s) end

    (* [WHY] A Hilbert proof DAG as numbered, deduplicated steps s1, s2, ..., qed sn (#8482):
       each line names one NBGTPedestal constructor and its formula/term arguments in ASCII.
       [WHY] The proof of a theorem in named is not written again where it is used: a step cites the theorem. With the proofs
       written out each time, the file of 36 theorems had 16 MB. *)
    fun proof_lines (named : (string * NBGTProof.proof) list) (root : NBGTProof.proof) : string list =
      let
        open NBGTProof
        val by_id : (int * string) list ref = ref []
        val by_rhs : (string * string) list ref = ref []
        val lines : string list ref = ref []
        val count = ref 0
        fun fm p = "(" ^ ascii_formula p ^ ")"
        fun tm t = "(" ^ ascii_term t ^ ")"
        fun visit pr =
          case List.find (fn (i, _) => i = id_of pr) (!by_id) of
            SOME (_, name) => name
          | NONE =>
              let
                val rhs =
                  case List.find (fn (_, other) => id_of other = id_of pr andalso id_of pr <> id_of root) named of
                    SOME (n, _) => "theorem " ^ n
                  | NONE =>
                  case step_of pr of
                    Axiom n => "axiom " ^ n
                  | Weakening (p, q) => "weakening " ^ fm p ^ " " ^ fm q
                  | Frege (p, q, r) => "frege " ^ fm p ^ " " ^ fm q ^ " " ^ fm r
                  | DoubleNeg p => "double_negation " ^ fm p
                  | Inst (x, p, t) => "instantiation " ^ x ^ " " ^ fm p ^ " " ^ tm t
                  | QuantImp (x, p, q) => "quantified_implication " ^ x ^ " " ^ fm p ^ " " ^ fm q
                  | Refl t => "refl " ^ tm t
                  | Leibniz (x, p, a, b) => "leibniz " ^ x ^ " " ^ fm p ^ " " ^ tm a ^ " " ^ tm b
                  | Mp (a, b) =>
                      let val sa = visit a val sb = visit b in "mp " ^ sa ^ " " ^ sb end
                  | Gen (x, a) => "gen " ^ x ^ " " ^ visit a
                val name =
                  case List.find (fn (r, _) => r = rhs) (!by_rhs) of
                    SOME (_, existing) => existing
                  | NONE =>
                      let val n = "s" ^ Int.toString (!count + 1) in
                        count := !count + 1;
                        by_rhs := (rhs, n) :: !by_rhs;
                        lines := ("  " ^ n ^ " = " ^ rhs ^ ";") :: !lines;
                        n
                      end
              in
                by_id := (id_of pr, name) :: !by_id;
                name
              end
        val last = visit root
      in
        List.rev (("  qed " ^ last ^ ";") :: !lines)
      end

    fun source_file (proofs : (string * NBGTProof.proof) list) : string =
      let
        val tdefs = List.map (fn (l, r) => "abbrevTerm " ^ l ^ " := " ^ r ^ ";") ascii_term_definitions
        val fdefs = List.map (fn (l, r) => "abbrev " ^ l ^ " := " ^ r ^ ";") ascii_definitions
        val axms = List.map (fn (n, a) => "axiom " ^ n ^ " : " ^ ascii_formula a ^ ";") axioms
        fun thm_block (n, pr) =
          ["theorem " ^ n ^ " : " ^ ascii_formula (NBGTProof.concl pr), "proof"] @
          proof_lines proofs pr @ ["end;", ""]
        val text = String.concatWith "\n"
          (["theory NBGT;",
            "# NBGT: NBG class theory with Tarski's axiom (generated from program/nbgt/).",
            "# Abbreviations, axioms and theorems in the ASCII notation of NOTATION.txt;",
            "# each proof is a sequence of named Hilbert steps of NBGTPedestal; a step may cite a theorem above.",
            "",
            "section \"Abbreviations\";"] @ tdefs @ fdefs @
           ["",
            "section \"Axioms of NBG with Tarski's axiom\";"] @ axms @
           ["",
            "section \"Theorems\";"] @ List.concat (List.map thm_block proofs))
        val () = if List.all (fn c => Char.ord c < 128) (String.explode text) then ()
                 else raise Fail "NBGT.nbgt: non-ASCII character in generated source"
      in text end
  end
end;
