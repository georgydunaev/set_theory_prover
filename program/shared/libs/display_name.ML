(**
  program/shared/libs/display_name.ML
  Names of variables that are written like LaTeX, and how a reader sees them (#8606; decision
  systems/display-names).

  In a source file a new name is ASCII:
      \Gamma   \Gamma_1   \Gamma_{12}   A_{ij}   t_{prog}
  A backslash and the name of a Greek letter, then optionally _x or _{...}; or one Latin letter and _{...}. A subscript
  consists of ASCII letters and digits.

  Every other name is an old name and is shown as it is. An old name never contains a backslash or a brace, so nothing
  has to be guessed: w_P (a name in MKTD3) and A_1 are old names, and A_{1} is a new one.
  Two new names never look the same: a subscript of one character stands without braces after a Greek letter.

  The name in the syntax tree is the string of the source file. Only what is shown is computed here, from the name and
  never from a printed formula.
**)

signature DISPLAY_NAME =
sig
  exception Malformed of string
  (* the name at the beginning of the text and the rest, if the text begins with a backslash or with letters and _{ ;
     NONE for other texts. Malformed says what is wrong with the name. *)
  val scan : char list -> (string * char list) option
  (* the same string; Malformed if it is neither an old name nor a well-formed new one *)
  val check : string -> string
  val is_new : string -> bool
  (* false: no new name is in the text. true decides nothing: then the syntax tree has to be printed. *)
  val may_occur : string -> bool

  (* An old name and a string that is no name come back unchanged. *)
  val plain : string -> string     (* the Greek letter; the subscript as it is written: A_{ij} *)
  (* old writes an old name, subscript writes the element of a subscript *)
  val html : {old : string -> string, subscript : string -> string} -> string -> string
  val latex : (string -> string) -> string -> string   (* the function writes an old name *)
end;

structure DisplayName :> DISPLAY_NAME =
struct
  exception Malformed of string

  (* the names of LaTeX with the letters; LaTeX has no name for a Greek letter that looks like a Latin one *)
  val greek =
    [("alpha", g_greek_small_alpha), ("beta", g_greek_small_beta), ("gamma", g_greek_small_gamma),
     ("delta", g_greek_small_delta), ("epsilon", g_greek_small_epsilon), ("zeta", g_greek_small_zeta),
     ("eta", g_greek_small_eta), ("theta", g_greek_small_theta), ("iota", g_greek_small_iota),
     ("kappa", g_greek_small_kappa), ("lambda", g_greek_small_lamda), ("mu", g_greek_small_mu),
     ("nu", g_greek_small_nu), ("xi", g_greek_small_xi), ("pi", g_greek_small_pi),
     ("rho", g_greek_small_rho), ("sigma", g_greek_small_sigma), ("tau", g_greek_small_tau),
     ("upsilon", g_greek_small_upsilon), ("phi", g_greek_small_phi), ("chi", g_greek_small_chi),
     ("psi", g_greek_small_psi), ("omega", g_greek_small_omega), ("Gamma", g_greek_cap_gamma),
     ("Delta", g_greek_cap_delta), ("Theta", g_greek_cap_theta), ("Lambda", g_greek_cap_lamda),
     ("Xi", g_greek_cap_xi), ("Pi", g_greek_cap_pi), ("Sigma", g_greek_cap_sigma),
     ("Upsilon", g_greek_cap_upsilon), ("Phi", g_greek_cap_phi), ("Psi", g_greek_cap_psi),
     ("Omega", g_greek_cap_omega)]
  (* [WHY] These letters alone are signs of the notation (shared/libs/notation.ML): omega is the first infinite ordinal,
     epsilon and iota are binders. A variable that looks like a sign would mislead the reader. *)
  val signs = ["epsilon", "iota", "lambda", "omega", "Pi", "Sigma"]

  fun is_name_char c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  datatype shape = Old | New of string * string | Bad of string    (* New: the letter as it is shown, the subscript *)

  (* the text after the letter; short: a subscript of one character may stand without braces *)
  fun subscript name short rest =
    let
      val n = size rest
      fun all_good s = s <> "" andalso CharVector.all Char.isAlphaNum s
    in
      if n = 0 then New ("", "")
      else if String.sub (rest, 0) <> #"_" then Bad (name ^ ": only a subscript _x or _{...} may follow the letter")
      else if n > 2 andalso String.sub (rest, 1) = #"{" andalso String.sub (rest, n - 1) = #"}"
              andalso all_good (String.substring (rest, 2, n - 3)) then
        let val s = String.substring (rest, 2, n - 3)
        in if short andalso size s = 1
           then Bad (name ^ ": write a subscript of one character without braces, _" ^ s)
           else New ("", s) end
      else if short andalso n = 2 andalso all_good (String.extract (rest, 1, NONE)) then New ("", String.extract (rest, 1, NONE))
      else if short andalso n > 2 andalso all_good (String.extract (rest, 1, NONE))
      then Bad (name ^ ": write a subscript of several characters in braces, _{" ^ String.extract (rest, 1, NONE) ^ "}")
      else Bad (name ^ ": a subscript is _{...} with letters and digits" ^ (if short then ", or _x with one of them" else ""))
    end
  fun with_letter letter shape = case shape of New (_, s) => New (letter, s) | other => other

  fun shape s =
    if s = "" then Old
    else if String.sub (s, 0) = #"\\" then
      let val (word, rest) = Substring.splitl Char.isAlpha (Substring.triml 1 (Substring.full s))
          val (word, rest) = (Substring.string word, Substring.string rest)
      in case List.find (fn (w, _) => w = word) greek of
             NONE => Bad (s ^ ": a backslash begins the name of a Greek letter, as in \\Gamma_1, and \\" ^ word ^ " is none")
           | SOME (_, letter) =>
               if rest = "" andalso List.exists (fn w => w = word) signs
               then Bad (s ^ ": this letter alone is a sign of the notation; give it a subscript, as in " ^ s ^ "_1")
               else with_letter letter (subscript s true rest) end
    else if CharVector.exists (fn c => c = #"{" orelse c = #"}" orelse c = #"\\") s then
      if size s > 1 andalso Char.isAlpha (String.sub (s, 0)) andalso String.sub (s, 1) = #"_"
      then with_letter (String.str (String.sub (s, 0))) (subscript s false (String.extract (s, 1, NONE)))
      else Bad (s ^ ": a subscript in braces follows one letter, as in A_{ij}, or a Greek letter, as in \\Gamma_{ij}")
    else Old

  fun check s = case shape s of Bad why => raise Malformed why | _ => s
  fun is_new s = case shape s of New _ => true | _ => false
  (* [WHY] one pass: it reads long printed texts, and String.isSubstring took a tenth of the time of a derivation page (GitHub #107) *)
  fun may_occur s =
    let val n = String.size s
        fun at i = i < n andalso
          (case String.sub (s, i) of
               #"\\" => true
             | #"_" => (i + 1 < n andalso String.sub (s, i + 1) = #"{") orelse at (i + 1)
             | _ => at (i + 1))
    in at 0 end

  fun scan cs =
    let
      (* name characters, and a pair of braces with its content after each underscore; also what makes the name malformed *)
      fun word (#"_" :: #"{" :: rest) out = braces rest (#"{" :: #"_" :: out)
        | word (c :: rest) out = if is_name_char c then word rest (c :: out) else (out, c :: rest)
        | word [] out = (out, [])
      and braces (#"}" :: rest) out = word rest (#"}" :: out)
        | braces (c :: rest) out =
            if Char.isSpace c orelse c = #"{" then unclosed out else braces rest (c :: out)
        | braces [] out = unclosed out
      and unclosed out = raise Malformed (String.implode (List.rev out) ^ ": the brace of the subscript is not closed")
      fun name (out, rest) = SOME (check (String.implode (List.rev out)), rest)
      (* [WHY] an old name is left to the lexer; the word is copied only if a brace follows it *)
      fun has_braces (#"_" :: #"{" :: _) = true
        | has_braces (c :: rest) = is_name_char c andalso has_braces rest
        | has_braces [] = false
    in case cs of
           #"\\" :: #"/" :: _ => NONE
         | #"\\" :: rest => name (word rest [#"\\"])
         | c :: _ => if is_name_char c andalso has_braces cs then name (word cs []) else NONE
         | [] => NONE end

  (* [WHY] Every printed variable passes through here, so an old name is recognised by its first and its last character. *)
  fun shown old new s =
    let val n = size s
    in if n > 1 andalso (String.sub (s, 0) = #"\\" orelse String.sub (s, n - 1) = #"}")
       then case shape s of New (letter, sub) => new (letter, sub) | _ => old s
       else old s end
  fun written_subscript letter "" = letter
    | written_subscript letter sub = letter ^ (if size sub = 1 andalso size letter > 1 then "_" ^ sub else "_{" ^ sub ^ "}")
  fun plain s = shown (fn s => s) (fn (letter, sub) => written_subscript letter sub) s
  fun html {old, subscript} = shown old (fn (letter, "") => letter | (letter, sub) => letter ^ subscript sub)
  (* a new name is LaTeX as it is written *)
  fun latex old s = shown old (fn _ => s ^ " ") s
end;
