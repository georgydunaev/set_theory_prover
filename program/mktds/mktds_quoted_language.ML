(* program/mktds/mktds_quoted_language.ML: the code of each formula of MKTDS, written with a symbol for each symbol of the formula.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_coded_mktds.ML.dev.md. *)
use "mktds/mktds_metalemma_verifier.ML";
structure MKTDSQuotedLanguage =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure Q = MKTDSMetalemmaVerifier
    val always = imp (bot ()) (bot ())
    fun definition_of s = List.find (fn d : definition => #name d = s) (definitions ())
  in
    (* ---- abbreviations ----
       The symbols of the language that is coded are In, Eq, Class, choice, the defined ones, and falsity, implication and "for all"; for the last three PA
       has the codes. The other primitive symbols of the pedestal are read as their usual abbreviations, which its rules allow. *)
    fun expanded e = case e of
        Node ("Not", _, [p]) => imp (expanded p) (bot ())
      | Node ("And", _, []) => always
      | Node ("And", _, [p]) => expanded p
      | Node ("And", _, p :: ps) => let val (p, q) = (expanded p, expanded (Node ("And", [], ps))) in imp (imp p (imp q (bot ()))) (bot ()) end
      | Node ("Or", _, []) => bot ()
      | Node ("Or", _, [p]) => expanded p
      | Node ("Or", _, p :: ps) => imp (imp (expanded p) (bot ())) (expanded (Node ("Or", [], ps)))
      | Node ("Iff", _, [p, q]) => expanded (Node ("And", [], [imp p q, imp q p]))
      | Node ("Ex", [x], [p]) => imp (all x (imp (expanded p) (bot ()))) (bot ())
      | Node ("ExUnique", _, _) => raise MKTDS "expanded"
      | Node ("AllSet", [x], [p]) => all x (imp (sy "isSet" [Var x]) (expanded p))
      | Node ("AllIn", [x], [a, p]) => all x (imp (mem (Var x) (expanded a)) (expanded p))
      | Node ("ExIn", [x], [a, p]) => expanded (Node ("Ex", [x], [conj (mem (Var x) a) p]))
      | Node (s, xs, es) => Node (s, xs, List.map expanded es)
      | Sub (e, t, x) => Sub (expanded e, expanded t, x)
      | _ => e
    (* the defined symbols in the expressions es, and in their definitions; in the order of definition *)
    fun symbols_of es =
      let
        fun visit (e, seen) = case e of
            Node (s, _, es) =>
              let val seen = List.foldl visit seen es
              in if List.exists (fn r => r = s) seen then seen
                 else case definition_of s of
                     SOME {body, ...} => s :: visit (expanded body, seen)
                   | NONE => seen end
          | Sub (e, t, _) => visit (t, visit (e, seen))
          | _ => seen
        val found = List.foldl (fn (e, seen) => visit (expanded e, seen)) [] es
      in List.filter (fn {name, ...} : definition => List.exists (fn r => r = name) found) (definitions ()) end

    (* ---- the codes ----
       quoted_s(a, b) is the code of s(t, u), where a and b are the codes of t and u; for a symbol that binds a variable, the first argument is its name.
       [WHY] With a symbol for each symbol the code of a formula has the size of the formula. *)
    fun quoted (s, binds, es) =
      let
        val name = Q.quoted_name s
        val n = length es
        val () = if isSome (definition_of name) then () else
          let
            val args = List.take (["a", "b", "c", "d"], n)
            val inside = List.foldl (fn (x, f) => code_app f (Var (V x))) (Q.sign_of s) args
            val (args, body) = if binds then ("y" :: args, code_bind (Var (V "y")) inside) else (args, inside)
          in define_term (name, args, body); constructors := !constructors @ [name] end
      in fn y => sy name (y @ es) end
    fun name_of (V x) = MKTDSPrint.name_code x | name_of (MV x) = Var (V x)          (* MV: any name, in a scheme *)
    (* the code of an expanded expression; meta gives the code for a metavariable and for a substitution *)
    fun code_with meta e = case e of
        Var x => A.variable (name_of x)
      | Node ("Bot", _, _) => code_bot
      | Node ("Imp", _, [p, q]) => oimp (code_with meta p) (code_with meta q)
      | Node ("All", [x], [p]) => A.forall (name_of x) (code_with meta p)
      | Node (s, [], es) => quoted (s, false, List.map (code_with meta) es) []
      | Node (s, [x], es) => quoted (s, true, List.map (code_with meta) es) [name_of x]
      | _ => meta e
    fun code_of e = code_with (fn _ => raise MKTDS "code_of") (expanded e)
    (* |- code_of e = the code that the pedestal gives the expanded formula *)
    fun is_pedestal_code e =
      let
        val c = code_of e
        fun quoted_names t = case t of
            Node (s, _, es) => (if String.isPrefix "quoted_" s orelse String.isPrefix "code_" s orelse String.isSuffix "_sign" s then [s] else []) @ List.concat (List.map quoted_names es)
          | _ => []
        val kept = ["code_var", "code_const", "code_app", "code_bind"]
        val names = List.filter (fn s => not (List.exists (fn r => r = s) kept)) ("implication_sign" :: "universal_sign" :: quoted_names c)
        val d = pedestal_code (expanded e)
      in up_to names (eq c d) (refl d) end

    (* the sentence that defines a symbol, with short names of its variables *)
    fun defining_sentence (d as {name, args, ...} : definition) =
      let
        val n = length args + length (auxiliary d)
        fun letter i = V (String.str (Char.chr (Char.ord #"a" + i)))
        val () = if n <= 26 then () else raise MKTDS ("defining_sentence: " ^ name)
      in concl (definition name (List.tabulate (n, letter))) end
  end
end;
