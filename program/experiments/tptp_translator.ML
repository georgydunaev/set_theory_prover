(**
  set_theory_prover/program/experiments/tptp_translator.ML
  TPTP (Thousands of Problems for Theorem Provers) CNF and FOF Exporter in Standard ML.

  Target: Poly/ML (v5.7.1+) and CakeML (v2000+).
  Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16).
  Zero emojis, zero non-ASCII string literals.

  Enables interoperability between Obelisk NBG / Morse-Kelley class theory clauses
  and external automated provers (Vampire, E-prover, Prover9, Z3) using TPTP syntax.
**)

structure TPTPTranslator =
struct

  open Unification
  open Subsumption

  (* Convert variable name to TPTP uppercase identifier *)
  fun varToTPTP (x: string) : string =
    if String.size x = 0 then "V"
    else
      let
        val c = String.sub (x, 0)
        val rest = String.extract (x, 1, NONE)
      in
        if Char.isUpper c then x
        else String.str (Char.toUpper c) ^ rest
      end

  (* Convert constant or function symbol to TPTP lowercase identifier *)
  fun constToTPTP (c: string) : string =
    if String.size c = 0 then "c"
    else
      let
        val ch = String.sub (c, 0)
        val rest = String.extract (c, 1, NONE)
      in
        if Char.isLower ch then c
        else String.str (Char.toLower ch) ^ rest
      end

  (* Convert Unification.Term to TPTP string *)
  fun termToTPTP (t: Term) : string =
    case t of
        Var x => varToTPTP x
      | Const c => constToTPTP c
      | Fn (f, args) =>
          constToTPTP f ^ "(" ^ String.concatWith ", " (List.map termToTPTP args) ^ ")"

  (* Convert Subsumption.Literal to TPTP string *)
  fun literalToTPTP (lit: Literal) : string =
    case lit of
        Pos (p, []) => constToTPTP p
      | Pos (p, args) =>
          constToTPTP p ^ "(" ^ String.concatWith ", " (List.map termToTPTP args) ^ ")"
      | Neg (p, []) => "~" ^ constToTPTP p
      | Neg (p, args) =>
          "~" ^ constToTPTP p ^ "(" ^ String.concatWith ", " (List.map termToTPTP args) ^ ")"

  (* Convert Subsumption.Clause to TPTP CNF record: cnf(name, role, body). *)
  fun clauseToTPTP (c: Clause) (name: string) (role: string) : string =
    if List.null c then
      "cnf(" ^ name ^ ", " ^ role ^ ", ($false))."
    else
      let
        val body = String.concatWith " | " (List.map literalToTPTP c)
      in
        "cnf(" ^ name ^ ", " ^ role ^ ", (" ^ body ^ "))."
      end

  (* Format finite NBG axiom formulas for standard TPTP FOF export *)
  fun nbgSetDefTPTP () : string =
    "fof(ax_set_def, axiom, ! [X] : ( is_set(X) <=> ? [Y] : in(X, Y) ))."

  fun nbgExtensionalityTPTP () : string =
    "fof(axm_extensionality, axiom, ! [X, Y] : ( ( ! [Z] : ( in(Z, X) <=> in(Z, Y) ) ) => X = Y ))."

  fun nbgPairingTPTP () : string =
    "fof(pst_pairing, axiom, ! [X, Y] : ( ( is_set(X) & is_set(Y) ) => ? [Z] : ( is_set(Z) & ! [W] : ( in(W, Z) <=> ( W = X | W = Y ) ) ) ))."

  fun nbgUniversalClassTPTP () : string =
    "fof(ax_universal_class, axiom, ? [V] : ! [X] : ( in(X, V) <=> is_set(X) ))."

  (* [WHY] #8091: First-order TPTP FOF comprehension instance generator.
     Binds all free parameter variables with `! [P1, ...]` and binds the
     comprehension class variable `classVar` and element variable `elemVar`
     with zero dangling/free formula metavariables. *)
  fun nbgComprehensionInstanceTPTP
        (name: string)
        (paramVars: string list)
        (elemVar: string)
        (classVar: string)
        (phiBodyTPTP: string) : string =
    let
      val x = varToTPTP elemVar
      val c = varToTPTP classVar
      val core =
        "? [" ^ c ^ "] : ! [" ^ x ^ "] : ( in(" ^ x ^ ", " ^ c ^ ") <=> ( is_set(" ^ x ^ ") & (" ^ phiBodyTPTP ^ ") ) )"
      val quantified =
        case paramVars of
            [] => core
          | ps =>
              "! [" ^ String.concatWith ", " (List.map varToTPTP ps) ^ "] : ( " ^ core ^ " )"
    in
      "fof(" ^ constToTPTP name ^ ", axiom, " ^ quantified ^ ")."
    end

  (* Self-test validating TPTP serialization of terms, clauses, and axioms *)
  fun runSelfTest () : bool =
    let
      val t1 = Fn ("f", [Var "x", Const "a"])
      val s_t1 = termToTPTP t1
      val ok_t1 = (s_t1 = "f(X, a)")

      val c1 = [Pos ("in", [Var "x", Const "v"]), Neg ("subset", [Var "x", Var "y"])]
      val s_c1 = clauseToTPTP c1 "pst_sample" "axiom"
      val ok_c1 = String.isPrefix "cnf(pst_sample, axiom," s_c1

      val s_ax = nbgSetDefTPTP ()
      val ok_ax = String.isPrefix "fof(ax_set_def, axiom," s_ax

      val s_compr =
        nbgComprehensionInstanceTPTP "pst_compr_inter" ["a", "b"] "x" "c" "in(X, A) & in(X, B)"
      val ok_compr =
        (s_compr = "fof(pst_compr_inter, axiom, ! [A, B] : ( ? [C] : ! [X] : ( in(X, C) <=> ( is_set(X) & (in(X, A) & in(X, B)) ) ) )).")
    in
      ok_t1 andalso ok_c1 andalso ok_ax andalso ok_compr
    end

end;
