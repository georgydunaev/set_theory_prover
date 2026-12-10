(**
  set_theory_prover/program/site/export_dedukti.ML
  Dedukti / Lambdapi Proof Certificate Exporter for Obelisk Proof Assistant.
  
  Implements Ticket TKT-025 / TKT-605:
  Translates Obelisk dependent proof terms and certified theorems into
  independent Dedukti 2.7 / Lambdapi (.lp) syntax for third-party verification
  under the de Bruijn criterion.
**)

structure ExportDedukti =
struct

  open DependentSyntax
  open VerifiedTheorems

  (* Sanitize identifier for Dedukti *)
  fun sanitize (s: string) : string =
    let
      fun cleanChar c =
        if Char.isAlphaNum c orelse c = #"_" then String.str c
        else if c = #"'" then "_prime"
        else "_"
    in
      String.translate cleanChar s
    end

  (* Translate natural number to Peano zero/succ terms *)
  fun natToDedukti (n: int) : string =
    if n <= 0 then "zero"
    else "(succ " ^ natToDedukti (n - 1) ^ ")"

  (* Pretty-print Term to Dedukti (.lp) syntax *)
  fun termToDedukti (t: Term) : string =
    case t of
      Universe _ => "TYPE"
    | SmallUniverse _ => "TYPE"
    | TProp => "Prop"
    | TSet => "SetSort"
    | TClass => "Class"
    | TNat => "Nat"
    | Var x => sanitize x
    | Const c => sanitize c
    | NatLit n => natToDedukti n
    | Succ n => "(succ " ^ termToDedukti n ^ ")"
    | Pi ("_", a, b) =>
        "(" ^ termToDedukti a ^ " -> " ^ termToDedukti b ^ ")"
    | Pi (x, a, b) =>
        "((" ^ sanitize x ^ " : " ^ termToDedukti a ^ ") -> " ^ termToDedukti b ^ ")"
    | Sigma ("_", a, b) =>
        "(prod " ^ termToDedukti a ^ " " ^ termToDedukti b ^ ")"
    | Sigma (x, a, b) =>
        "(sigma " ^ termToDedukti a ^ " (" ^ sanitize x ^ " : " ^ termToDedukti a ^ " => " ^ termToDedukti b ^ "))"
    | Id (a, x, y) =>
        "(eq " ^ termToDedukti a ^ " " ^ termToDedukti x ^ " " ^ termToDedukti y ^ ")"
    | Lam (x, a, body) =>
        "(" ^ sanitize x ^ " : " ^ termToDedukti a ^ " => " ^ termToDedukti body ^ ")"
    | App (e1, e2) =>
        "(" ^ termToDedukti e1 ^ " " ^ termToDedukti e2 ^ ")"
    | Pair (e1, e2) =>
        "(pair " ^ termToDedukti e1 ^ " " ^ termToDedukti e2 ^ ")"
    | Fst e => "(fst " ^ termToDedukti e ^ ")"
    | Snd e => "(snd " ^ termToDedukti e ^ ")"
    (* No target typing/reduction rule has been validated for Prop transport. *)
    | TSum _ => raise Fail "Dedukti export: sums and trees are not supported"
    | InL _ => raise Fail "Dedukti export: sums and trees are not supported"
    | InR _ => raise Fail "Dedukti export: sums and trees are not supported"
    | SumRec _ => raise Fail "Dedukti export: sums and trees are not supported"
    | TW _ => raise Fail "Dedukti export: W-types are not supported"
    | Sup _ => raise Fail "Dedukti export: W-types are not supported"
    | WRec _ => raise Fail "Dedukti export: W-types are not supported"
    | TTree _ => raise Fail "Dedukti export: sums and trees are not supported"
    | Leaf _ => raise Fail "Dedukti export: sums and trees are not supported"
    | Branch _ => raise Fail "Dedukti export: sums and trees are not supported"
    | TreeRec _ => raise Fail "Dedukti export: sums and trees are not supported"
    | TList _ => raise Fail "Dedukti export: lists are not supported"
    | Nil _ => raise Fail "Dedukti export: lists are not supported"
    | Cons _ => raise Fail "Dedukti export: lists are not supported"
    | ListRec _ => raise Fail "Dedukti export: lists are not supported"
    | Transport _ => raise Fail "Dedukti export: propositional transport is not supported"
    | Refl x => "(refl " ^ termToDedukti x ^ ")"
    | NatRec (p, b, s, target) =>
        "(nat_rec " ^ termToDedukti p ^ " " ^ termToDedukti b ^ " " ^
        termToDedukti s ^ " " ^ termToDedukti target ^ ")"
    | Let (x, ty, e1, e2) =>
        "(let " ^ sanitize x ^ " : " ^ termToDedukti ty ^ " := " ^
        termToDedukti e1 ^ " in " ^ termToDedukti e2 ^ ")"

  (* Standard Dedukti Theory Prelude *)
  val deduktiHeader : string =
    "// =============================================================================\n" ^
    "// OBELISK PROOF ASSISTANT: DEDUKTI / LAMBDAPI CERTIFICATE EXPORT\n" ^
    "// Target: Dedukti 2.7 / Lambdapi (Morse-Kelley & NBG Class Theory Embeddings)\n" ^
    "// Verification Standard: de Bruijn Criterion (Independent Minimal Kernel)\n" ^
    "// =============================================================================\n\n" ^
    "// Core Sorts & Universes\n" ^
    "symbol Prop : TYPE;\n" ^
    "symbol SetSort : TYPE;\n" ^
    "symbol Class : TYPE;\n" ^
    "symbol Nat : TYPE;\n\n" ^
    "// Truth & Proof Reflection\n" ^
    "symbol proof : Prop -> TYPE;\n" ^
    "symbol True : Prop;\n" ^
    "symbol False : Prop;\n" ^
    "symbol true : proof True;\n" ^
    "symbol false : Prop;\n\n" ^
    "// Natural Numbers Constructors & Recursor\n" ^
    "symbol zero : Nat;\n" ^
    "symbol succ : Nat -> Nat;\n" ^
    "symbol nat_rec : (Nat -> TYPE) -> (A : (Nat -> TYPE) => A zero) ->\n" ^
    "                 (n : Nat -> ih : (n : Nat => TYPE) -> TYPE) ->\n" ^
    "                 (target : Nat) -> TYPE;\n\n" ^
    "// Equality and Reflexivity\n" ^
    "symbol eq : (A : TYPE) -> A -> A -> Prop;\n" ^
    "symbol refl : (A : TYPE) -> (x : A) -> proof (eq A x x);\n\n" ^
    "// Products and Dependent Pairs\n" ^
    "symbol prod : TYPE -> TYPE -> TYPE;\n" ^
    "symbol pair : (A : TYPE) -> (B : TYPE) -> A -> B -> prod A B;\n" ^
    "symbol fst : (A : TYPE) -> (B : TYPE) -> prod A B -> A;\n" ^
    "symbol snd : (A : TYPE) -> (B : TYPE) -> prod A B -> B;\n" ^
    "symbol sigma : (A : TYPE) -> (A -> TYPE) -> TYPE;\n" ^
    "symbol refinement : (A : TYPE) -> (A -> Prop) -> TYPE;\n\n"

  (* Generate symbol declarations for contextual constants/axioms *)
  fun generateContextSymbols () : string =
    let
      val corePrims = ["Nat", "Prop", "SetSort", "Class", "True", "False"]
      fun isPrim name = List.exists (fn p => p = name) corePrims
      fun dedup [] _ = []
        | dedup ((name, ty) :: rest) seen =
            let
              val sname = sanitize name
            in
              if isPrim sname orelse List.exists (fn x => x = sname) seen then
                dedup rest seen
              else
                (sname, ty) :: dedup rest (sname :: seen)
            end
      val nonPrimCtx = dedup OrdinalTheorems.ordinalContext []
      val symLines = List.map (fn (sname, ty) =>
        "symbol " ^ sname ^ " : " ^ termToDedukti ty ^ ";\n"
      ) nonPrimCtx
    in
      "// Foundational Mathematical Constants & Axiomatic Witnesses\n" ^
      String.concat symLines ^ "\n"
    end

  (* Export a single theorem record to Dedukti definition *)
  fun theoremToDedukti (th: TheoremRecord) : string =
    "// -----------------------------------------------------------------------------\n" ^
    "// Theorem " ^ Int.toString (#id th) ^ ": " ^ #name th ^ "\n" ^
    "// -----------------------------------------------------------------------------\n" ^
    "def " ^ sanitize (#name th) ^ " : " ^ termToDedukti (#statement th) ^ " :=\n" ^
    "  " ^ termToDedukti (#proofProgram th) ^ ";\n\n"

  (* Generate complete Dedukti document for all certified theorems *)
  fun generateDeduktiDocument () : string =
    let
      val allThms = allTheorems @ OrdinalTheorems.allOrdinalTheorems
      val thmEntries = List.map theoremToDedukti allThms
    in
      deduktiHeader ^ generateContextSymbols () ^ String.concat thmEntries
    end

  (* Export to file on disk *)
  fun exportAllToFile (path: string) : unit =
    let
      val content = generateDeduktiDocument ()
      val outStream = TextIO.openOut path
    in
      TextIO.output (outStream, content);
      TextIO.closeOut outStream;
      print ("[OK] Dedukti proof certificate successfully exported to: " ^ path ^ "\n")
    end

end;
