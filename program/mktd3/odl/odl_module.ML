(* Stage-zero ODL module loader. Untrusted elaboration: every closed declaration
   is checked by DependentTypeChecker before it enters the opaque module value.
   Earlier definitions are transparent; recursion and postulates are unsupported. *)
signature ODL_MODULE =
sig
  type module
  exception ModuleError of string
  val loadSource : string -> module
  val entryType : module -> string -> DependentSyntax.Term
  val ascribedEntry : module -> string -> DependentSyntax.Term
  val run : module -> string -> DependentSyntax.Term
  val inspect : int -> module -> string -> DependentComputation.Report
  val declarations : module -> (string * DependentSyntax.Term) list
  val numericEntry : int -> module -> string -> DependentSyntax.Term * DependentSyntax.Term * string list
  val interpretNats : int -> module -> string -> int list -> IntInf.int
  val names : module -> string list
  (* Name, closed checked type, and the body as written: earlier names still occur in it.
     The compiler (program/mktd3/compiler/) reads these, so it sees only checked definitions. *)
  val definitions : module -> (string * DependentSyntax.Term * DependentSyntax.Term) list
end;
structure ODLModule :> ODL_MODULE =
struct
  open DependentSyntax
  exception ModuleError of string
  (* name, closed type, closed body, body as written *)
  type module = (string * Term * Term * Term) list
  fun names (entries : module) = List.map #1 entries
  fun declarations (entries : module) = List.map (fn (name, ty, _, _) => (name, ty)) entries
  fun definitions (entries : module) = List.map (fn (name, ty, _, body) => (name, ty, body)) entries
  fun find (entries : module) name =
    case List.find (fn (n, _, _, _) => n = name) entries of
      SOME (n, ty, closed, _) => (n, ty, closed)
    | NONE => raise ModuleError ("Unknown entry point: " ^ name)
  fun entryType entries name = #2 (find entries name)
  fun ascribe (_, ty, body) = Let ("_module", ty, body, Var "_module")
  fun ascribedEntry entries name = ascribe (find entries name)
  fun run entries name = DependentEval.eval [] (#3 (find entries name))
  fun inspect fuel entries name =
    let val (_, ty, body) = find entries name
    in DependentComputation.inspectAs fuel [] body ty end
  (* Build a checked Nat interface. Projecting before normalization discards a
     Sigma certificate while retaining the ascription on the original body. *)
  fun numericEntry fuel m name =
    let
      val ty = DependentEval.normalizeFuel fuel [] (entryType m name)
      fun prepare ctx term (Pi (x, TNat, result)) =
            let
              val arg = "@input" ^ Int.toString (length ctx)
              val (body, inputs) = prepare ((arg, TNat) :: ctx) (App (term, Var arg))
                (DependentEval.subst x (Var arg) result)
            in (Lam (arg, TNat, body), arg :: inputs) end
        | prepare _ term TNat = (term, [])
        | prepare ctx term (Sigma (x, TNat, property)) =
            if DependentTypeChecker.sortOf (("@witness", TNat) :: ctx)
                 (DependentEval.subst x (Var "@witness") property) = TProp
            then (Fst term, [])
            else raise Fail "Expected a Nat witness with a certificate in Prop"
        | prepare _ _ _ = raise Fail "Expected Nat arguments and a Nat or certified Nat result"
      val (term, inputs) = prepare [] (ascribedEntry m name) ty
      val interface = List.foldr (fn (x, rest) => Pi (x, TNat, rest)) TNat inputs
      val _ = DependentTypeChecker.check [] term interface
    in (term, interface, inputs) end

  fun interpretNats fuel m name args =
    let
      val (term, _, inputs) = numericEntry fuel m name
      val _ = if length args = length inputs then () else raise Fail "Wrong number of Nat arguments"
      val applied = List.foldl (fn (n, f) => App (f, NatLit n)) term args
      val report = DependentComputation.inspectAs fuel [] applied TNat
      fun number (NatLit n) acc = IntInf.fromInt n + acc
        | number (Succ n) acc = number n (acc + 1)
        | number _ _ = raise Fail "Interpreted entry did not produce a numeral"
    in number (#normal report) 0 end

  fun loadSource source =
    let
      val decls = DependentParser.parseProgram (DependentLexer.tokenize source)
      (* [WHY] Stored bodies are closed, so sequential substitution cannot
         capture variables or introduce dependencies on later declarations. *)
      fun close entries term = List.foldl
        (fn ((n, ty, body, _), t) =>
          (* Preserve a declaration's checked dependent type during inference.
             Raw inlining of a pair body would forget its dependent Sigma
             ascription and infer only a non-dependent product. *)
          DependentEval.subst n (ascribe (n, ty, body)) t) term entries
      fun add (decl, entries) =
        let
          fun bind ps body = List.foldr (fn ((n, a), b) => Lam (n, a, b)) body ps
          fun bindTy ps body = List.foldr (fn ((n, a), b) => Pi (n, a, b)) body ps
          val (name, body, annotation) = case decl of
              ValDecl (n, a, b) => (n, b, SOME a)
            | FunDecl (n, ps, a, b) => (n, bind ps b, SOME (bindTy ps a))
            | TypeDecl (n, ps, b) => (n, bind ps b, NONE)
          val _ = if List.exists (fn (n, _, _, _) => n = name) entries
                  then raise ModuleError ("Duplicate declaration: " ^ name) else ()
          val closed = close entries body
          val ty = case annotation of
              SOME a => let val a' = close entries a
                            val _ = DependentTypeChecker.sortOf [] a'
                            val _ = DependentTypeChecker.check [] closed a'
                        in a' end
            | NONE =>
                let
                  (* A type constructor's inferred telescope must end in a sort. *)
                  val inferred = DependentTypeChecker.infer [] closed
                  fun isKind (Pi (_, _, b)) = isKind b
                    | isKind (Universe _) = true
                    | isKind TProp = true
                    | isKind _ = false
                  val _ = if isKind inferred then ()
                          else raise ModuleError ("Type declaration is not a type: " ^ name)
                in inferred end
          val _ = if null (DependentEval.freeVars closed) andalso null (DependentEval.freeVars ty)
                  then () else raise ModuleError ("Open declaration: " ^ name)
        in entries @ [(name, ty, closed, body)] end
    in List.foldl add [] decls end
end;
