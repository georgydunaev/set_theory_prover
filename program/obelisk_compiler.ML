(**
  set_theory_prover/program/obelisk_compiler.ML
  Top-Level Verification Compiler for the Obelisk Dependent Language.

  This facade checks a complete ODL module and reports its checked declarations.
  ODLModule is the shared source elaboration path used by the executable runner.
  The reporting API preserves compile-to-check behavior. The numeric execution
  API interprets checked entries or extracts standalone Standard ML source.
**)

structure ObeliskCompiler =
struct

  open DependentSyntax
  open DependentLexer
  open DependentParser
  open DependentTypeChecker

  datatype CompileReport =
      CompileSuccess of (string * Term) list
    | CompileError of string

  (* Primitive types are AST constructors, not assumed named declarations. *)
  val initialContext : Context = []

  fun compileString (source: string) : CompileReport =
    let
      val m = ODLModule.loadSource source
    in
      CompileSuccess (List.map (fn name => (name, ODLModule.entryType m name))
        (ODLModule.names m))
    end
    handle LexError msg => CompileError ("Lexical Error: " ^ msg)
         | ParseError msg => CompileError ("Parse Error: " ^ msg)
         | TypeError msg => CompileError ("Type Error: " ^ msg)
         | ODLModule.ModuleError msg => CompileError ("Module Error: " ^ msg)
         | DependentEval.EvalFuelExhausted fuel =>
             CompileError ("Resource limit exhausted: " ^ Int.toString fuel)

  (* Build a checked Nat interface. Projecting before normalization discards a
     Sigma certificate while retaining the ascription on the original body. *)
  fun numericEntry fuel m name =
    let
      val ty = DependentEval.normalizeFuel fuel [] (ODLModule.entryType m name)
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
      val (term, inputs) = prepare [] (ODLModule.ascribedEntry m name) ty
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

  fun extractSML fuel m name =
    let
      val (term, interface, inputs) = numericEntry fuel m name
      val report = DependentComputation.inspectAs fuel [] term interface
      fun simple TNat = true
        | simple (TList a) = simple a
        | simple (TTree a) = simple a
        | simple (TSum (a, b)) = simple a andalso simple b
        | simple (Sigma (_, a, b)) = simple a andalso simple b
        | simple (Pi (_, a, b)) = simple a andalso simple b
        | simple _ = false
      fun emit scope t =
        let
          val expr = emit scope
          fun call f args = "(" ^ String.concatWith " " (f :: List.map expr args) ^ ")"
          fun recursor f (Lam (_, domain, result)) args =
                if simple domain andalso simple result then call f args
                else raise Fail "Unsupported dependent recursion motive"
            | recursor _ _ _ = raise Fail "Unsupported residual recursion motive"
        in case t of
            Var x => (case List.find (fn (key, _) => key = x) scope of
                        SOME (_, v) => v | NONE => raise Fail "Unbound extraction variable")
          | NatLit n => "(" ^ Int.toString n ^ " : IntInf.int)"
          | Succ n => "(" ^ expr n ^ " + (1 : IntInf.int))"
          | Lam (x, a, body) =>
              if simple a then
                let val v = "v" ^ Int.toString (length scope)
                in "(fn " ^ v ^ " => " ^ emit ((x, v) :: scope) body ^ ")" end
              else raise Fail "Unsupported residual lambda domain"
          | App (f, x) => call (expr f) [x]
          | Pair (a, b) => "(" ^ expr a ^ ", " ^ expr b ^ ")"
          | Fst p => call "(fn (a, _) => a)" [p]
          | Snd p => call "(fn (_, b) => b)" [p]
          | Nil _ => "[]"
          | Cons (_, h, tail) => "(" ^ expr h ^ " :: " ^ expr tail ^ ")"
          | InL (_, _, x) => call "Left" [x]
          | InR (_, _, x) => call "Right" [x]
          | Leaf (_, x) => call "Leaf" [x]
          | Branch (_, l, r) => "(Branch (" ^ expr l ^ ", " ^ expr r ^ "))"
          | NatRec (p, b, step, n) => recursor "natRec" p [b, step, n]
          | ListRec (_, p, b, step, xs) => recursor "listRec" p [b, step, xs]
          | SumRec (_, _, p, l, r, value) => recursor "sumRec" p [l, r, value]
          | TreeRec (_, p, l, b, tree) => recursor "treeRec" p [l, b, tree]
          | _ => raise Fail ("Unsupported residual term for SML extraction: " ^ termToString t)
        end
      val code = emit [] (#normal report)
      val args = List.tabulate (length inputs, fn i => "a" ^ Int.toString i)
      val entryTy = String.concatWith " -> " (List.map (fn _ => "IntInf.int") inputs @ ["IntInf.int"])
    in String.concat [
      "(* Generated by Obelisk from a checked ODL entry. *)\n",
      "local\n",
      "  datatype ('a, 'b) sum = Left of 'a | Right of 'b\n",
      "  datatype 'a tree = Leaf of 'a | Branch of 'a tree * 'a tree\n",
      "  fun sumRec l r (Left x) = l x | sumRec l r (Right y) = r y\n",
      "  fun treeRec leaf branch (Leaf x) = leaf x\n",
      "    | treeRec leaf branch (Branch (l, r)) =\n",
      "        branch l r (treeRec leaf branch l) (treeRec leaf branch r)\n",
      "  fun listRec base step [] = base\n",
      "    | listRec base step (x :: xs) = step x xs (listRec base step xs)\n",
      "  fun natRec base step (n : IntInf.int) =\n",
      "    let fun loop k acc = if k = n then acc else loop (k + 1) (step k acc)\n",
      "    in loop 0 base end\n",
      "in\nval obeliskEntry : ", entryTy, " = ", code, "\nend\n",
      "fun runObelisk args =\n",
      "  let fun nat s = if s <> \"\" andalso List.all Char.isDigit (String.explode s)\n",
      "                  then Int.fromString s else NONE\n",
      "      fun invalid () = (TextIO.output (TextIO.stdErr, \"Expected ",
      Int.toString (length inputs), " natural-number arguments\\n\"); OS.Process.exit OS.Process.failure)\n",
      "  in case List.map nat args of\n",
      "       [", String.concatWith ", " (List.map (fn x => "SOME " ^ x) args),
      "] => print (IntInf.toString (obeliskEntry",
      String.concat (List.map (fn x => " (IntInf.fromInt " ^ x ^ ")") args),
      ") ^ \"\\n\")\n     | _ => invalid ()\n  end handle Overflow => ",
      "(TextIO.output (TextIO.stdErr, \"Nat argument exceeds the input range\\n\"); OS.Process.exit OS.Process.failure)\n",
      "fun main () = runObelisk (CommandLine.arguments ())\n"]
    end

  (* Pretty-print compilation result *)
  fun reportToString (r: CompileReport) : string =
    case r of
      CompileSuccess decls =>
        let
          val lines = List.map (fn (name, ty) => "  val " ^ name ^ " : " ^ termToString ty) decls
        in
          "======================================================================\n" ^
          "[OBELISK COMPILER: COMPILE-TO-CHECK SUCCESS]\n" ^
          "All declarations strictly type-checked with value-dependent types:\n" ^
          String.concatWith "\n" lines ^ "\n" ^
          "Code Generation: SKIPPED (Pure compile-time verification)\n" ^
          "======================================================================"
        end
    | CompileError err =>
        "======================================================================\n" ^
        "[OBELISK COMPILER: COMPILATION FAILURE]\n" ^
        err ^ "\n" ^
        "======================================================================"

end;
