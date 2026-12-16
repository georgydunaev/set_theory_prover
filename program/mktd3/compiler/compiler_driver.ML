(**
  set_theory_prover/program/mktd3/compiler/compiler_driver.ML
  The compiler from checked ODL modules to Standard ML or CakeML: all passes in order.

    ODLModule.definitions -> CompilerErasure -> CompilerLifting -> CompilerPrinter

  The intermediate program is type-checked after every pass (CompilerIR.checkProgram). That finds
  many errors of a pass, but it is no proof that the generated program computes the same values
  as the ODL term. See compiler.dev.md for the exact claim.
**)

structure OdlCompiler =
struct

  structure I = CompilerIR
  structure E = CompilerErasure
  structure L = CompilerLifting
  structure P = CompilerPrinter

  type Options = {fuel: int, target: P.Target, withMain: bool}

  (* Names that a generated local variable must not shadow. *)
  val reserved = E.keywords

  fun results fuel m = E.eraseModule fuel (ODLModule.definitions m)

  (* The definitions needed by the entry, or by the whole module, after all passes. *)
  fun passes (erased : E.Result list) roots : I.Def list =
    let
      val start = L.reachable roots (List.mapPartial #def erased)
      fun pass name f defs = let val out = f defs in (I.checkProgram name out; out) end
    in pass "renaming" (L.rename reserved)
         (pass "lowering" L.lowerAll
           (pass "dead code removal" (L.reachable roots)
             (pass "lifting" (L.lift reserved)
               (pass "erasure" (fn d => d) start)))) end

  fun describe (r : E.Result) =
    case #status (#info r) of
      E.Erased what => #name (#info r) ^ " is " ^ what ^ " and has no run-time value"
    | E.Rejected why => #name (#info r) ^ ": " ^ why
    | E.Ready _ => #name (#info r)

  fun mainName (r : E.Result) = #mlName (#info r)

  fun compile ({fuel, target, withMain} : Options) m entry : string =
    let
      val erased = results fuel m
      val chosen =
        case entry of
          SOME name =>
            (case List.find (fn r => #name (#info r) = name) erased of
               NONE => raise Fail ("Unknown module entry: " ^ name)
             | SOME r => (case #status (#info r) of
                            E.Ready _ => [r] | _ => raise I.Unsupported (describe r)))
        | NONE =>
            (case List.filter (fn r => case #status (#info r) of E.Rejected _ => true | _ => false)
                    erased of
               [] => List.filter (fn r => case #status (#info r) of E.Ready _ => true | _ => false) erased
             | bad => raise I.Unsupported (String.concatWith "\n  " (List.map describe bad)))
      val _ = if null chosen then raise I.Unsupported "the module defines no run-time value" else ()
      val defs = passes erased (List.map mainName chosen)
      val text = P.program target defs
    in
      if not withMain then text
      else case (target, chosen) of
          (P.StandardML, [r]) =>
            (case List.find (fn d => #name d = mainName r) defs of
               SOME d => text ^ "\n" ^ P.mainFunction d
             | NONE => raise I.Internal "the entry was removed")
        | (P.StandardML, _) => raise Fail "a program needs exactly one entry"
        | _ => raise Fail "a main function is generated only for Standard ML"
    end

  fun message (I.Unsupported s) = "The compiler does not support this module: " ^ s
    | message (I.Internal s) = "Internal compiler error (no code was produced): " ^ s
    | message ex = General.exnMessage ex

end;
