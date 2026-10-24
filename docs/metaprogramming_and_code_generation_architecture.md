# Obelisk Architecture: Metaprogramming, Code Generation & PolyML Unfolding

> **Author / Original Designer**: Georgy Dunaev  
> **Source Ground Truth**: `program/types/foundations.ML` (Jul 28, 2026) & `program/newchecker.ML` (Mar 13, 2026)  
> **Date**: October 2026  
> **Status**: Core Architecture Standard

---

## 1. The Core Architectural Principle

> *"I think, that a program written in a new language, should unfold itself as a big source code file for PolyML and then be compiled. Save this info."*  
> — Georgy Dunaev

In the Obelisk Proof Assistant and Programming Language, the compilation model operates on the **Unfolding-to-PolyML** principle:

```
[ High-Level Obelisk Program (.odl / SML Dependent Syntax) ]
                     │
                     │ Elaborator & Metaprogramming Unfolder
                     ▼
[ Big Generated Standard ML / PolyML Source File (.ML) ]
  ├── Explicit multi-sorted injections (EInject, HP, HC, HA)
  ├── Reified Sequent Judgments (ApStmt, Fau, XCtx)
  └── Low-Level Proof Terms (PIdent_prf, PMP_prf, etc.)
                     │
                     │ PolyML / CakeML Compiler Execution
                     ▼
[ Kernel Verification Inhabitant Checked (Zero Executable Bytecode Emitted) ]
```

---

## 2. Identified Repeating Patterns Prepared for Metaprogramming

A systematic audit of the 23,454 lines in `program/newchecker.ML`, `program/checker.ML`, and `program/types/foundations.ML` reveals distinct, highly structured patterns that were explicitly architected for metaprogramming and code generation:

### Pattern A: Heterogeneous AST Injections (`EInject`)
Across the foundation and checker code, 800+ expressions follow rigid nested injection hierarchies:
```sml
(* Proposition Injections *)
(EInject (HP (TpImpl (A, B))))
(EInject (HP (TpIn (x, Y))))
(EInject (HP (TpAnd (A, B))))
(EInject (HP (TpIff (A, B))))
(EInject (HP (TpEq (X, Y))))

(* Large Object / Class Injections *)
(EInject (HLO (VClass c)))
(EInject (HSO (SDpExpression e)))

(* Sequent / Statement Injections *)
(EInject (HA (ApStmt (th, tGamma, tB))))
```
**Metaprogramming Opportunity**: In high-level Obelisk, writing `A -> B` or `x in Y` unfolds automatically into these nested `EInject (HP ...)` trees, eliminating thousands of lines of manual AST boilerplate.

### Pattern B: Formula Entry Function Pairs (`_fm` and `_cmd`)
Over 83 mathematical definitions and theorems in `foundations.ML` are implemented as strict pairs:
1. `[name]_[axm/def/thm]_entry_fm () : Truth.Expression`: Constructs the formal AST.
2. `[name]_[axm/def/thm]_entry_cmd () : unit`: Emits unicode formatted terminal output.

**Metaprogramming Opportunity**: A single declaration `val thm_name : Type = proof` unfolds into both the formal formula AST (`_fm`) and diagnostic inspector printer (`_cmd`).

### Pattern C: Sequent Rule Dispatchers in `newchecker.ML`
Every logical inference rule (30+ rules: `Ident`, `Cut`, `MP`, `ImplL`, `ImplR`, `AndR`, `OrL`, `NegR`, `ForaL`, `ExisR`, etc.) follows an identical tripartite structure:
1. Context unpacking: `case tGamma of EInject (Ctx_t2Expre_tmp (XCtx l)) => ...`
2. Formula transformation: `case Al of tA :: l => ...`
3. Result wrapping: `(ApStmt (Fau, Ctx_EQuote (...), eeC))`

---

## 3. Implementation of the Unfolding Engine

The Obelisk compiler architecture provides an unfolder module:
- Takes high-level dependent declarations:
  ```sml
  val thm_A01 : Pi (A : Prop) -> Pi (B : Prop) -> A -> B -> A =
    fn (A : Prop) => fn (B : Prop) => fn (a : A) => fn (b : B) => a;
  ```
- Unfolds into a monolithic `.ML` source code file targeting PolyML:
  ```sml
  (* Generated PolyML source by Obelisk Unfolder *)
  val thm_A01_ml = ...
  val () = case newchecker.check (PImplR_prf ...) of (thm, _) => print "Verified\n";
  ```
- Executes under PolyML / CakeML to complete the formal verification loop.

---

## 4. Cautionary Defense Against Over-Generation

As noted in the design rationale:
> *"Something that suspiciously often repeats is a signal for creating of a script, that will generate it. Keep it in mind, but it may not be the best idea."*

**Design Defense Rules:**
1. **Preserve Semantic Clarity**: Code generation scripts must not obscure the mathematical semantics or make debugging impossible.
2. **Deterministic Unfolding**: The generator must be pure and deterministic — same Obelisk source always yields byte-for-byte identical PolyML source.
3. **Auditability**: The generated PolyML file must be human-readable and verifiable by independent standard tooling (PolyML, SML/NJ, MLton, CakeML).
