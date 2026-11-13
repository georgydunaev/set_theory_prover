# Hardest-to-Understand Core Invariants Reminder (Obelisk Proof Assistant)

> **MANDATORY PRE-FLIGHT REMINDER FOR AI AGENTS**
> Read this file and **`/botworkspace/FACTBOOK.md` (`/hostramdisk/set_theory_prover/FACTBOOK.md`)** alongside `/botworkspace/catalog/` before touching `typetheory.ML`, `foundations.ML`, `newchecker.ML`, `symbol_pages.ML`, or `html_generator.ML`.
>
> **IMMUTABLE FACT BOOK & QUESTION-ESCALATION RULE**:
> `FACTBOOK.md` must **NEVER** be changed to accommodate conflicting instructions. Whenever any prompt, ticket, or test demands something against `FACTBOOK.md`, **STOP and escalate it as a question to the user**. Implement only when sure.

1. **Syntactic Expressions (`A.Expression`, `Fm = Bool.Expression`) vs. Semantic Values (`A`, `Bool`, `Class`)**:
   - **Why it is easy to get wrong**: In `program/types/typetheory.ML`, `Large_Obj_p` (`VTruth`, `VClass`, `VSmall_Obj`) is instantiated in two different layers:
     - `Large_Obj_Expre` (`HLO`): holds **semantic values** (`Truth.Expression` = `Bool`, `Class.Expression` = `Class`).
     - `Large_Term_Expre` (`HLT`): holds **syntactic expressions** (`Truth.Expression.Expression` = `Fm` = `Bool.Expression`, `Class.Expression.Expression` = `Class.Expression`).
   - **Rule**: Free variables (`FV`), non-free-variable guards (`NFV`), and capture-avoiding substitution (`FFI`) **only exist on syntactic expressions (`Fm = Bool.Expression`, `Class.Expression`, `Ctx.Expression`) — NEVER on `Bool` or `Class`!**
   - **Greek Letters (`𝛂, 𝛃, 𝛄, 𝛗, 𝛙, 𝛘`)**: Always denote syntactic formulas of type `Fm` (`= Bool.Expression`), never `Bool`. Writing `𝛙:Bool` or `FV(𝛙:Bool)` is a type-level bug.

2. **Terms are Classes; Types are Conglomerates (`≡` Predicates on Classes)**:
   - Unlike standard set-theoretic type theories (where terms are sets and classes are types), Obelisk interprets **object terms as classes** and **types as conglomerates** (predicates on the conglomerate of all classes, `Class → Bool`).
   - `Class` is the **default type** (the constant-true predicate `λ(C:Class). ⊤`).
   - **Fiercely avoid type `Set`**: Class comprehension `{x | φ(x)}` always binds a `Class` variable (`{x:Class | φ(x)}`), never `Set`. Sethood is a predicate `(x set) ⟷ ∃(u:Class)(x ∈ u)` (Entry 3.02).

3. **Typing Colon `:` vs. Set/Class Membership `∈`**:
   - `(x : Class)`, `(A : Prop)`, `(𝛙 : Fm)` use the typing judgment colon `:`.
   - `(x ∈ Y)` is the binary first-order membership relation between two classes `x, Y : Class`.
   - **Sanity check**: Seeing `∈Class` or `∈Prop` or `∈Fm` anywhere in output means an algorithm confused typing with membership.

4. **Pure Standard ML / CakeML Generation — Zero Regex Post-Processing or CSS Hacks**:
   - Every HTML/JSON/txt file in `obeliskproofassistant.github.io/generated/` must be emitted directly by SML scripts (`html_generator.ML`, `symbol_pages.ML`, `nbg_html_generator.ML`).
   - **Never** use regex post-processing scripts or CSS tricks to hide/swap symbols.
   - **Never** wrap side conditions in antiquotation double brackets `⟦...⟧`; render formal mathematical side conditions (`FFI((t:X.Expression),x,(𝛗:Fm))`, `NFV(X,x,(𝛃:Fm))`, `(t:X)`, `(x:Variable)`) directly in `newchecker.ML`.

5. **12+6 Theory & Proof-Assistant Variants (Default `MKTD1` & `MKTD2`)**:
   - `MKTD` = **Morse-Kelley + Tarski + Dunaev** (explicit quotation `‹...›`, antiquotation `⟦...⟧`/`⦃...⦄`, `Enc`/`Dec`, `Emb`, `eval`, conglomerate types).
   - 12 variants: `NBG1..MKTD1` (Variant 1, 1st-order syntactic kernel `newchecker.ML`) and `NBG2..MKTD2` (Variant 2, higher-order formulas-as-types kernel `nbg_compiler.ML`). 6 shared variants: `NBG*..MKTD*`.
