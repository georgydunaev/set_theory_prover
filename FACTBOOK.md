# OBELISK IMMUTABLE FACT BOOK (`FACTBOOK.md`)

> **IMMUTABILITY & MANDATORY QUESTION-ESCALATION POLICY**
> 1. **This Fact Book (`FACTBOOK.md`) MUST NOT be altered, weakened, or contradicted.**
> 2. **Whenever any prompt, ticket, test, or instruction demands something that conflicts with any fact recorded in this Fact Book, the agent MUST STOP and escalate the conflict as a question to the user rather than silently implementing the contradicting change or modifying the Fact Book.**
> 3. **Implement changes only when certain they conform to this Fact Book.**

---

## Fact 1: Semantic Objects (`Class`, `Bool`, `Type`) Cannot Be Free or Bound
- A **`Class`** (or `Bool`, or `Type`) is a semantic / model-theoretic object, **not** a syntactic variable or expression.
- Therefore, **a `Class` cannot be free or bound**.
- Expressions such as `"Bound or free Class / Variable x"`, `"Bound Class x"`, or `"Free Class x"` are category errors and must **never** appear in documentation, tooltips, or symbol pages.
- Only **variables** (waiting to be substituted or bound within syntactic expressions) have free, bound, or binder occurrences.

---

## Fact 2: Strict Distinction Between Variable Sorts
There is a strict, non-interchangeable distinction between:
1. **`variable`** (`Variable` / `Name`): A syntactic identifier / variable-name token itself.
2. **`class`** (`Class`): A semantic collection in the domain of discourse (default type `Class`, predicated by conglomerates).
3. **`class variable`** (`x : Class`): A variable ranging over semantic classes (bound by `∀(x:Class)`, `{x | φ}`, etc., or occurring free/bound inside a formula or class expression).
4. **`variable-name variable` / `variable variable`** (`v : Variable` / `x : Name`): A metavariable in the `+1` meta-theory ranging over syntactic variable names (e.g., `x` in `FFI(t, x, 𝛗)` or `NFV(X, x, 𝛃)`).
5. **`class expression variable` / `class variable variable`** (`t : Class.Expression` / `k : Class.Expression`): A metavariable ranging over syntactic class expressions (`Class.Expression`).
6. **`formula variable`** (`𝛂, 𝛃, 𝛄, 𝛗, 𝛙, 𝛘 : Fm`): A metavariable ranging over syntactic formulas (`Fm = Bool.Expression`).
7. **`type variable`** (`A, B, X : Type`): A metavariable ranging over conglomerate types (`Type = Prop = (Class → Bool)`).
8. **`context variable`** (`Γ, G : Ctx`): A metavariable ranging over typing/hypothesis contexts (`Ctx`).

---

## Fact 3: Binders vs. Bound Occurrences vs. Free Occurrences
1. **Binder occurrence**: The variable occurrence at the binding site itself — e.g., the single `x` in `#DefEmptySet` `(∅ = {x | ⊥})`, or `x` immediately after `∀`, `∃`, `!`, `∃!`, `ι`, `τ`, `ε`, `{`, or `let` before `|`, `:`, `.`, or `=` — is **neither a bound usage occurrence nor a free occurrence; it is a binder**.
2. **Visual appearance of binders**: Binders must visually look like bound variables (rendered in the bound-variable color, light yellow `BOUND_OBJ_VAR_COLOR` / `ansi-light-yellow`).
3. **Hover tooltip of binders**: When the cursor hovers over a binder, the tooltip text (`title="..."`) must be identical to that of a bound variable of the same sort, with the string `" (binder)"` concatenated to the end:
   - Binder occurrence of class variable `x` (as in `#DefEmptySet` `(∅ = {x | ⊥})`): `"Bound class variable x (binder)"`
   - Bound occurrence of class variable `x` inside the scope: `"Bound class variable x"`
   - Free occurrence of class variable `x`: `"Free class variable x"`

---

## Fact 4: Metalevels of Formulas (`0`) vs. Side Conditions (`1`) and Yellow Metalevel Badges
1. **Different Metalevels**: A formula has a different metalevel than its side condition (and typing judgements):
   - The **formula** itself lives in the **"`+0` prefixes meta-" theory** (metalevel **`0`**).
   - Its **side condition** (and typing/hygiene judgements such as `FFI(...)`, `NFV(...)`, `(t : X)`, `(x : Variable)`) lives in the **"`+1` prefix meta-" theory** (metalevel **`1`**).
2. **Yellow Metalevel Number Badge**: Every printed formula (and every printed side condition / judgement) must have a small yellow metalevel number (`0` for the formula in `+0` theory, `1` for its side condition in `+1` theory) displayed next to it as a visual hint of its metalevel.

---

## Fact 5: `"SML Kernel AST"` Constructor Name vs. Obelisk `"Scheme of Types"`
1. **`SML Kernel AST` row**: In Variant 1 (`newchecker.ML`), the `"SML Kernel AST"` row of an entry must display **only** the name of the corresponding SML constructor from the `Prf_p` (or kernel AST) datatype — e.g., `PA1_prf` for `1.01 A01 #AxmPropWeakening #label-a01` — and **nothing more**.
   - Specifically, `PA1_prf .. PA13_prf` are constructors of `Prf_p` in `program/types/typetheory.ML` and `program/newchecker.ML`; in SML, applying `PA1_prf` to its arguments constructs a value of type `Prf`.
2. **`Scheme of Types` row**: The explicitly typed formula `(⟦[𝛂@Fm.Expression]⟧→(⟦[𝛃@Fm.Expression]⟧→⟦[𝛂@Fm.Expression]⟧))` is a **"Scheme of Types"** of the Obelisk programming language being created, which can be proven/inhabited by that constant (in Obelisk, `A1` with arguments creates a polymorphic object of that type scheme). It must be displayed in its own dedicated `"Scheme of Types"` row, never conflated with the SML constructor name in `"SML Kernel AST"`.

---

## Fact 6: Dedicated Personal Symbol Pages per Symbol
- Different symbols must have **different personal symbol pages** (`generated/symbols/*.html`), with only two exceptions:
  1. **Dual symbols**, such as paired parentheses, brackets, and multi-token delimiters (`( )`, `[ ]`, `{ | }`, `‹ ›`, `⟦ ⟧`, `⦃ ⦄`, `⦇ ⦈`, `⟨ ⟩`, `let .. in`, `IF .. THEN .. ELSE .. FI`).
  2. **Alphabet letters used as variables** (grouped under `symbols/variables.html` for Latin variables and `symbols/formula-metavariables.html` for Greek formula metavariables).
- All other distinct symbols, constants, sorts, binders, and predicates (such as `FV`, `FFI`, `NFV`, `Fresh`, `Variable`, `Expression`, `Name`, `Bool`, `Prop`, `Prf`, `LCEWIP`, `[]`, `,`, `.`, `/`, `Model`, `0`, `1`, `2`, `3`, `𝘛`, `𝘍`, `𝘌`, `𝘘`, `𝘞`, `values`, `τ`, `ε`, `=`, `≡`) must each have their own distinct symbol page.

---

## Fact 7: Pure SML Generation (`generated/` vs. `frozen/`)
- All HTML, LaTeX, Unicode, and symbol pages in `obeliskproofassistant.github.io/generated/` must be generated exclusively by running the Standard ML scripts in `set_theory_prover/program/` (`html_generator.ML`, `symbol_pages.ML`, `nbg_html_generator.ML`, `export_theory_db.ML`).
- Never hand-edit or Python-post-process files in `generated/`, and never use CSS/JS toggles to fake or swap formula tokens.
