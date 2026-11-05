# Draft Proposal: Decoupling Semantics & Surface Notation Across Obelisk Variants (`MKTD1` vs. `MKTD2`)

> [!IMPORTANT]
> **Status: Draft for Review Only (No Invasive Refactoring Executed Yet)**
> Per your instruction (*"Write it, but don't act on it, i want to read it first"*), this document analyzes the exact root cause of the `(true:Bool)`, `(⊤:Fm)`, and `(⊤:Bool)` ambiguity in the current SML codebase and proposes the cleanest, least-invasive architecture for decoupling semantics and user-configurable notation across variants.

---

## 1. Diagnosis: Why `(true:Bool)`, `(⊤:Fm)`, and `(⊤:Bool)` Currently Appear in the Codebase

An audit of [typetheory.ML](file:///ramdisk/set_theory_prover/program/types/typetheory.ML), [foundations.ML](file:///ramdisk/set_theory_prover/program/types/foundations.ML), [newchecker.ML](file:///ramdisk/set_theory_prover/program/newchecker.ML), and [html_generator.ML](file:///ramdisk/set_theory_prover/program/html_generator.ML) reveals three places where truth values and formulas interact differently:

| Location in Codebase | Current Representation | How It Prints Today | Why It Happened |
| :--- | :--- | :--- | :--- |
| **1. Kernel AST (`typetheory.ML` & `newchecker.ML`)** | `TpTop` and `TpBot` are constructors of `Truth_p`, injected into `Truth.Expression` (`= Truth_Expre sion`) via `EInject (HP TpTop)`. | `⊤` and `⊥` | In `typetheory.ML`, the semantic sort `TTruth` is printed as `Bool`, and its expression sort `TTruth_Expression = UExpression TTruth` is printed as `Fm` (`= Bool.Expression`). Thus an **unquoted** formula `EInject (HP TpTop)` has kernel sort `Bool` (`(⊤:Bool)`), while a **quoted** formula `HQuote (EInject (HP TpTop))` (`‹⊤›`) has kernel sort `Fm` (`(‹⊤›:Fm)`). |
| **2. Text-Show Conditionals (`foundations.ML:3935, 3943`)** | `simple_if_then_else_def_entry_show` and `if_dep_def_entry_show` use `DShow` with hardcoded strings `"true"` and `"false"`. | `simple_if(Tₑ, true, t₁, t₂)` and `Tₑ(true)` in raw `DShow` | Written as informal ML-style boolean literals `(true:Bool)` and `(false:Bool)` inside `print_endl` strings. |
| **3. Structured HTML Conditionals (`html_generator.ML:1258, 1264`)** | `extract_formula_and_side` renders `simple_if` and `ifᵈₑₚ` using `⊤` and `⊥` for the `b:Bool` arguments. | `simple_if(Tₑ, ⊤, t₁, t₂)` and `Tₑ(⊤)` where `b:Bool` | Unifies the inhabitants of `Bool` with `TpTop` (`⊤`) and `TpBot` (`⊥`), creating `(⊤:Bool)` and `(⊥:Bool)`. |

---

## 2. Explicit Semantic Architecture of Each Proof Assistant Variant

To eliminate all ambiguity, we decouple the **Semantic Ontology** of the two proof assistant architectures (`MKTD1` vs. `MKTD2`) from their **Surface Notation Profiles**.

```mermaid
flowchart TD
  subgraph MKTD1["Variant 1: MKTD1 (Two-Level Reflective Hilbert/Sequent Kernel)"]
    Sem1["Semantic Level (Values / Denotations)<br/>• Class : Universal Conglomerate (λ(C:Class). ⊤)<br/>• Bool : 2-Element Truth-Value Conglomerate {true, false}<br/>• Type : Predicates on the Conglomerate of All Classes"]
    Syn1["Syntactic / Reflected Level (.Expression)<br/>• Class.Expression : Object-Language Class Terms (k, t)<br/>• Fm (= Bool.Expression) : Object-Language Formulas (𝛂, 𝛃, 𝛗, 𝛙)<br/>• Variable / Ctx / Theory / Stmt / Prf"]
    Sem1 -- "Quotation ‹e›" --> Syn1
    Syn1 -- "Antiquotation / Evaluation ⟦u⟧" --> Sem1
  end

  subgraph MKTD2["Variant 2: MKTD2 (Higher-Order Curry-Howard Dependent Type Kernel)"]
    CH["Propositions-as-Types Level<br/>• Class : Default Object Type of Classes<br/>• Prop : Universe of Propositions (Formulas as Types)<br/>• Proof Terms p : A (where A : Prop)<br/>• Dependent Π(x:A), B(x) & Σ(x:A), B(x)"]
  end
```

### 2.1. Variant 1 (`MKTD1` — Two-Level Reflective Class & Metatheory Kernel)
In `MKTD1` ([typetheory.ML](file:///ramdisk/set_theory_prover/program/types/typetheory.ML), [foundations.ML](file:///ramdisk/set_theory_prover/program/types/foundations.ML), [newchecker.ML](file:///ramdisk/set_theory_prover/program/newchecker.ML)):
1. **Terms denote Classes; Types denote Conglomerates**:
   - Every first-order object term denotes a **class** (`: Class`). Sets are those classes `x : Class` satisfying `x set ⟷ ∃(Y:Class)(x ∈ Y)`.
   - Every type `A : Type` denotes a **conglomerate** (a predicate on the conglomerate of all classes). In particular, `Class` is the constant-true predicate `λ(C:Class). ⊤`.
2. **Two Distinct Propositional Layers (`Bool` vs. `Fm = Bool.Expression`)**:
   - **`Bool` (Semantic Truth Values / Unquoted Meta-Assertions)**:
     - The semantic 2-element truth-value type (`TTruth` in SML).
     - Used for semantic truth-functional branching (`b : Bool` in `simple_if` and `ifᵈₑₚ : Π(Tₑ : Bool → Type), Π(b : Bool), ...`) and unquoted top-level truth evaluations `⟦𝛙⟧ : Bool`.
   - **`Fm` (`= Bool.Expression`, Syntactic Formula ASTs)**:
     - The type of syntactic formula expressions (`TTruth_Expression = UExpression TTruth` in SML).
     - Greek formula variables (`𝛂, 𝛃, 𝛄, 𝛗, 𝛙, 𝛘`) always have type `Fm` (`= Bool.Expression`).
     - Syntactic hygiene and reflection operations (`FV(𝛙:Fm)`, `FFI((t:X.Expression), x, (𝛗:Fm))`, `NFV(X, x, (𝛃:Fm))`, `Enc`, `𝘞, Γ ⊢ 𝛗`) are **exclusively defined on syntactic `.Expression` types (`Fm`, `Class.Expression`)**, never on semantic `Bool` or `Class`.
   - **The Bridge (`‹...›` and `⟦...⟧`)**:
     - **Quotation** `‹e›` takes a `Bool` assertion `e` and produces a syntactic formula `‹e› : Fm` (`Bool.Expression`).
     - **Antiquotation / Evaluation** `⟦𝛙⟧` takes a syntactic formula `𝛙 : Fm` and splices/evaluates it as a `Bool` assertion `⟦𝛙⟧ : Bool`.

### 2.2. Variant 2 (`MKTD2` — Higher-Order Curry-Howard Dependent Type Kernel)
In `MKTD2` ([higher_order_assistant.ML](file:///ramdisk/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML), [verified_theorems.ML](file:///ramdisk/set_theory_prover/program/verified_theorems.ML)):
1. **`Prop` (Propositions-as-Types Universe)**:
   - Logical formulas `A, B : Prop` are types whose inhabitants `p : A` are constructive or classical proof terms ($\lambda$-combinators).
   - `⊤ : Prop` (`Unit` / `True` proposition) is inhabited by the canonical proof witness `tt : ⊤` (or `ax_A13 : ⊤`).
   - `⊥ : Prop` (`Empty` / `False` proposition) has elimination `⊥ → A` (`thm_A11`).
2. **`Bool` (Decidable Computation Booleans, Distinct from `Prop`)**:
   - `Bool` is the 2-element data type inhabited by `true : Bool` and `false : Bool`, eliminated by `simple_if` and `ifᵈₑₚ`.

---

## 3. Three Candidate Resolutions for `⊤ / ⊥` vs. `true / false` (Which Requires the Least Fixes?)

We compare the three ways to resolve the `(true:Bool)` vs. `(⊤:Fm)` vs. `(⊤:Bool)` ambiguity:

| Option | Rule for `Bool` | Rule for `Fm` (`MKTD1`) / `Prop` (`MKTD2`) | Scope of Codebase Changes Required |
| :--- | :--- | :--- | :--- |
| **Option 1 (Recommended — Least Fixes, Zero Kernel Breakage): Level-Aware Canonical Constants + Notation Profile** | In the kernel AST (`Truth_p`), `TpTop` and `TpBot` are the canonical 0-ary truth constants. When typed as computational `Bool` arguments (in `simple_if` and `ifᵈₑₚ`), they can be displayed either as `⊤, ⊥ : Bool` (Logical Profile) or `true, false : Bool` (Semantic/ML Profile). | In `Fm` (`= Bool.Expression`) and `Prop`, logical truth and falsity are written `⊤` and `⊥` (with `‹⊤› : Fm` when explicitly quoted, and `⊤` inside formula schemas `A11: ⊥ → 𝛂`, `A13: ⊤`, `D1: (∃(K:Class)⊤)`, `𝒱 = {x \| ⊤}`). | **Minimal (~20 lines in SML)**: Unify `foundations.ML:3935,3943` (`DShow`) with `html_generator.ML:1258,1264` via a single SML constant pair `(sBoolTrue, sBoolFalse)` controlled by a Notation Profile flag. |
| **Option 2 (Strict Lexical Split: `true, false : Bool` vs. `⊤, ⊥ : Fm`)** | Strictly print `true` and `false` whenever the sort is `Bool` (`simple_if(Tₑ, true, t₁, t₂)` and `Tₑ(true)`). Never write `⊤:Bool`. | Strictly reserve `⊤` and `⊥` for `Fm` (`Bool.Expression`) and `Prop`. | **Small (~35 lines in SML)**: Change `html_generator.ML:1258,1264` and `symbol_pages.ML` so `simple_if` and `ifᵈₑₚ` use `true` and `false` (matching `foundations.ML:3935,3943`), and add `true`/`false` to `word_symbols`. |
| **Option 3 (Full AST Sort Split in `typetheory.ML`)** | Introduce a separate `Bool_Val` datatype (`BTrue \| BFalse`) completely disjoint from `Truth_p` (`TpTop \| TpBot`). | `TpTop` and `TpBot` only exist inside `Fm`. | **Large (~400+ lines across `typetheory.ML`, `foundations.ML`, `newchecker.ML`)**: Breaks existing AST injections where `Truth.Expression` is shared between object formulas and meta-formulas. |

---

## 4. Recommended Path Forward (Combining Option 1 & Option 2 with User-Selectable Notation Profiles)

To achieve **100% precision with minimal code churn** while respecting that *"sometimes people like their own notations"*:

1. **Semantic Invariant (Fixed Across All Notations)**:
   - **Syntactic Formulas (`Fm = Bool.Expression`)**: Governed by propositional axioms `A01`–`A13` and syntactic operators `FV(𝛙:Fm)`, `FFI((t:X.Expression), x, (𝛗:Fm))`. Greek letters `𝛂, 𝛃, 𝛄, 𝛗, 𝛙, 𝛘` **always** have type `Fm`.
   - **Semantic Truth Values (`Bool`)**: The 2-element domain of truth values resulting from evaluating a formula (`⟦𝛙⟧ : Bool`) or branching in `simple_if` / `ifᵈₑₚ` (`b : Bool`, `Tₑ : Bool → Type`).
   - **Propositions-as-Types (`Prop` in `MKTD2`)**: The Curry-Howard universe of propositions in Variant 2 where proofs are $\lambda$-terms (`p : A`).

2. **Default Disambiguated Notation (Option 2 + Option 1 Toggle)**:
   - By default, distinguish:
     - **`⊤, ⊥`** for **Logical Verum & Falsum** in formulas/propositions (`A11: ⊥ → 𝛂`, `A13: ⊤`, `D1: (∃(K:Class)⊤)`, `∅ = {x | ⊥}`, `𝒱 = {x | ⊤}`), and
     - **`true, false : Bool`** (or `⊤_Bool, ⊥_Bool`) for **computational boolean values** passed to `simple_if(Tₑ, true, t₁, t₂)` and `ifᵈₑₚ(true, t₁, t₂)` / `Tₑ(true)` (bringing `html_generator.ML` into 100% agreement with `foundations.ML:3935,3943`!).
   - Provide a **Notation Profile Selector** (in SML and in the web UI header) supporting:
     - **Profile A (Strict Disambiguated — Recommended Default)**: `true, false : Bool` for boolean values in `simple_if`/`ifᵈₑₚ`; `⊤, ⊥` for logical formulas (`Fm` / `Prop`); `Fm` for `Bool.Expression`.
     - **Profile B (Unified Logical Symbolism)**: `⊤, ⊥` used for both `Fm` and `Bool`.
     - **Profile C (Explicit Reflection Names)**: Writes `Bool.Expression` instead of `Fm`, and `Class.Expression` explicitly on all quoted terms.

---

## 5. Questions for Your Review Before We Act on This Draft

1. **Between Option 1 (Unified `⊤, ⊥` with a Notation Profile toggle) and Option 2 (`true, false : Bool` in `simple_if` / `ifᵈₑₚ` vs. `⊤, ⊥ : Fm` in logical formulas), which default do you prefer?**
2. **In `MKTD1` unquoted axioms (like `A11: ⊥ → 𝛂` and `A13: ⊤`), should `⊤` and `⊥` be documented as having type `Fm` (as schematic formula constants) while `⟦⊤⟧` / `true` has type `Bool`?**
