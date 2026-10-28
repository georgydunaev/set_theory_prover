# Dual CakeML & Poly/ML Compatibility Guide (`set_theory_prover`)

> **Architectural Standard**: All foundational logic, AST structures, proof checkers, and compilers in `set_theory_prover/` must be written in the portable Standard ML subset that compiles without error under both **CakeML** and **Poly/ML**.

---

## 1. Targeted Compiler Versions

| Compiler | Verified Version | Role | Key Constraints |
|:---|:---|:---|:---|
| **Poly/ML** | **v5.7.1** (installed) / **v5.8+** | Interactive REPL, developer workflow, rapid proof evaluation, and native HTML manual generation | High performance, full Basis Library, handles pragmas via session runners. |
| **CakeML** | **v2000+** (CakeML 2.1+) | End-to-end verified machine-code bootstrapping and formal proof certification | Pure functional SML'97 subset, monolithic source compilation, strict ASCII source encoding. |

---

## 2. The Shared SML'97 Dialect Rules

To ensure 100% cross-compilation between CakeML and Poly/ML, adhere to the following invariants:

### Rule 1: Zero Raw Non-ASCII Literal Bytes in Source Files
- Poly/ML 5.7.1 and CakeML both enforce strict 7-bit ASCII source encoding for string and character literals.
- **FORBIDDEN**: Direct UTF-8 byte literals in string constants (e.g. `val check = "✓";` or `val in_sym = "∈";` will fail with unprintable character errors).
- **REQUIRED**:
  - Use ASCII decimal escapes (e.g., `"\226\156\147"` or `"\226\136\136"`).
  - Use dedicated unicode definition structures such as `program/libs/unicodedefs.ML` (`sIn`, `sForall`, `sExists`, `sSubset`, `sEmptySet`).
  - Use standard HTML entities (`&isin;`, `&forall;`, `&exist;`, `&mdash;`, `&#8866;`) for web presentation.

### Rule 2: Isolation of Compiler-Specific Pragmas
- **FORBIDDEN** in library modules: `PolyML.use`, `PolyML.print_depth`, `PolyML.Compiler.*`, `PolyML.NameSpace.*`.
- **REQUIRED**:
  - Keep compiler-specific directives exclusively in outer session wrappers (`interactive.ML`, `botharness.py`).
  - Kernel and library code must consist solely of standard SML'97 declarations (`datatype`, `type`, `val`, `fun`, `structure`, `signature`, `functor`, `exception`).

### Rule 3: Monolithic Source Unfolding for CakeML (`dist/obelisk_unfolded.ML`)
- CakeML compilers process self-contained source units without relying on filesystem-dependent `use` directives.
- Use `python3 /botworkspace/set_theory_prover/tools/unfold_obelisk_to_polyml.py` to topologically sort and concatenate all modules into `dist/obelisk_unfolded.ML`.
- Both CakeML and Poly/ML compile `dist/obelisk_unfolded.ML` without external dependencies.

### Rule 4: Disciplined Basis Library Subset
- Restrict standard library calls to the pure, verified CakeML subset:
  - `Int`: arithmetic, comparison, `toString`.
  - `String`: `concat`, `concatWith`, `explode`, `implode`, `sub`, `size`, `isPrefix`.
  - `List`: `map`, `filter`, `foldl`, `foldr`, `exists`, `all`, `rev`, `length`, `@`.
  - `Option`: `isSome`, `valOf`, `getOpt`, `map`.
  - `TextIO`: `openOut`, `output`, `closeOut`, `stdOut`, `stdErr` (for I/O modules only; kernel remains purely functional).
- Avoid compiler-specific Basis extensions or unchecked imperative pointer equality (`=`).

### Rule 5: Pure Functional Invariance
- The core kernel (`Truth.Expression`, `Checker`, `NBGCompiler`) must evaluate purely functionally without global mutable state or unchecked reference cycles.
- Proof checking is a deterministic function: `val verify : Theory * ProofTerm -> Thm option`.

---

## 3. Dual-Notation Representation Standard (Typing vs. Membership)

When referring to classes, theories, and syntactic sorts in metatheory and documentation:

1. **Typing Judgment Notation (Metalanguage & Programming)**:
   - When viewing $\mathsf{Class}$, $\mathsf{Theory}$, $\mathsf{Fm}$, $\mathsf{Type}$ as types in a metalanguage:
     $$\forall(x : \mathsf{Class}),\quad \forall(A, B : \mathsf{Class}),\quad \forall(\mathcal{W} : \mathsf{Theory}),\quad \forall(\phi : \mathsf{Fm}),\quad \Pi(\alpha : \mathsf{Type})$$
   - This avoids Russell's paradox by ensuring $\mathsf{Class}$ is not an element of the object-universe.

2. **Membership Notation (Set/Class Collections)**:
   - When viewing $\mathsf{Class}$ or $\mathsf{Theory}$ as collections or universes:
     $$\forall(x \in \mathsf{Class}),\quad \forall(A, B \in \mathsf{Class}),\quad \forall(\mathcal{W} \in \mathsf{Theory}),\quad \forall(\phi \in \mathsf{Fm}),\quad \Pi(\alpha \in \mathsf{Type})$$

3. **Web Toggle Invariant**:
   - The interactive documentation (`manual.html`, `metatheory.html`, `manual_polyml.html`) provides a user-facing toggle button allowing the reader to switch between **Typing Mode** `(x : Class)` and **Membership Mode** `(x ∈ Class)` with zero page reloads and state persisted via `localStorage`.

---

## 4. Verification & Audit

Run the automated compatibility suite before pushing:
```bash
# 1. Verify PolyML foundations and native HTML generator
cd /botworkspace/set_theory_prover/program && /botworkspace/installed/poly -q --use newchecker.ML </dev/null
cd /botworkspace/set_theory_prover/program && /botworkspace/installed/poly -q --use html_generator.ML </dev/null

# 2. Verify monolithic unfolding for CakeML
python3 /botworkspace/set_theory_prover/tools/unfold_obelisk_to_polyml.py

# 3. Run CakeML & PolyML cross-compatibility unit tests
python3 -m unittest discover -s /botworkspace/set_theory_prover/tests -p "test_cakeml_compatibility.py"
```
