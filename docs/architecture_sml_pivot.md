# Architecture Specification: The SML Pivot & NBG Propositions-as-Types Compiler

## 1. Why Standard ML and Not Python?

Python is fundamentally unsuited for a trusted proof assistant kernel and formal language development for several critical reasons:
1. **Lack of Static Typing & Soundness Guarantees**: Python's dynamic type system cannot enforce compile-time proof invariants. Type errors in Python manifest at runtime, creating vulnerabilities in a proof assistant's Trusted Computing Base (TCB).
2. **The LCF Principle & CakeML Heritage**: Obelisk is designed as an abstract metaprogramming layer on top of **CakeML**—the formally verified Standard ML implementation whose compiler is proven correct down to machine code. Using Standard ML ensures that proofs and programs inherit end-to-end mathematical verification down to hardware silicon.
3. **Parametric Modules & Functors**: Standard ML provides expressive module systems (signatures, structures, functors) that enable strict separation between the trusted kernel, proof checkers, and untrusted tactic heuristics.

---

## 2. Morse-Kelley (MK) Propositions-as-Types: Compiling to Check, Not to Execute

In the Obelisk class theory compiler ([`program/nbg_compiler.ML`](file:///botworkspace/set_theory_prover/program/nbg_compiler.ML)), we establish a direct Curry-Howard isomorphism for **Morse-Kelley (MK) Impredicative Class Theory**:

$$\text{Mathematical Theorems of Morse-Kelley} \iff \text{Types}$$
$$\text{Formal Proofs} \iff \text{Well-Typed Expressions}$$

### 2.1 The Foundational Synthesis: MK and Higher-Order Logic
A common question in the literature is why the original Obelisk demonstration was subtitled `Variant: higher-order logic`.
In Morse-Kelley class theory, the class comprehension schema:
$$\exists X.\ \forall z.\ \Big( z \in X \iff \text{Set}(z) \land \phi(z) \Big)$$
permits the formula $\phi$ to quantify over **arbitrary proper classes**. Because classes represent arbitrary collections of sets, quantification over classes provides the full proof-theoretic strength of second-order and higher-order logic over sets. Thus, Obelisk achieves higher-order expressive power while retaining the simplicity of first-order sequent calculus deduction without type-theoretic paradoxes. Von Neumann–Bernays–Gödel (NBG) set theory is the conservative predicative sub-theory where $\phi$ is restricted to set quantifiers.

### 2.1 The Core Compilation Principle: Check Only, Bytecode is Never Produced
The compiler compiles **not to execute machine instructions or generate bytecode**, but strictly **to check whether the program compiles** (i.e. whether the proof object type-checks):
- **The Semantics is Non-Computational:** Obelisk formalizes classical set theory with the Axiom of Global Choice (`ax_global_choice`) and full classical logic. Its semantics is declarative, not constructive/computational.
- **Why Choice is Mandatory:** As stated by the author: *"Technically it may be computational if without choice axiom. But we need choice, we need everything classical."* Classical set theory fundamentally requires Choice and Classical Logic. Choice functions are non-constructive oracles without computational step rules; proof terms are static derivation witnesses, never evaluated as runtime code.
- **Zero Bytecode Emission:** Bytecode is **never produced**. There is no bytecode VM, no JIT, and no binary execution target.
- **Input**: A proof expression $e$ representing reasoning steps.
- **Type Checker**: Derives or checks the type $\tau = \text{typeCheck}(\Gamma, e)$.
- **Output**:
  - `CompiledTheorem { theorem = tau, ... }`: The expression successfully compiled, meaning theorem $\tau$ is mathematically proven.
  - `CompilationFailure msg`: The expression failed to compile, indicating a flawed proof step or invalid deduction.

### 2.2 1-to-1 Correspondence: NBG Formula $\to$ Compiler Type

| NBG Mathematical Formula | Compiler Type Constructor in `program/nbg_compiler.ML` |
| :--- | :--- |
| Set Membership $x \in Y$ | `TIn (x, Y)` |
| Class Identity $X = Y$ | `TEq (X, Y)` |
| Sethood Predicate $\text{Set}(x) \iff \exists Y.\ x \in Y$ | `TSet x` |
| Implication $A \implies B$ | `TArrow (A, B)` |
| Conjunction $A \land B$ | `TProd (A, B)` |
| Disjunction $A \lor B$ | `TSum (A, B)` |
| Falsehood / Contradiction $\bot$ | `TBottom` |
| Negation $\neg A \equiv A \implies \bot$ | `TArrow (A, TBottom)` |
| Universal Quantification $\forall X : \text{Sort}.\ P(X)$ | `TPi ("X", Sort, P)` |
| Existential Quantification $\exists X : \text{Sort}.\ P(X)$ | `TSigma ("X", Sort, P)` |

---

## 3. Native Standard ML Roadmap (TKT-386 to TKT-400)

All core proof checking, unification, and deduction logic is consolidated within native Standard ML (`.ML`), establishing CakeML as the sole compilation and verification target for Obelisk.
