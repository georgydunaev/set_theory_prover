# Obelisk Proof Assistant Variants & Foundational Theories (`variants/`)

`MKTD1` and `MKTD2` are **not only two proof assistant variants**, but **two same-named theories that are fundamentally different in their nature**:

1. **`MKTD1`: The First-Order Axiomatic Sequent Calculus Theory (MKTD1)**
   - **Nature of the Theory**: An axiomatic, classical, first-order deductive theory in the Hilbert-Gentzen tradition.
   - **Primitive Judgments**: Sequents of the form `Γ ⊢ φ` (syntactic contexts `Ctx` deriving formulas `Fm`).
   - **Syntactic Stratification**: Rigorous separation of syntactic categories: class terms (`Class.Expression`), formulas (`Truth.Expression`), sequent assertions (`Stmt.Expression`), and explicit proof derivation trees (`Prf`).
   - **Truth & Provability**: Classical two-valued model-theoretic semantics and deductive derivability. Theorems are sequents paired with mechanical proof derivation objects (`type Thm = Stmt.Expression * Prf`).
   - **Comprehension & Sethood**: First-order class comprehension axiom producing class expressions `{x | φ(x)}`, where sethood is defined by membership in the universe `V` (`x ∈ V`).
   - **Implementation Entry Point**: `program/newchecker/all.ML` and `poly -q --use /botworkspace/set_theory_prover/variants/variant1_first_order/first_order_assistant.ML`.

2. **`MKTD2`: The Constructive Dependent Type Theory / Formulas-as-Types Theory (MKTD2)**
   - **Nature of the Theory**: An intensional constructive dependent type theory under the Martin-Löf / Curry-Howard isomorphism (Rocq/Coq-style).
   - **Primitive Judgments**: Typing and inhabitation judgments `p : A` (program `p` has type `A`).
   - **Logic as Type Theory**: Formulas *are* types (`Fm : Type`), and proofs *are* computational λ-terms / programs.
     - Implication $\varphi \longrightarrow \psi$ is the function space $\varphi \to \psi$.
     - Universal quantification $\forall(x:A), \varphi(x)$ is the dependent product type $\Pi(x:A), \varphi(x)$.
     - Existential quantification $\exists(x:A), \varphi(x)$ is the dependent sum type $\Sigma(x:A), \varphi(x)$.
     - Conjunction $\varphi \land \psi$ is the Cartesian product $\varphi \times \psi$.
     - Disjunction $\varphi \lor \psi$ is the disjoint sum / coproduct $\varphi + \psi$.
   - **Truth by Computation & Normalization**: Equality and validity incorporate definitional conversion ($\beta\eta$-reduction and computational normalization) alongside explicit deduction.
   - **Classes & Universes**: Classes are structured as predicates on classes or typed families within Grothendieck-Tarski universe hierarchies.
   - **Implementation Entry Point**: `program/nbg_compiler.ML`, `program/verified_theorems.ML`, and `poly -q --use /botworkspace/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML`.

### The Bidirectional Bridge (`VariantBridge`)
Both theories share the mathematical domain of Morse-Kelley class theory with Tarski Grothendieck universes and Dunaev Tagged Ordered Pairs (`MKTD`). The executable Standard ML module `program/variant_bridge.ML` translates formulas, class terms, and proofs between the 1st-order sequent calculus of `MKTD1` and the dependent type theory of `MKTD2`.
