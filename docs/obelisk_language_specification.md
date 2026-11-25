# The Obelisk Dependent Functional Language Specification

## 1. Architectural Philosophy: Why SML Syntax with Value-Dependent Types?

Obelisk provides a concrete functional programming language with syntax directly reminiscent of **Standard ML**, extended with full **value-dependent types**:
- **Types depending on other types**: Parametric polymorphism (e.g. `List A`, `Option A`).
- **Types depending on values**: Dependent types (e.g. `Vec A n` where $n : \text{Nat}$ is an integer value; `Id A x y` where equality is indexed by values $x$ and $y$; `Pi (x : A) -> B(x)` where the return type varies with input value $x$).
- **Pure Compile-to-Check Principle**: The compiler does not generate runtime executable bytecode or machine binaries. Its sole purpose is **to check whether the source code compiles**. Successful compilation constitutes machine-checked mathematical proof that the terms inhabit their asserted dependent types.

---

## 2. Concrete Syntax (Grammar)

The grammar conforms to Standard ML conventions with dependent extensions:

```
Program ::= Decl*

Decl    ::= "val" Ident ":" Term "=" Term ";"
          | "fun" Ident Param* ":" Term "=" Term ";"
          | "type" Ident Param* "=" Term ";"

Param   ::= "(" Ident ":" Term ")"

Term    ::= "fn" "(" Ident ":" Term ")" "=>" Term
          | "let" "val" Ident ":" Term "=" Term "in" Term "end"
          | "Pi" "(" Ident ":" Term ")" "->" Term
          | "Sigma" "(" Ident ":" Term ")" "*" Term
          | "Id" Term Term Term
          | "{" Ident ":" Term "|" Term "}"
          | "pair" Term Term
          | "fst" Term
          | "snd" Term
          | "refl" Term
          | Term "->" Term
          | Term "*" Term
          | Term Term              (Application)
          | Ident | IntLit | "Nat" | "Set" | "Class" | "Prop" | "Type" [IntLit]
```

---

## 3. Example Programs in the Obelisk Language

### 3.1 Dependent Functions and Values in Types
```sml
(* Standard constant definition *)
val zero : Nat = 0;

(* Successor function *)
val one : Nat = succ 0;

(* Identity polymorphic function *)
fun id (A : Type) (x : A) : A = x;

(* Dependent function: return type depends on input value n *)
type Vec (A : Type) (n : Nat) = Type 0;

fun vcons (A : Type) (n : Nat) (x : A) (xs : Vec A n) : Vec A (succ n) =
  pair x xs;
```

### 3.2 Dependent Pairs (Sigma Types)
```sml
(* Dependent pair: second component type depends on first component value! *)
val my_vector : Sigma (n : Nat) * Vec Nat n =
  pair 0 (vcons Nat 0 42 vnil);
```

### 3.3 Propositional Equality Depending on Values
```sml
(* Equality type Id Nat u v is indexed directly by values u and v *)
val p_refl : Id Nat 0 0 = refl 0;

(* Modus Ponens deduction *)
fun mp (A : Prop) (B : Prop) (f : A -> B) (x : A) : B =
  f x;
```

### 3.4 Mathematical Theorems of NBG as Value-Dependent Programs
```sml
(* Class membership and identity *)
type In (x : Set) (Y : Class) = Prop;
type Eq (X : Class) (Y : Class) = Prop;

(* Extensionality: two classes with identical members are identical *)
val ax_extensionality :
  Pi (X : Class) -> Pi (Y : Class) ->
    (Pi (z : Set) -> (In z X -> In z Y) * (In z Y -> In z X)) -> Eq X Y =
  ext_witness;
```

---

## 4. Compiler Pipeline & Verification

The compiler modules are implemented in pure Standard ML 97 targeting CakeML:
1. [`program/dependent_syntax.ML`](file:///botworkspace/set_theory_prover/program/dependent_syntax.ML): Abstract syntax tree for dependent terms and declarations.
2. [`program/dependent_lexer.ML`](file:///botworkspace/set_theory_prover/program/dependent_lexer.ML): Tokenizer for SML keywords and dependent symbols.
3. [`program/dependent_parser.ML`](file:///botworkspace/set_theory_prover/program/dependent_parser.ML): Recursive descent parser producing typed declarations.
4. [`program/dependent_eval.ML`](file:///botworkspace/set_theory_prover/program/dependent_eval.ML): Evaluator and definitional conversion checker ($\beta$-reduction of terms inside types).
5. [`program/dependent_typechecker.ML`](file:///botworkspace/set_theory_prover/program/dependent_typechecker.ML): Bidirectional type checker for value-dependent types.
6. [`program/obelisk_compiler.ML`](file:///botworkspace/set_theory_prover/program/obelisk_compiler.ML): Top-level compiler driver emitting `CompileSuccess` or diagnostic `CompileError`.
7. [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML): Catalog of the MKTD2 theorems and proof programs, type-checked at load time.

---

## 5. PolyML Source Unfolding & Compilation Target

A core architectural tenet of Obelisk (as designed by Georgy Dunaev):
> *"A program written in a new language, should unfold itself as a big source code file for PolyML and then be compiled."*

1. **Unfolding Pipeline**: An Obelisk program (`.odl`) undergoes elaboration where high-level dependent expressions are unfolded into a single large Standard ML source file targeting PolyML.
2. **Repeating Pattern Elimination**: The unfolder abstracts repetitive AST injection wrappers (`EInject (HP ...)`, `EInject (HA ...)`), sequent context unwrapping, and formula entry boilerplates identified in `program/types/foundations.ML` and `program/newchecker.ML`.
3. **Pure Compile-to-Check**: The resulting PolyML source is passed to PolyML / CakeML strictly to verify that every theorem type is inhabited by a valid proof program, emitting zero runtime bytecode.
