# PLAN 13: a factory of type theories, from a category to a theory file

Input: a small category, given by objects, arrows and equations. Output: a theory file (`.obt`) that the type checker
accepts, whose rules hold in the presheaves on that category. Decided by the operator: the base is the library `std/` (no
axioms), the input is a presentation, and for finite categories the factory checks the generated equations in the model.

## The mathematics

A presheaf on C is a functor from the opposite of C to sets. For every small C, the presheaves on C are a model of dependent type theory with functions,
pairs, equality, numbers and lists (M. Hofmann, *Syntax and semantics of dependent types*, 1997). So "every category gives a type theory" is right, with
these additions:

1. **The common rules are the same for every C.** What depends on C are new constants: for each object c a type, the
   representable presheaf y(c); for each arrow f : a -> b a function y(a) -> y(b); for each equation of arrows an equation of functions.
2. **A model is not yet a theory.** More holds in the presheaves on C than the generated rules say. The factory promises
   soundness (what is proved holds in the model), not completeness.
3. **Consistency needs one object.** In the presheaves on a category with an object, `Empty` has no element. On the category
   without objects every type has exactly one element, also `Empty`; this input is refused.
4. **Excluded middle** holds in the presheaves on C exactly if every arrow of C is invertible. The factory reports it.
5. **Different categories can give the same presheaves**: C and C' do exactly if they agree after all idempotents are split. The objects
   [1], [2], ... of the simplex category give the same presheaves as [0], [1], [2], ...
6. **This does not give HoTT.** In presheaves of sets, proofs of equality are unique. The simplex category gives a directed
   interval. HoTT needs more structure: types with a filling operation. Univalence does not hold for all presheaves of sets.

## Input

One text file for each category, for example the reflexive graphs, which are the simplexes up to dimension 1:

    category Graph
    objects V E
    arrow s : V -> E
    arrow t : V -> E
    arrow r : E -> V
    equation r s = id
    equation r t = id

`r s` means r after s. The simplexes are given up to a chosen dimension.

## Output

- For each object a `Type` block with a Formation rule and **no elimination rule**: y(c) also has elements that are not made
  by the arrows (its generic element), so an induction over the arrows would be false.
- For each arrow a function, and for each equation a computation rule. The equations are oriented (longer to shorter, then
  by a fixed order) and completed (Knuth-Bendix) up to a limit. If the rules do not become confluent within the limit, the input is refused.
- For a terminal object, y(c) has exactly one element. The factory finds a terminal object of a finite category and gives its type
  one constructor and an induction rule, so that the other types get closed elements, such as the two ends of the interval.
  Every arrow into it computes to the constructor. An equation between arrows from it is therefore a theorem, proved by the induction rule,
  not a computation rule. If two arrows from it become equal after the arrow into it from some object, it gets no constructor
  (`docs/explain/THEORY_FACTORY.md`).
- A comment at the beginning with what is known: finite or not, excluded middle or not, terminal object, what was checked.

## The check in the model

For a finite category the factory lists all arrows as normal forms. It checks associativity and identities, that every
generated function is a natural map of presheaves, that every generated rule holds at every object, and that `Empty` has no
element. An error in the orientation or completion shows here, independently of the type checker.

## Examples

| Category | Meaning of a type |
|---|---|
| one arrow 0 -> 1 | a set and a map from it: two stages of knowledge |
| Graph | a graph with a loop at every vertex |
| simplexes up to dimension 2 | a graph with triangles |
| one object, one arrow g with g g = id | a set with a symmetry; excluded middle holds |

Refused: a category without objects; an equation between arrows with different ends; equations that do not become confluent.

## Later

1. The laws that say how elements of the representables meet, for example that of two points of the interval one is not after
   the other. They hold in every presheaf category (the inclusion of C is flat) and give the axioms of the interval in
   `program/obt/dihott.obt`. They speak of existence without a choice and do not compute as axioms.
2. The base HoTT, for presheaves of spaces.
3. The model of functions, pairs and equality in presheaves, formalised in a system with function extensionality, such as MKTD3.
   For the types and the action of a category this is done: the theorems `holds_...` of each written file.
4. Later (`program/obt/std/later.obt`) as a type former of the theory of the numbers, not only as a library.
