# Formulas are types, proofs are terms

In MKTD3 a formula is a type, and a proof of it is a term of that type. This page shows what that means for true and for
false formulas. The examples are from
[true_and_false_mk_guide.mktd3](https://github.com/georgydunaev/set_theory_prover/blob/main/examples/true_and_false_mk_guide.mktd3);
check the file with `./obelisk compile examples/true_and_false_mk_guide.mktd3`. The page explains the design. It does not prove
that the checker is correct.

## Naming a formula proves nothing

```
formula EmptyHasNoElements = forall (z:Class). z in Nothing -> Bot;
formula False_RussellIsSet = isSet(Russell);
formula False_UnivInUniv   = AllSets in AllSets;
```

`Nothing` is the empty class, `AllSets` the class of all sets, `Russell` the class { x | x ∉ x }, and `Bot` the false formula. The
first formula is true, the other two are false. All three are correct declarations, because each only names a type. If the theory is
consistent, a false formula is a type without elements.

Using the name of a formula as if it were a proof is an error:

```
theorem bad_1 : isSet({ x | x in x -> Bot }) = False_RussellIsSet;
--> TypeError: Cannot use formula definition 'False_RussellIsSet' as a proof term!
```

## A theorem has a term

```
theorem thm_empty_no_elements (z : Class) (hIn : z in Nothing) : Bot =
  snd(elim_in(hIn));
```

Here `hIn` is a proof that z is in the empty class { x | Bot }. From it `elim_in` makes a proof of "z is a set, and Bot", and `snd`
takes the second part. The checker infers the type of the term and compares it with the statement.

## How the paradox of Russell is avoided

The class { x | x ∉ x } exists, but it is not a set; the file proves this as `thm_russell_not_set`. A quantifier says whether it ranges
over sets or over all classes, and the checker refuses a class where a set is needed:

- **In an existence proof.** The class of Russell is no witness for `exists (y:Set). …`.
- **In an instance.** A statement about all sets cannot be applied to a class that is not known to be a set.
- **In a comprehension.** To show that X is in { x | φ(x) }, one has to prove that X is a set, and φ(X).

Part III of the file lists six such attempts with the messages of the checker.

Pairs of proper classes are no problem here, because [Dunaev pairs](DUNAEV_PAIRS.md) exist for all classes.
