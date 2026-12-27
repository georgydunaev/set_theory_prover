# The theory factory: a type theory from a category

`tools/theory_factory.py` reads a small category, given by objects, arrows and equations or with proofs of its laws, and writes a theory file (`.obt`) whose
rules hold in the presheaves on that category. Why this works, and what may come later:
[the plan](../want/plans/PLAN_13_THEORY_FACTORY.md). Examples: `program/obt/categories/`. Theorems and a computation over them:
`examples/obt/triangle.obt`, `examples/obt/symmetry.obt`. The theory of all simplexes is published as the system SimplexTT (`program/obt/simplextt.obt`).

```sh
python3 tools/theory_factory.py program/obt/categories/graph.cat --check
python3 tools/theory_factory.py --simplexes 2 -o program/obt/categories/simplexes2.cat
./obelisk extract examples/obt/triangle.obt corners
```

With `--check` the file is written only if the type checker accepts it.

## What goes in

    category Graph
    objects V E
    arrow s : V -> E
    arrow t : V -> E
    arrow r : E -> V
    equation r s = id
    equation r t = id
    theorem loop_twice : s r s r = s r

`r s` means r after s, and `#` begins a comment. A `theorem` is an equation that must follow from the others; the factory writes its
proof or refuses it. A name of the library `program/obt/std` cannot be used.

Refused, with a message and without a file:

- a category without objects, unknown or repeated names, arrows that do not compose, an equation between arrows with different ends;
- equations that do not become confluent rules within the limits at the top of the tool. Another order of the arrows may help;
- a finite category with more arrows than the limit there: its check in the model would take too long.

## A category with proofs

The input may also be a theory file. It declares `Ob`, `Hom`, `ident` and `comp`, and proves `left_id`, `right_id` and `assoc`; the exact form is
at the beginning of `tools/proved_category.py`. This is the way for infinite categories, because one proof by induction is about all objects.

```sh
python3 tools/theory_factory.py program/obt/categories/simplexes.obt
```

- `numbers.obt`: the natural numbers with one arrow m -> n if m is at most n.
- `simplexes.obt`: the simplexes of all dimensions. A monotone map is written as a word of the steps `skip` and `hit`, so composition
  computes.

The written file begins with theorems `holds_...`: each rule of the theory, read in the presheaf model, follows from a law of the category. The
type checker checks them, so a law that is not proved is found there. `holds_faithful` says that two arrows with the same action in the model are
equal. The theorems behind them, for every category at once and with the lemma of Yoneda, are in `program/obt/std/presheaf.obt`.

Refused: axioms, constants without a rule, functions that miss a case or are not known to end, and a type with a constructor for another type.
Assumed: the other rules of the types that the input declares. The comment of the written file names these types.

The theory has one family of types `(y c)` and one action `(act a b f x)`. If the input proves that an object is terminal, its type gets the
element `point` and an induction rule.

**A law that is proved does not compute.** The rule for identities looks for the word `ident`. For an arrow that only computes to an identity, and for
laws that need induction, one applies a theorem (`act_ident`, and `fold_face` in `simplextt.obt` as an example). For the same reason the type checker
warns that the two rules of `act` may disagree: in the model both answers are equal, by `left_id`.

## What comes out of a presentation

- For each object a type, for each arrow a function, and computation rules. For a path of arrows `r s` the term is `(r (s x))`.
- For each equation of the input a theorem `equation_N`, so no equation gets lost.
- For a terminal object T one constructor `T_point` and an induction rule `T_rec`: `T_point` is the only element. The other types get
  closed elements from it, such as the ends `(s V_point)` and `(t V_point)`.
- A comment with what is known about the category and what the run checked.

**Equations at a terminal object.** Every arrow into T computes to `T_point`. Then `(r (s x)) = x` cannot be a computation rule for a
variable x of T: the left side is already `V_point`. The factory proves such an equation by induction on T. So `r s = id` of the
graphs, and the identities of the simplexes that begin at the point, are theorems, but do not hold by computing alone. For the simplexes
this cannot be otherwise as long as the closed corners stay as they are: if all identities held by computing for a variable x of D0, then
`(d1_1 x)` and `(d1_1 D0_point)` would be equal by computing, by the two ways to compute `(s1_0 (d2_2 (d1_1 x)))`.

**A terminal object without a constructor.** If p and q are different arrows from T, but `p e = q e` for the arrow e from an object a to T, then
T gets no constructor. With it both sides would compute to closed elements that are equal only if a has an element, and no computation
rule says that. The comment names p and q.

**An element with a name of its own.** If an arrow k goes through T, but the element that it gives can be written only with k itself, then
the element becomes a constant, such as `c_point_1`.

## What is guaranteed, and by what

| Claim | By |
|---|---|
| The rules are well typed, and the theorems follow from them; so every equation of the input follows from the rules | the type checker (`./obelisk compile`, or `--check`) |
| Every generated rule holds in the presheaf model, at every object and for every element; the functions are natural; `Empty` has no closed element | the factory, for a finite category, in every run |
| Finite or not | the factory: it looks for a cycle in the automaton of the paths that no rule fits |
| Every critical pair of the computation rules has a common form | the factory, in every run |
| Computing by these rules ends | on paper, in the comment of `TermRules`; the termination checker does not decide it for the simplexes |
| Excluded middle, where the comment says that it holds or not | the factory decides whether every arrow has an inverse; that this decides excluded middle is on paper |
| The rules of the library `std/` hold in every category of presheaves | on paper (Hofmann, cited in the plan) |
| The induction rule of a type with one element holds | the factory counts the elements; the rest is on paper |
| For an infinite category given by a presentation: the rules hold in the model | on paper: each rule follows from the equations by the completion |
| For a category with proofs, finite or not: its laws, and the rules of `y` and `act` in the model | the type checker (`holds_...`), from the rules of the types that the input declares |
| For a category with proofs: the induction over `point`, for families that fit the restrictions | the type checker at each stage (`holds_point`); the rest is on paper |

The check in the model reads the written file again and lists the arrows from the equations alone, by the method of Todd and Coxeter. It
does not use the rewriting rules that it tests. The comment of `Model` says what it shares with the rest of the tool.

## Limits

- **Sound, not complete.** More holds in the presheaves than follows from the rules. For example, in the presheaves on Graph the only
  closed elements of E are `(s V_point)` and `(t V_point)`, and no rule says so.
- **No HoTT.** These are presheaves of sets: there is no univalence, and proofs of equality are unique in the model.
- **Programs.** A function from the type of an object to numbers, truth values or strings is constant in the model, because these are the
  same set at every object (on paper). So no text that a program prints can depend on such an element. What computes are the
  elements themselves: `corners` in `triangle.obt` are the ends of the three edges, and six terms compute to three corners.
- **The model of functions.** Presheaves of functions are equal if they have equal values, which `std/` cannot prove without function
  extensionality. So the model of the types `(y c)` is checked, that of all of `std/` is on paper.
- **Two theories at once.** Two generated files cannot be used together: both have a theorem `equation_1`, and nothing was checked
  about a common model.
