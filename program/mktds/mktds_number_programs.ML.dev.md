# program/mktds/mktds_number_programs.ML, mktds_number_tree_programs.ML, mktds_number_calculus.ML, mktds_number_parts.ML, mktds_number_tables.ML, mktds_number_simulation.ML, mktds_number_functions.ML, mktds_natural_numerals.ML

Primitive recursion on trees (`mktds_tree_programs.ML`) and the usual primitive recursion on numbers give the same functions.

## What is proved

- `number_programs_are_tree_programs`: the usual functions are computed by programs on trees, with the list of the arguments as the input.
- `tree_programs_are_number_programs`: a program on trees is a usual function on the numbers of the trees, with the numbering `tree_numbers`.
- `primitive_recursion_on_numbers`: for functions from numerals to numerals both notions are the same. So the selector for the consistency of PA is primitive recursive
  in the usual sense (`selector_is_number_recursive`).

## The numbers

- `[WHY]` The numbers are the numerals 0, S(0), ... and not the members of ω. `tree_numbers` and `isPrimitiveRecursive(g, numerals)` speak of numerals, and `MKTDSArithmeticLaws`
  calculates with them. `mktds_natural_numerals.ML` proves that the numerals with 0 and S are a copy of ω.
- `[WHY]` The definition is not repeated for ω. There 0 is the empty set and so is the empty list, so a program could take a number for a list, and the two relations would not
  correspond for all programs. The numeral 0 is not the empty list.
- `[WHY]` The arguments of a function are a list, and a program for a list of functions gives the list of their values. So composition has one rule for all numbers of arguments.
- Only an existing value is in `number_computations`: a program with a wrong number of arguments has none.

## From numbers to trees

One induction on `number_programs`. Recursion uses `numeral_recursion` of `mktds_program_steps.ML`, which has the number as the second part of the input.

## From trees to numbers

- The calculus (`mktds_number_calculus.ML`): an expression is put together from projections, 0, S and known functions; `eval` gives its program, its value and what is known of each
  value. `exists_function` hides the long program in "some program". The consistency of PA, which makes provably equal numerals equal, is discharged there.
- `[WHY]` The parts of a number of a pair need the largest d with d * d <= c. It is found by recursion on c, with the remainder in the proof but not in the program
  (`root_exists`). `larger_root` proves that it is unique.
- `[WHY]` Recursion on trees asks for the results of both parts of a tree, whose numbers are any smaller numbers. So the function makes the table of all results for n, n - 1, ..., 0
  (course of values). An entry is found by the difference of two numbers (`isNumberLookup`), and `is_table` is the invariant. At a number of no tree the entry is any number.

## Functions on numerals

- From trees to numbers the function n -> number of the numeral n (`numeral_exists`) comes first and the search for the numeral with a given number (`search_exists`) last. The search
  ends below k + 1, because a numeral n has a number of at least n.
- `[WHY]` The equivalence is for functions on numerals. For functions on all trees "exactly if" is false: a program on trees can not tell the leaf ∅ from the leaf {∅}, but a
  function on their numbers 0 and 1 can. This last remark has no theorem.
