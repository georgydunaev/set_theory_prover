# CakeML as a target of the extraction (experiment, #8523)

The programs that `obt/obt_extract.ML` and `experiments/obt_extract_typed.ML` write from a theory file, compiled by the
verified compiler of CakeML instead of Poly/ML. `./obelisk` does not use this. Measurements and what follows from them:
ticket #8523.

    python3 program/experiments/cakeml/cakeml_program.py program/obt/programs/check.obt -o check [--typed] [--target cakeml|sml]

| file | what it is |
|---|---|
| `obt_runtime_shared.ML`, `obt_typed_runtime_shared.ML` | the two runtimes, one source that both compilers accept |
| `obt_platform_sml.ML`, `obt_platform_cakeml.cml` | the same names for each compiler: declarations of constructors, the terminal, the basis library |
| `cakeml_program.py` | extracts and compiles; holds the changes that the extractors need, made in copies |

`tests/test_obt_cakeml.py` compares the values and verdicts of the two compilers. The compiler is the prebuilt one of the
CakeML project, outside the repository (`/botworkspace/installed/cakeml`, origin and checksum in `ORIGIN.txt` there; another
place: `CAKEML_DIR`).

## The words that both compilers accept

- **Constructors have one argument, a tuple.** `C (s, args)` is then an expression and a pattern in both; only the declaration
  differs (`C of string * int`, `C (string * int)`). They start with a capital letter.
- **No function or `fn` with several clauses**, no `withtype`, no `#1`, no exception equal to another one, no name of a type
  variable in an annotation.
- **`true`, `false`, `ref`** do not exist in CakeML. A truth value is written `0 = 0` in the runtime, and a rule that looks
  at one is written by the typed extractor with `True` or `true`.
  [WHY] In CakeML the pattern `true` is a new name: it applies to `False` too, and the compiler says nothing. Never define
  `val true = True` in the platform file: it would make such a program compile.
- **Order.** CakeML computes the parts of a tuple and of an application from right to left, SML from left to right. The
  runtime fixes the order with `let` where both parts are computed. The typed programs do not, in `a = b`, `a < b` and `a + b`
  on numbers: both are always computed, so the value is the same; if one is stuck and the other does not end, the two
  programs may differ.
- **Groups.** All functions as one `fun ... and` are too much for the back end of CakeML; they are written in groups that call
  one another.
- **Numbers.** `int` is unbounded in CakeML, `IntInf.int` in SML; the platform file gives CakeML the name `IntInf.int`, so a
  `Nat` names its type in both (decision `mktd3/number-types`).

## What is trusted

With CakeML the step from the program text to machine code has a proof, in HOL4, for the compiler that was bootstrapped there.
Not proved, and still trusted:

- that the program text means what the theory file says (`obt_extract.ML`, the runtime): only tests. The type checker and the
  extractor that write the text run in Poly/ML;
- the assembler and the linker (`gcc`), for the program and for `cake`; the C code `basis_ffi.c` (start, reading, writing);
- the assumptions of the theorem of CakeML: its model of the processor, the operating system, HOL4 itself; and that the
  prebuilt `cake.S` is the one that was proved, for which there is only the checksum of the release;
- a CakeML program may stop because its heap or stack is full (`CML_HEAP_SIZE`, `CML_STACK_SIZE`, in MiB, both fixed at the
  start); the theorem allows this. It ends with an exit code that is not 0, never with a wrong verdict line, but lines
  written before stay written.
