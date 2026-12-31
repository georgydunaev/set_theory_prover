# CakeML as a target of the extraction (experiment, #8523)

The programs that `obt/obt_extract_typed.ML` and, without SML types, `obt/obt_extract.ML` write from a theory file, compiled by the
verified compiler of CakeML instead of Poly/ML. Measurements and what follows from them: ticket #8523.

    ./obelisk compile FILE.obt -o PROGRAM --target cakeml

checks a theory file and compiles its `main` with CakeML. Poly/ML stays the default. The program needs neither Poly/ML nor the repository.
On 2026-12-31 the six proof checkers of `program/obt/checkers/` were compiled this way, each in 15 to 32 seconds, and printed for the
proofs of `tools/check_*_in_obt.py` the same as when Poly/ML compiled them. The script below does not check
the file, and with `--universal` writes it without SML types:

    python3 program/experiments/cakeml/cakeml_program.py program/obt/programs/check.obt -o check [--universal] [--target cakeml|sml]

| file | what it is |
|---|---|
| `obt_runtime_shared.ML`, `obt/obt_typed_runtime.ML` | the two runtimes, one source that both compilers accept |
| `obt_platform_sml.ML`, `obt_platform_cakeml.cml` | the same names for each compiler: declarations of constructors, the terminal, the basis library |
| `cakeml_program.py` | extracts and compiles; takes the word `of` out of the declarations of types, which CakeML does not have |
| `cakeml_bootstrap.py` | the type checker and the extractor, compiled by CakeML and applied to themselves (next section) |

Apart from `of`, both translations, in SML and as theory files, write a text that both compilers accept.

`tests/test_obt_cakeml.py` compares the values and verdicts of the two compilers. The compiler is the prebuilt release v3757 of the
CakeML project, outside the repository. `bash tools/install_cakeml.sh` downloads it, compares its checksum and installs it
(to `/botworkspace/installed/cakeml`, or to `CAKEML_DIR`, which the tests read too). It needs `gcc`. Without the compiler these
tests are skipped.

## The checker compiled by CakeML checks and builds itself

    python3 program/experiments/cakeml/cakeml_bootstrap.py -o DIRECTORY

1. Stage 0: the typed translation in Poly/ML writes the programs `check` and `compile` (`obt/programs/`), CakeML compiles them.
2. The compiled `check` accepts the files of both programs, which contain the type checker and the extractor.
3. The compiled `compile` writes both programs again, character by character as stage 0 wrote them. This is the fixpoint: CakeML
   would compile equal texts to equal programs.

`tests/test_obt_cakeml_bootstrap.py` runs this and compares the verdicts of `check` with those of `obt_type_checker.ML` on every
theory file of `program/obt`, its library and `examples/obt`, and on a file with errors. Measured on 2026-12-30 on a machine with 4
processors: the steps take 107 s, and `check` on `obt_type_checker.obt` takes 16 s, with Poly/ML 22 s.

## The words that both compilers accept

- **Constructors have one argument, a tuple.** `C (s, args)` is then an expression and a pattern in both; only the declaration
  differs (`C of string * int`, `C (string * int)`). They start with a capital letter.
- **No function or `fn` with several clauses**, no `withtype`, no `#1`, no exception equal to another one, no name of a type
  variable in an annotation.
- **`true`, `false`, `ref`** do not exist in CakeML. A truth value is written `0 = 0` in the runtime, and a rule that looks
  at one is written by the typed translation as `yes` or `no`, which each runtime defines.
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

- that the program text means what the theory file says: the method of the extractor, and the runtime
  (`obt_runtime_shared.ML`, `obt_typed_runtime.ML`, `obt_platform_cakeml.cml`), which is written by hand. Only tests. With SML types
  a compiler refuses at least the programs whose types do not fit;
- that the rules in `obt_type_checker.obt` are the right rules of the language: also only read and tested;
- Python, which joins a file with the files that it uses to one text, and joins the runtime with the program;
- the assembler and the linker (`gcc`), for the program and for `cake`; the C code `basis_ffi.c` (start, reading, writing);
- the assumptions of the theorem of CakeML: its model of the processor, the operating system, HOL4 itself; and that the
  prebuilt `cake.S` is the one that was proved, for which there is only the checksum of the release;
- CakeML runs without one of its optimizations (`--call=false`; why: `compile_cakeml` in `cakeml_program.py`);
- not Poly/ML as a compiler: it is needed to write the first text, and the programs that CakeML compiled write the same text. An error of
  Poly/ML could remain only if it changed that text and the changed program, compiled by CakeML, made the same change again;
- a CakeML program may stop because its heap or stack is full (`CML_HEAP_SIZE`, `CML_STACK_SIZE`, in MiB, both fixed at the
  start); the theorem allows this. It ends with an exit code that is not 0;
  what it printed before stays printed.
