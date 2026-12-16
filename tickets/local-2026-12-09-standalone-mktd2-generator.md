# Make the MKTD2 page regeneration command reproducible

The command printed on the MKTD2 library page fails in a fresh Poly/ML process at prover revision `507ee13`. From `program/`, run the following with a temporary output directory.

```sh
out=$(mktemp -d)
OBELISK_GEN_DIR="$out" poly -q --use nbg_html_generator.ML </dev/null
```

The generator reports that `v2TypeSymbols` is undeclared in the two equivalence printers. The shared library loader supplies the missing notation. Adding `--use shared/libs/000_use_all_libs.ML` before the generator succeeded on the same revision.

Make the standalone entry point load its dependencies or update the emitted regeneration instructions. Verify the advertised command from a fresh process, with both the Unicode and ASCII equivalence renderings present in the generated library.
