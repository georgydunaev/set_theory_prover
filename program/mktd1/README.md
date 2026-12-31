# MKTD1A

The sequent-calculus system over MK + Tarski with typed syntax and quotation; defined in
`../../FACTBOOK.md` sections 1-3.

- `pedestal/`: the trusted base, exactly: `00_preamble.ML` to `07_theorems.ML` and the syntax files
  they load (`typetheory.ML`, `termtypes.ML`, `codec.ML`, `proof_passes.ML`, ...). `Thm` is
  abstract (`structure ThmWithPrf :> THM_PEDESTAL`).
- `tactics/`: backward proof tactics (untrusted; every step goes through the pedestal).
- `library/`: definitions, theorems and index entries; `foundations.ML` is the load chain,
  `order_sec*.txt` the order of the index.
- `theories/`: the theorems as `.mktd1` files, and their reader `mktd1_reader.ML`.
- `main/`: `all.ML` (loads pedestal, tactics and library), entries, main.
- `site/`: the MKTD1A pages and the PDF extraction; `outline.txt`: the outline of the pages.
- `mktd1a_proof_words.ML`: the export of the library to the checker written as a theory file (`../obt/checkers/mktd1a_checker.obt.dev.md`).
- `ansii_parser.ML`: the ASCII formula parser.
- Check what has changed: `python3 tools/libraries.py check mktd1` (`../../docs/reference/LIBRARIES.md`). Single theorems: `bash tools/check_selected.sh --mktd1 NAME...`; full load:
  `cd program && poly -q --maxheap 3300 --use mktd1/main/all.ML </dev/null`.
- May load: `shared/`.
