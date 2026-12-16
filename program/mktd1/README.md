# MKTD1

The sequent-calculus system over MK + Tarski with typed syntax and quotation; defined in
`../../FACTBOOK.md` sections 1-3.

- `kernel/`: the trusted base, exactly: `00_preamble.ML` to `07_theorems.ML` and the syntax files
  they load (`typetheory.ML`, `termtypes.ML`, `codec.ML`, `proof_passes.ML`, ...). `Thm` is
  abstract (`structure ThmWithPrf :> THM_KERNEL`).
- `tactics/`: backward proof tactics (untrusted; every step goes through the kernel).
- `library/`: definitions, theorems and index entries; `foundations.ML` is the load chain,
  `order_sec*.txt` the order of the index.
- `main/`: `newchecker.ML` (loads kernel, tactics and library), `all.ML`, entries, main.
- `site/`: the MKTD1 pages and the PDF extraction; `outline.txt`: the outline of the pages.
- `ansii_parser.ML`: the ASCII formula parser.
- Check: `bash tools/check_selected.sh --mktd1 NAME...`; full load:
  `cd program && poly -q --maxheap 3300 --use mktd1/main/all.ML </dev/null`.
- May load: `shared/`.
