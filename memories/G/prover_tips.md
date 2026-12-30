# Working on the prover in the cloud

- Install: `apt-get update`, then `apt-get install -y polyml libpolyml-dev`.
- A fresh container has no memory of the gate, so `tools/verify_pedestals.sh --changed` runs nearly every step. Run the
  relevant tests alone where that is enough.
- A rehearsal or a local export writes the gate's memory: set `OBELISK_GATE_MEMORY` to a private folder first, and never
  touch `full-run-done` in the shared one, because it makes the next run "not due".
- Background jobs stop a few minutes after a session's reply, so a render needs a session that is still at work.

## Quick checks
- One MKTD1A library: `bash tools/heap_debug.sh save` once (3 to 5 minutes, a checked load of everything), then load that
  state in `poly` and `use` the file (about 20 s). Rename new lemmas in the test copy, since a name cannot get a second
  statement. A `.mktd1` file: `Mktd1Reader.readEntries PATH`, about a second.
- MKTDS: from `program/`, load `shared/libs/000_use_all_libs.ML`, then `mktds/mktds_all.ML` (4 to 5 minutes on
  2026-12-30; 74 s and 2 GB the day before, with fewer libraries).
- MKTD3 records: `tools/check_selected.sh --mktd3` with the names, a few seconds.
- One theory file: `./obelisk compile texts/FOLDER/FILE.obt` from the root, 4 to 60 s, a few of them minutes. Write the
  output to a file: piping it to `head` gives a harmless BrokenPipe trace.
- All of `texts/`: files are checked in one process and share the theory of equal beginnings (PR 186), 45 s instead of
  209 s when it was built. The texts have grown since.

## Kept verdicts
Decisions `systems/signed-verdicts` and `systems/versions` are proposed by Claude, not decided by G: no signatures,
because whoever runs the checker can read the secret; a verdict is kept under the hash of all that decides it. Sharing
`build/obt_verdicts` between sessions was judged not worth the trust.

## Löb's premise, #111
Its proofs are an experiment outside the library and take two hours to repeat (PLAN 10, fifth measurement).
