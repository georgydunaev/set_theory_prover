(**
  set_theory_prover/program/mktd3/theories/library_to_obt.ML
  Writes the MKTD3 library (VerifiedTheorems.allTheorems) as one theory file, which obt_checker.ML then
  checks without the MKTD3 kernel. Run by tools/mktd3_library_to_obt.py.

  [WHY] Not trusted, as nbg_to_obt.ML, whose declarations it uses: a mistake here gives a theorem that
  obt_checker.ML rejects, or one whose statement is there to read. What cannot be written is returned by name.
**)

structure LibraryToObt =
struct
  open NBGToObt

  fun reason (NotTranslated m) = m
    | reason (K.TypeError m) = m
    | reason e = raise e

  (* written: the number of theorems; leftOut: the constants and theorems that are not written, with the reason *)
  fun translate { typesFile : string, target : string } : { written : int, leftOut : (string * string) list } =
    let
      val own = NBGKernelBridge.crossCheckContext
      fun isOwn n = List.exists (fn (m, _) => m = n) own
      val records = VerifiedTheorems.allTheorems
      (* a record may cite another one by its name *)
      val cited = List.filter (not o isOwn o #1) (List.map (fn r : VerifiedTheorems.TheoremRecord => (#name r, #statement r)) records)
      val constants = own @ cited
      val st : State = { constants = constants, used = ref (keywords @ List.map #1 constants), needed = ref [] }
      val leftOut = ref ([] : (string * string) list)
      fun attempt name f = SOME (f ()) handle e as NotTranslated _ => (leftOut := (name, reason e) :: !leftOut; NONE)
                                            | e as K.TypeError _ => (leftOut := (name, reason e) :: !leftOut; NONE)
      (* an axiom is a record whose proof is its own name: declared below as Axm *)
      fun theorem (r : VerifiedTheorems.TheoremRecord) =
        if #proofProgram r = Const (#name r) then (need st (#name r); NONE)
        else attempt (#name r) (fn () =>
          "Thm " ^ #name r ^ " :\n  " ^ pretty 2 (term st constants (#statement r) NONE) ^ "\n  := " ^
          pretty 5 (term st constants (#proofProgram r) (SOME (#statement r))) ^ " ;\n")
      val theorems = List.mapPartial theorem records
      val types = readFile typesFile
      val known = "fn" :: List.map #1 (blocks types) @ List.map #1 cited
      (* as NBGToObt.declarations, but a constant that cannot be written does not stop the others *)
      fun visit (c, (done, out)) =
        if member c done orelse member c known then (done, out)
        else
          let
            val inner : State = { constants = constants, used = #used st, needed = ref [] }
            val text = attempt c (fn () => declaration inner c)
            val (done', out') = List.foldl visit (c :: done, out) (List.rev (!(#needed inner)))
          in (done', case text of SOME s => out' @ [s] | NONE => out') end
      val (_, declared) = List.foldl visit ([], []) (List.rev (!(#needed st)))
      val os = TextIO.openOut target
      val _ = (TextIO.output (os, String.concatWith "\n"
                 ("# GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd3_library_to_obt.py." ::
                  types :: declared @ theorems)); TextIO.closeOut os)
    in { written = length theorems, leftOut = List.rev (!leftOut) } end
end;
