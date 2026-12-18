(**
  set_theory_prover/program/mktd3/theories/library_to_obt.ML
  Writes the MKTD3 library as one theory file, which obt_checker.ML then checks without the MKTD3 kernel:
  the records of VerifiedTheorems.allTheorems (translate), or the .nbg files of the term layer, checked
  by the kernel first (translateNbg). Run by tools/mktd3_library_to_obt.py.

  [WHY] Not trusted, as nbg_to_obt.ML, whose declarations it uses: a mistake here gives a theorem that
  obt_checker.ML rejects, or one whose statement is there to read. What cannot be written is returned by name.
**)

structure LibraryToObt =
struct
  open NBGToObt

  fun reason (NotTranslated m) = m
    | reason (K.TypeError m) = m
    | reason e = raise e

  type Theorem = { name : string, statement : Term, proof : Term }

  (* theorems: name, statement, proof, in order. origin: where they come from, for the heading.
     written: the number of theorems; leftOut: the constants and theorems that are not written, with the reason *)
  fun translateTheorems { theorems = records : Theorem list, origin : string, typesFile : string, target : string }
        : { written : int, leftOut : (string * string) list } =
    let
      val own = NBGKernelBridge.crossCheckContext
      fun isOwn n = List.exists (fn (m, _) => m = n) own
      (* a theorem may cite another one by its name *)
      val cited = List.filter (not o isOwn o #1) (List.map (fn r : Theorem => (#name r, #statement r)) records)
      val constants = own @ cited
      val st : State = { constants = constants, used = ref (keywords @ List.map #1 constants), needed = ref [] }
      val leftOut = ref ([] : (string * string) list)
      fun attempt name f = SOME (f ()) handle e as NotTranslated _ => (leftOut := (name, reason e) :: !leftOut; NONE)
                                            | e as K.TypeError _ => (leftOut := (name, reason e) :: !leftOut; NONE)
      (* an axiom is a record whose proof is its own name: declared below as Axm *)
      fun theorem (r : Theorem) =
        if #proof r = Const (#name r) then (need st (#name r); NONE)
        else attempt (#name r) (fn () =>
          "Thm " ^ #name r ^ " :\n  " ^ pretty 2 (term st constants (#statement r) NONE) ^ "\n  := " ^
          pretty 5 (term st constants (#proof r) (SOME (#statement r))) ^ " ;\n")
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
                 ("# GENERATED FILE - DO NOT EDIT BY HAND. From " ^ origin ^ " by tools/mktd3_library_to_obt.py." ::
                  types :: declared @ theorems)); TextIO.closeOut os)
    in { written = length theorems, leftOut = List.rev (!leftOut) } end

  (* the records of VerifiedTheorems.allTheorems *)
  fun translate { typesFile : string, target : string } =
    translateTheorems
      { theorems = List.map (fn r : VerifiedTheorems.TheoremRecord => { name = #name r, statement = #statement r, proof = #proofProgram r })
                     VerifiedTheorems.allTheorems,
        origin = "program/mktd3/library/verified_theorems.ML", typesFile = typesFile, target = target }

  (* the theorems of a .nbg file of the term layer and the files it uses, each checked by the MKTD3 kernel
     first (stage 1, decision mktd3/two-stages) *)
  fun translateNbg { source : string, shown : string, typesFile : string, target : string } =
    let
      val checked = NbgTermLayer.checkEntries LibraryBase.globalTheoremContext (NbgTermLayer.readEntries source)
    in
      translateTheorems
        { theorems = List.map (fn { name, statement, proof, ... } => { name = name, statement = statement, proof = proof }) checked,
          origin = shown, typesFile = typesFile, target = target }
    end
end;
