(**
  set_theory_prover/program/obt/obt_files.ML
  Checks a theory file that uses other theory files, after obt_type_checker.ML.

  [WHY] The type checker never opens a cited theorem: it uses the statement. So a file is checked after the
  rules, the definitions and the statements of the files it uses, and their proofs are checked once,
  when those files are. tools/theory_files.py finds the used files and sees that each was accepted.
**)

structure ObtFiles =
struct
  open ObtTypeChecker

  (* the theorems and axioms of a file that take no arguments: a later file reads (name a) as an application *)
  fun cited (TheoremBlock (n, _, _)) = SOME n
    | cited (AxiomBlock (n, [], _)) = SOME n
    | cited (AbbrevBlock ("abbrevPrf", n, [], _, _)) = SOME n
    | cited _ = NONE

  fun withoutProof (TheoremBlock (n, st, _)) = AxiomBlock (n, [], st)
    | withoutProof (SchemaBlock (n, ps, st, _)) = AxiomBlock (n, ps, st)
    | withoutProof (AbbrevBlock ("abbrevPrf", n, ps, SOME st, _)) = AxiomBlock (n, ps, st)
    | withoutProof b = b

  (* The blocks of files, each of which may cite those before it. *)
  fun readAll (texts : string list) : Block list list =
    let
      fun one (text, (names, read)) =
        let val blocks = readAfter names text
        in (List.mapPartial cited blocks @ names, blocks :: read) end
    in List.rev (#2 (List.foldl one ([], []) texts)) end

  (* What a file finds after the files it uses: the names it may cite, their theory, and why they do not fit together;
     blocks: those of the last of these files, its theorems as theorems, because a warning speaks about axioms only. *)
  type After = { cited : string list, theory : Theory, clash : string option, blocks : Block list }

  val nothing : After = { cited = [], theory = empty, clash = NONE, blocks = [] }

  (* after one more used file *)
  fun useFile ({ cited = names, theory, clash, ... } : After, text : string) : After =
    let
      val blocks = readAfter names text
      val names' = List.mapPartial cited blocks @ names
    in
      if isSome clash then { cited = names', theory = theory, clash = clash, blocks = blocks } else
      let val (theory', verdicts) = checkFrom theory (List.map withoutProof blocks)
      in { cited = names', theory = theory', blocks = blocks,
           clash = case List.find (fn (v : Verdict) => isSome (#problem v)) verdicts of
                       SOME { block, problem, ... } => SOME ("the used files do not fit together: " ^ block ^ ": " ^ valOf problem)
                     | NONE => NONE }
      end
    end

  (* Used files that were read one after the other: the text of each, and what stands after it.
     [WHY] checkFrom goes through the blocks from left to right, and a Theory is a value that nothing changes. So files
     whose lists of used texts begin alike share the theory of that beginning, and only then: a theory depends on the order
     of its rules. The texts are kept to be compared: what is known of an old text is never used for a new one. *)
  type Kept = (string * After) list

  fun lastOf (kept : Kept) : After = case List.rev kept of (_, last) :: _ => last | [] => nothing

  (* the used texts, and for as many of them as possible what one of the lists `known` has *)
  fun useFiles (known : Kept list) (used : string list) : Kept =
    let
      fun alike ((text, _) :: kept, text' :: rest) = if text = text' then 1 + alike (kept, rest) else 0
        | alike _ = 0
      val best = List.foldl (fn (kept, best) => if alike (kept, used) > alike (best, used) then kept else best) [] known
      fun along (_, _, []) = []
        | along (before', (text, after) :: kept, used :: rest) =
            if text = used then (text, after) :: along (after, kept, rest) else along (before', [], used :: rest)
        | along (before', [], used :: rest) =
            let val after = useFile (before', used) in (used, after) :: along (after, [], rest) end
    in along (nothing, best, used) end

  fun proved (TheoremBlock (n, _, _)) = SOME (n, "Theorem")
    | proved (SchemaBlock (n, _, _, _)) = SOME (n, "Schema")
    | proved (AbbrevBlock ("abbrevPrf", n, _, _, _)) = SOME (n, "abbrevPrf")
    | proved _ = NONE

  (* The verdicts on the file `text`, which uses the files that `After` stands for. `fill` gives a block with the arguments that its proof leaves
     out: ObtFill.fill of obt_fill.ML. [WHY] It is no part of what is trusted, so checkFrom judges the block that it gives; a block with
     another statement than that of the text, or an axiom in its place, would be a mistake that no check of a proof finds, so that is compared here.
     It is an argument, because the programs that only read files, and need no proofs, do not load it. *)
  fun check (fill : Theory -> Block -> Block) ({ cited = names, theory, clash, ... } : After, text : string) : Verdict list =
    let
      fun one (block, (theory, verdicts)) =
        let
          val (theory', new) =
            case (proved block, (fill theory block, NONE) handle ObtError m => (block, SOME m)) of
                (SOME (n, part), (_, SOME m)) => (theory, [{ block = n, part = part, kind = "theorem", problem = SOME m }])
              | (SOME (n, part), (block', NONE)) =>
                  if proved block' = proved block andalso withoutProof block' = withoutProof block then checkFrom theory [block']
                  else (theory, [{ block = n, part = part, kind = "theorem", problem = SOME "obt_fill.ML changed more than the proof" }])
              | (NONE, (_, reason)) =>
                  let
                    val (theory', verdicts) = checkFrom theory [block]
                    fun why { block, part, kind, problem } =
                      { block = block, part = part, kind = kind, problem = if isSome problem andalso isSome reason then reason else problem }
                  in (theory', List.map why verdicts) end
        in (theory', List.revAppend (new, verdicts)) end
      val blocks = readAfter names text
    in case clash of SOME m => raise ObtError m | NONE => List.rev (#2 (List.foldl one (theory, []) blocks)) end

  (* Checks files, each given as (its number, the texts it uses, its text), the used texts in an order in which each stands
     after those it uses, and reports each at once. The used texts of the file before are kept, so neighbours should begin alike;
     fill: as in `check`. saved: those of an earlier process. keep: gets the number and the used texts of each file before the file is checked. *)
  fun checkEach { fill : Theory -> Block -> Block, saved : Kept, keep : int * Kept -> unit, report : int * Verdict list -> unit } (files : (int * string list * string) list) : unit =
    let
      fun one ((number, used, text), kept) =
        let val kept' = useFiles [kept, saved] used
        in keep (number, kept'); report (number, check fill (lastOf kept', text)); kept' end
        handle ObtError m => (report (number, [{ block = "file", part = "syntax", kind = "file", problem = SOME m }]); kept)
    in ignore (List.foldl one [] files) end
end;
