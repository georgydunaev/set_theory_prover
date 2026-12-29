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

  (* What a file finds after the files it uses: the names it may cite, their theory, and why they do not fit together. *)
  type After = { cited : string list, theory : Theory, clash : string option }

  val nothing : After = { cited = [], theory = empty, clash = NONE }

  (* after one more used file *)
  fun useFile ({ cited = names, theory, clash } : After, text : string) : After =
    let
      val blocks = readAfter names text
      val names' = List.mapPartial cited blocks @ names
    in
      if isSome clash then { cited = names', theory = theory, clash = clash } else
      let val (theory', verdicts) = checkFrom theory (List.map withoutProof blocks)
      in { cited = names', theory = theory',
           clash = case List.find (fn (v : Verdict) => isSome (#problem v)) verdicts of
                       SOME { block, problem, ... } => SOME ("the used files do not fit together: " ^ block ^ ": " ^ valOf problem)
                     | NONE => NONE }
      end
    end

  (* The verdicts on the file `text`, which uses the files that `After` stands for. *)
  fun check ({ cited = names, theory, clash } : After, text : string) : Verdict list =
    let val blocks = readAfter names text
    in case clash of SOME m => raise ObtError m | NONE => #2 (checkFrom theory blocks) end

  (* Checks files, each given as (its number, the texts it uses, its text), the used texts in an order in which each stands
     after those it uses, and reports each at once.
     [WHY] checkFrom goes through the blocks from left to right, and a Theory is a value that nothing changes. So files
     whose lists of used texts begin alike share the theory of that beginning, and only then: a theory depends on the order
     of its rules. One such list is kept; neighbours should begin alike. *)
  fun checkEach (report : int * Verdict list -> unit) (files : (int * string list * string) list) : unit =
    let
      fun along (_, _, []) = []
        | along (before', (text, after) :: kept, used :: rest) =
            if text = used then (text, after) :: along (after, kept, rest) else along (before', [], used :: rest)
        | along (before', [], used :: rest) =
            let val after = useFile (before', used) in (used, after) :: along (after, [], rest) end
      fun one ((number, used, text), kept) =
        let
          val kept' = along (nothing, kept, used)
          val after = case List.rev kept' of (_, last) :: _ => last | [] => nothing
        in report (number, check (after, text)); kept' end
        handle ObtError m => (report (number, [{ block = "file", part = "syntax", kind = "file", problem = SOME m }]); kept)
    in ignore (List.foldl one [] files) end
end;
