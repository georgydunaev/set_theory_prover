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

  (* The verdicts on the file `text`, which uses the files `used` (in an order in which each stands after those it uses). *)
  fun check (used : string list, text : string) : Verdict list =
    let
      val all = readAll (used @ [text])
      val before' = List.map withoutProof (List.concat (List.take (all, length used)))
      val (theory, verdicts) = checkFrom empty before'
      val _ =
        case List.find (fn (v : Verdict) => isSome (#problem v)) verdicts of
            SOME { block, problem, ... } => raise ObtError ("the used files do not fit together: " ^ block ^ ": " ^ valOf problem)
          | NONE => ()
    in #2 (checkFrom theory (List.last all)) end
end;
