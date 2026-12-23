(**
  set_theory_prover/program/obt/obt_repetitions.ML
  The repeated patterns of a theory file (shared/libs/repetitions.ML, decision mktd3/no-repetition): the
  terms of its rules, axioms, theorems and abbreviations as the file writes them. Run by tools/repetitions.py.
**)

structure ObtRepetitions =
struct
  open ObtTypeChecker

  (* [WHY] A symbol's key has the number of names each argument binds, not the names. A premise
     variable is a variable; applied to arguments it is a node without a symbol of its own, as an
     application is in the .mktd3 view. *)
  fun node (Var _) = NONE
    | node (Sym (s, args)) =
        SOME { key = s ^ "(" ^ String.concatWith "," (List.map (fn (xs, _) => Int.toString (length xs)) args) ^ ")",
               own = 1, children = List.map #2 args }
    | node (Meta (_, [])) = NONE
    | node (Par (_, [])) = NONE
    | node (Meta (_, us)) = SOME { key = "$" ^ Int.toString (length us), own = 0, children = us }
    | node (Par (_, us)) = SOME { key = "$" ^ Int.toString (length us), own = 0, children = us }

  fun premiseTerms ({ params, ty, ... } : Premise) = List.map #2 params @ [ty]
  fun ruleTerms ({ premises, subject, other, ty } : Rule) =
    List.concat (List.map premiseTerms premises) @ [subject] @ (case other of SOME u => [u] | NONE => []) @ [ty]

  (* (block, term) for every term of the blocks *)
  fun blockTerms (TypeBlock (name, sections)) =
        List.map (fn t => (name, t)) (List.concat (List.map ruleTerms (List.concat (List.map #2 sections))))
    | blockTerms (ConstBlock (typings, computations)) =
        List.map (fn t => (#1 (hd typings), t)) (List.concat (List.map ruleTerms (List.map #2 typings @ computations)))
    | blockTerms (AxiomBlock (name, premises, st)) =
        List.map (fn t => (name, t)) (List.concat (List.map premiseTerms premises) @ [st])
    | blockTerms (TheoremBlock (name, st, pf)) = [(name, st), (name, pf)]
    | blockTerms (SchemaBlock (name, premises, st, pf)) =
        List.map (fn t => (name, t)) (List.concat (List.map premiseTerms premises) @ [st, pf])
    | blockTerms (AbbrevBlock (_, name, premises, ty, body)) =
        List.map (fn t => (name, t)) (List.concat (List.map premiseTerms premises) @
                                      (case ty of SOME a => [a] | NONE => []) @ [body])

  (* the report for the theory file with this text; file names the places *)
  fun report (file : string) (text : string) : string list =
    Repetitions.report { node = node, show = show }
      (List.map (fn (b, t) => (file, b, t)) (List.concat (List.map blockTerms (read text))))
end;
