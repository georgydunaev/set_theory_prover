(**
  set_theory_prover/program/mktd3/theories/nbg_repetitions.ML
  The repeated patterns of the .nbg library of MKTD3 (shared/libs/repetitions.ML), from the terms as the
  files write them (NbgTermLayer.sourceTerms): an abbreviation is a name, so its use is an instance and no
  repetition. Run by tools/repetitions.py.
**)

structure NbgRepetitions =
struct
  open DependentSyntax

  (* the immediate children of t, and t with each of them replaced by a placeholder *)
  fun children (t : Term) : Term * Term list =
    let
      val root = ref true
      val found = ref ([] : Term list)
      fun f u = if !root then (root := false; NONE) else (found := u :: !found; SOME (Const "#"))
      val shape = mapTerm f t
    in (shape, List.rev (!found)) end

  fun spine (App (f, a)) args = spine f (a :: args)
    | spine h args = (h, args)

  fun anonymous (Pi (_, a, b)) = Pi ("?", a, b)
    | anonymous (Lam (_, a, b)) = Lam ("?", a, b)
    | anonymous (Sigma (_, a, b)) = Sigma ("?", a, b)
    | anonymous (Let (_, a, b, c)) = Let ("?", a, b, c)
    | anonymous t = t

  (* [WHY] an application is one node, its head and all its arguments, so that a partial application
     such as (typed T) of (typed T e) is no pattern of its own; it counts no symbol *)
  fun node (Var _) = NONE
    | node (t as App _) = let val (h, args) = spine t [] in SOME { key = "@" ^ Int.toString (length args), own = 0, children = h :: args } end
    | node t = let val (shape, cs) = children t in SOME { key = termToString (anonymous shape), own = 1, children = cs } end

  fun baseName (p : string) = List.last (String.fields (fn c => c = #"/") p)

  (* the report for the library whose top file is path *)
  fun report (path : string) : string list =
    Repetitions.report { node = node, show = termToString }
      (List.map (fn (file, decl, t) => (baseName file, decl, t)) (NbgTermLayer.sourceTerms path))
end;
