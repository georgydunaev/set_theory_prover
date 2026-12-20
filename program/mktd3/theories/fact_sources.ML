(**
  set_theory_prover/program/mktd3/theories/fact_sources.ML
  The facts that MKTD3 proves outside its .mktd3 library (#8449): each record of
  mktd3/library/ordinal_theorems.ML and each proof of mktd3/nbg/nbg_*.ML, with the theorems of the
  library (program/mktd3/theories/*.mktd3) that state the same. Run by tools/repetitions.py --sources
  after the NBG libraries and ordinal_theorems.ML are loaded.

  Two statements are the same when they agree up to the names of bound variables and the order of
  their leading class binders, as written or after DependentEval.eval unfolds the definitions.
**)

structure FactSources =
struct
  open DependentSyntax

  (* the statement without its leading binders (x : Class), and their names *)
  fun leading (Pi (x, TClass, b)) acc = leading b (x :: acc)
    | leading t acc = (List.rev acc, t)

  (* [WHY] A leading class binder is named by the place of its first occurrence in the body, so
     that (A B : Class) and (B A : Class) over the same body give one key. *)
  fun key (t : Term) : string =
    let
      val (outer, body) = leading t []
      val order = ref ([] : string list)
      fun index [] _ _ = NONE
        | index (y :: ys) x i = if x = y then SOME i else index ys x (i + 1)
      fun seen x =
        case index (!order) x 0 of
            SOME i => "$" ^ Int.toString i
          | NONE => (order := !order @ [x]; "$" ^ Int.toString (List.length (!order) - 1))
      fun go env u =
        let fun under x = go (x :: env) in
          case u of
              Var x => (case index env x 0 of
                            SOME i => "#" ^ Int.toString i
                          | NONE => if List.exists (fn y => y = x) outer then seen x else x)
            | Pi (x, a, b) => "Pi(" ^ go env a ^ "," ^ under x b ^ ")"
            | Lam (x, a, b) => "Lam(" ^ go env a ^ "," ^ under x b ^ ")"
            | Sigma (x, a, b) => "Sigma(" ^ go env a ^ "," ^ under x b ^ ")"
            | Let (x, a, e, b) => "Let(" ^ go env a ^ "," ^ go env e ^ "," ^ under x b ^ ")"
            | _ => let val (shape, cs) = NbgRepetitions.children u
                   in termToString shape ^ "[" ^ String.concatWith "," (List.map (go env) cs) ^ "]" end
        end
    in Int.toString (List.length outer) ^ ":" ^ go [] body end

  fun keys (t : Term) : string list =
    key t :: ((let val u = DependentEval.eval [] t in if u = t then [] else [key u] end) handle _ => [])

  (* (name, file) of the library theorems, and their keys *)
  fun libraryKeys (path : string) =
    let
      val files = List.mapPartial (fn (p, NbgTermLayer.SourceTheorem { name, ... }) => SOME (name, NbgRepetitions.baseName p) | _ => NONE)
                    (NbgTermLayer.sourceEntries path)
      fun fileOf n = getOpt (Option.map #2 (List.find (fn (m, _) => m = n) files), "?")
    in List.map (fn (r : LibraryBase.TheoremRecord) => (#name r ^ " (" ^ fileOf (#name r) ^ ")", keys (#statement r)))
         VerifiedTheorems.allTheorems
    end

  fun counterparts lib (t : Term) : string list =
    let val ks = keys t
    in List.map #1 (List.filter (fn (_, lks) => List.exists (fn k => List.exists (fn l => l = k) lks) ks) lib) end

  fun row (source : string, name : string, found : string list) =
    source ^ " " ^ name ^ ": " ^ (if List.null found then "none" else String.concatWith ", " found)

  (* the report; nbg is (file, name, proof) for every proof of mktd3/nbg/nbg_*.ML *)
  fun report (path : string) (nbg : (string * string * (unit -> NBGCompiler.Expr)) list) : string list =
    let
      val lib = libraryKeys path
      val ordinal =
        List.map (fn (r : LibraryBase.TheoremRecord) => ("ordinal_theorems.ML", #name r, counterparts lib (#statement r)))
          (OrdinalTheorems.allOrdinalTheorems @ OrdinalTheorems.auxiliaryOrdinalRecords)
      fun nbgRow (file, name, proof) =
        let
          val formula = NBGCompiler.typeCheckWithTheory NBGCompiler.MK_Impredicative [] (proof ())
          val fvs = NBGKernelBridge.freeClassVarsOfType formula
          fun dedup [] = [] | dedup (x :: xs) = x :: dedup (List.filter (fn y => y <> x) xs)
          val fvs = dedup fvs
          val t = NBGKernelBridge.translateNBGTypeToDependent (List.map (fn v => (v, TClass)) fvs) formula
          val closed = List.foldr (fn (v, b) => Pi (v, TClass, b)) t fvs
        in SOME (file, name, counterparts lib closed) end
        handle e => (TextIO.print ("FACT_SOURCES_SKIPPED=" ^ file ^ " " ^ name ^ ": " ^ exnMessage e ^ "\n"); NONE)
      val nbgRows = List.mapPartial nbgRow nbg
      val skipped = List.length nbg - List.length nbgRows
      fun count rs = List.length (List.filter (fn (_, _, f) => not (List.null f)) rs)
    in
      ("Facts proved outside the .mktd3 library: ordinal_theorems.ML " ^ Int.toString (count ordinal) ^ " of " ^
         Int.toString (List.length ordinal) ^ " also in the library; nbg/*.ML " ^ Int.toString (count nbgRows) ^ " of " ^
         Int.toString (List.length nbgRows) ^ " also in the library, " ^ Int.toString skipped ^ " without an MKTD3 statement") ::
      "(the same statement: up to the names of bound variables and the order of the leading class binders, as written or with definitions unfolded)" ::
      "" :: "mktd3/library/ordinal_theorems.ML" :: "" ::
      List.map row ordinal @
      ["", "mktd3/nbg/nbg_*.ML", ""] @
      List.map row nbgRows
    end
end;
