(* program/mktds/mktds_system_theorems.ML: the theorem schemes and theorems of the system MKTDS, without the formalisation of selector
   proofs, which is a library over it (mktds_theorems.ML). Most are read from library.mktds. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. *)
use "mktds/mktds_reader.ML";
structure MKTDSSystemTheorems =
struct
  local
    open MKTDSLanguage MKTDSPedestal
    structure R = MKTDSReader
  in
    (* source: the declaration in library.mktds, with its proof; NONE: the proof is in Standard ML *)
    type scheme = {name : string, meaning : string, theorem : thm, source : string option}
    type entry = {name : string, meaning : string, uses : R.use list, theorem : thm, source : string option}

    (* the theorems with proofs in Standard ML *)
    fun sml_entry (name, meaning, th) : entry =
      if is_theorem th andalso null (hyps th) then {name = name, meaning = meaning, uses = [], theorem = th, source = NONE}
      else raise MKTDS ("not a theorem: " ^ name)
    val sets : entry list = List.map sml_entry
      [("empty_is_set", "the empty class is a set", MKTDSSetFacts.empty_is_set),
       ("pair_is_set", "an ordered pair of sets is a set", MKTDSSetFacts.pair_is_set),
       ("pair_injective", "equal ordered pairs of sets have equal components", MKTDSSetFacts.pair_injective)]

    (* ---- library.mktds; it may cite the theorems above ---- *)
    val library_path = "mktds/library.mktds"
    val (declarations, library_source) =
      R.read_file {scheme = fn _ => NONE,
                   theorem = fn s => Option.map #theorem (List.find (fn e : entry => #name e = s) sets)} library_path
    val schemes : scheme list = List.mapPartial (fn R.Scheme {name, meaning, proof, source, ...} =>
        SOME {name = name, meaning = meaning, theorem = MKTDSSchemes.theorem proof, source = SOME source} | _ => NONE) declarations
    val read_entries : entry list = List.mapPartial (fn R.Theorem {name, meaning, uses, theorem, source, ...} =>
        SOME {name = name, meaning = meaning, uses = uses, theorem = theorem, source = SOME source} | _ => NONE) declarations
    (* the proof of a scheme, for uses with metavariables (MKTDSSchemes.instance) *)
    fun proof_of_scheme s =
      case List.find (fn R.Scheme {name, ...} => name = s | _ => false) declarations of
        SOME (R.Scheme {proof, ...}) => proof | _ => raise MKTDS ("no scheme " ^ s)

    (* ---- the labels "usage discouraged" (decision systems/discouraged-usage) ----
       [WHY] citations has the declarations of library.mktds only: a proof in Standard ML does not record what it cites. *)
    val labels : (string * DiscouragedUsage.Advice) list ref =
      ref (List.mapPartial (fn R.Discouraged l => SOME l | _ => NONE) declarations)
    fun demonstration (row as (name, _, _)) =
      let val l = (name, {reason = DiscouragedUsage.Demonstration, use = [], allowed = []})
      in DiscouragedUsage.checkLabel (!labels) l; labels := !labels @ [l]; row end
    val citations : (string * string list) list = List.mapPartial (fn
        R.Scheme {name, cites, ...} => SOME (name, cites) | R.Theorem {name, cites, ...} => SOME (name, cites)
      | R.Discouraged _ => NONE) declarations

    (* [WHY] (operator, 2026-12-29) the formalisation of selector proofs is a library over MKTDS with an outline of its own, and the
       pages of MKTDS do not repeat it: decision mktds/library *)
    val system_entries : entry list = sets @ read_entries
  end
end;
