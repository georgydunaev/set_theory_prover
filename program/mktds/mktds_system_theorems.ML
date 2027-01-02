(* program/mktds/mktds_system_theorems.ML: the theorem schemes and theorems of the system MKTDS, without the formalisation of selector
   proofs, which is a library over it (mktds_theorems.ML). Most are read from library.mktds and the standard library, sets.mktds and natural_numbers.mktds. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. *)
use "mktds/mktds_theory_files.ML";
use "mktds/library.mktds";
use "mktds/sets.mktds";
use "mktds/natural_numbers.mktds";
structure MKTDSSystemTheorems =
struct
  local
    open MKTDSLanguage MKTDSPedestal
    structure R = MKTDSReader
  in
    (* source: the declaration in its .mktds file, with its proof; NONE: the proof is in Standard ML *)
    type scheme = {name : string, meaning : string, theorem : thm, source : string option}
    type entry = {name : string, meaning : string, uses : R.use list, theorem : thm, source : string option}

    (* the theorems with proofs in Standard ML *)
    fun sml_entry (name, meaning, th) : entry =
      if is_theorem th andalso null (hyps th) then {name = name, meaning = meaning, uses = [], theorem = th, source = NONE}
      else raise MKTDS ("not a theorem: " ^ name)
    val sets : entry list = List.map sml_entry
      (List.map (fn (name, meaning) => (name, meaning, MKTDSTheoryFiles.theorem name))
        [("empty_is_set", "the empty class is a set"), ("pair_is_set", "an ordered pair of sets is a set"),
         ("pair_injective", "equal ordered pairs of sets have equal components")])

    (* ---- the .mktds files of the system, each after those that it uses; they may cite the theorems above ---- *)
    val system_files = ["mktds/library.mktds", "mktds/sets.mktds", "mktds/natural_numbers.mktds"]
    val read_files = List.map MKTDSTheoryFiles.file_with_proofs system_files
    val declarations = List.concat (List.map #declarations read_files)
    (* [WHY] The site gives them as one file, so the lines `theory` and `use` of the later ones are left out: it can be checked as it is. *)
    val library_source =
      let
        fun inner line = not (String.isPrefix "theory " line orelse List.exists (fn file => line = "use \"" ^ file ^ "\";") system_files)
        fun rest text = String.concatWith "\n" (List.filter inner (String.fields (fn c => c = #"\n") text))
      in String.concatWith "\n" (#text (hd read_files) :: List.map (rest o #text) (tl read_files)) end
    val schemes : scheme list = List.mapPartial (fn R.Scheme {name, meaning, proof, source, ...} =>
        SOME {name = name, meaning = meaning, theorem = MKTDSSchemes.theorem proof, source = SOME source} | _ => NONE) declarations
    val read_entries : entry list = List.mapPartial (fn R.Theorem {name, meaning, uses, theorem, source, ...} =>
        SOME {name = name, meaning = meaning, uses = uses, theorem = theorem, source = SOME source} | _ => NONE) declarations
    (* the proof of a scheme, for uses with metavariables (MKTDSSchemes.instance) *)
    val proof_of_scheme = MKTDSTheoryFiles.scheme_proof

    (* ---- the labels "usage discouraged" (decision systems/discouraged-usage) ----
       [WHY] citations has the declarations of these files only: a proof in Standard ML does not record what it cites. *)
    val labels : (string * DiscouragedUsage.Advice) list ref =
      ref (List.mapPartial (fn R.Discouraged l => SOME l | _ => NONE) declarations)
    fun demonstration (row as (name, _, _)) =
      let val l = (name, {reason = DiscouragedUsage.Demonstration, use = [], allowed = []})
      in DiscouragedUsage.checkLabel (!labels) l; labels := !labels @ [l]; row end
    val citations : (string * string list) list = List.mapPartial (fn
        R.Scheme {name, cites, ...} => SOME (name, cites) | R.Theorem {name, cites, ...} => SOME (name, cites)
      | _ => NONE) declarations

    (* [WHY] (operator, 2026-12-29) the formalisation of selector proofs is a library over MKTDS with an outline of its own, and the
       pages of MKTDS do not repeat it: decision mktds/library *)
    val system_entries : entry list = sets @ read_entries
    (* the theorems of the last file, which have a section of their own *)
    val (number_entries, set_entries) =
      let val names = List.map #1 (MKTDSTheoryFiles.theorems_of (List.last system_files))
      in List.partition (fn e : entry => List.exists (fn n => n = #name e) names) system_entries end
  end
end;
