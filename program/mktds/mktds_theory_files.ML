(* program/mktds/mktds_theory_files.ML: .mktds files as libraries, and the way for theorems between them and the libraries in Standard ML.
   Untrusted: a theorem is a value of MKTDSPedestal.thm. Choices: mktds_reader.ML.dev.md. *)
use "mktds/mktds_set_facts.ML";
use "mktds/mktds_schemes.ML";
use "mktds/mktds_reader.ML";
structure MKTDSTheoryFiles =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
    structure R = MKTDSReader
    val own = case !Libraries.open_now of file :: _ => file | [] => "mktds/mktds_theory_files.ML"
    val files : {path : string, declarations : R.entry list, text : string} list ref = ref []
    val theorems : (string * K.thm) list ref = ref []
    val schemes : (string * MKTDSSchemes.proof) list ref = ref []
    (* the library that gives the name, if file does not use it; each file sees what this library gives *)
    fun unseen file kind name =
      case Libraries.home kind name of
        SOME f => if member f (Libraries.reached file) orelse member f (Libraries.reached own) then NONE else SOME f
      | NONE => NONE
    (* the symbols that file does not see, each with its library *)
    fun hidden file =
      let val seen = Libraries.reached file @ Libraries.reached own
      in List.mapPartial (fn {kind, name, file = f} => if kind = "symbol" andalso not (member f seen) then SOME (name, f) else NONE) (!Libraries.given) end
    fun enter kind table (name, a) = (Libraries.give kind name; table := (name, a) :: !table)
    fun find kind table name =
      ((case !Libraries.open_now of
          file :: _ => (case unseen file kind name of
              SOME f => raise MKTDS (file ^ ": " ^ name ^ " is given by " ^ f ^ ", which it does not use") | NONE => ())
        | [] => ());
       case lookup name (!table) of SOME a => a | NONE => raise MKTDS ("no loaded library gives the " ^ kind ^ " " ^ name))
    fun declarations_of path =
      case List.find (fn f => #path f = path) (!files) of SOME f => f | NONE => raise MKTDS (path ^ " is not loaded")
  in
    (* ---- for libraries in Standard ML ---- *)
    (* .mktds files that use the library that is being loaded can cite the theorem *)
    fun give (name, th) =
      if not (K.is_theorem th andalso null (K.hyps th)) then raise MKTDS ("not a theorem: " ^ name)
      else if isSome (lookup name (!theorems)) orelse isSome (lookup name (!schemes)) then raise MKTDS (name ^ " is given twice")
      else enter "theorem" theorems (name, th)
    (* what a .mktds file proves, or give has got *)
    fun theorem name : K.thm = find "theorem" theorems name
    fun scheme name : K.thm = MKTDSSchemes.theorem (find "scheme" schemes name)
    (* the names, meanings and theorems of a .mktds file, without the schemes *)
    fun theorems_of path =
      List.mapPartial (fn R.Theorem {name, meaning, theorem, ...} => SOME (name, meaning, theorem) | _ => NONE) (#declarations (declarations_of path))
    (* [WHY] These two give proofs. A library that names one of them is checked again after a new proof (READS_PROOFS in tools/libraries.py);
       the functions above give statements only. scheme_proof: for MKTDSSchemes.instance. *)
    fun scheme_proof name : MKTDSSchemes.proof = find "scheme" schemes name
    fun file_with_proofs path = let val {declarations, text, ...} = declarations_of path in {declarations = declarations, text = text} end

    (* the facts on which the reader rests; no library before it can give them *)
    val () = List.app give [("empty_is_set", MKTDSSetFacts.empty_is_set), ("pair_is_set", MKTDSSetFacts.pair_is_set),
                            ("pair_injective", MKTDSSetFacts.pair_injective)]

    val () = Libraries.read := (fn path =>
      let
        fun use file =
          if not (OS.FileSys.access (file, [OS.FileSys.A_READ])) then SOME ("there is no file " ^ file)
          else (Libraries.load file; NONE) handle Libraries.Circular m => SOME ("circular use: " ^ m)
        val (declarations, text) =
          R.read_file {library = {scheme = fn s => lookup s (!schemes), theorem = fn s => lookup s (!theorems)}, use = use, home = unseen path, hidden = fn () => hidden path} path
      in
        files := {path = path, declarations = declarations, text = text} :: !files;
        List.app (fn R.Scheme {name, proof, ...} => enter "scheme" schemes (name, proof)
                   | R.Theorem {name, theorem, ...} => enter "theorem" theorems (name, theorem)
                   | R.Definition {name, ...} => Libraries.give "symbol" name
                   | R.Discouraged _ => ()) declarations
      end)
  end
end;
