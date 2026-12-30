(* program/obt/obt_labels.ML: the labels of a theory file (.obt), and what its proofs cite.

   discouraged NAME : REASON use A B allowed C D ;
   checked NAME : SYSTEM axioms A B ;
   The second one is written by a translator (stage 1, decision mktd3/two-stages): SYSTEM checked the entry, and its proof uses
   the axioms A and B, directly or through what it cites. Without "axioms" it uses none.
   The type checker reads such a declaration and gives no block for it (obt_type_checker.ML), so a label changes no verdict.
   The reasons and the rules for a label: shared/libs/discouraged_usage.ML. tests/obt_labels.ML checks the labels of the files.
   Loaded after obt_type_checker.ML and shared/libs/discouraged_usage.ML. *)

structure ObtLabels =
struct
local
  open ObtTypeChecker
in
  exception LabelError of string

  (* the declarations "word NAME : ... ;" of a text: each name with the words behind the colon *)
  fun declarations word (text : string) : (string * string) list =
    let
      (* a reason is a word, or words with - between them *)
      fun written (Word w :: rest) = w ^ (case rest of Word _ :: _ => " " | _ => "") ^ written rest
        | written (Mark m :: rest) = m ^ written rest
        | written _ = ""
      fun upToEnd acc (Mark ";" :: rest) = (written (List.rev acc), rest)
        | upToEnd acc (t :: rest) = upToEnd (t :: acc) rest
        | upToEnd acc [] = (written (List.rev acc), [])
      (* [WHY] A block begins with the text or after ; and no rule or section begins with two words before a colon. *)
      fun blocks found (tokens as Word w :: Word name :: Mark ":" :: rest) =
            if w = word then let val (words, rest) = upToEnd [] rest in blocks ((name, words) :: found) rest end
            else skip found tokens
        | blocks found tokens = skip found tokens
      and skip found (Mark ";" :: rest) = blocks found rest
        | skip found (_ :: rest) = skip found rest
        | skip found [] = List.rev found
    in blocks [] (List.map #1 (tokenize text)) end

  (* The labels "discouraged". Raises DiscouragedUsage.DiscouragedError for a wrong one. *)
  fun labels text : (string * DiscouragedUsage.Advice) list =
    List.rev (List.foldl (fn ((name, words), found) =>
      let val label = (name, DiscouragedUsage.readAdvice words)
      in DiscouragedUsage.checkLabel found label; label :: found end) [] (declarations "discouraged" text))

  (* The labels "checked": the entry, the system that checked it, the axioms that its proof uses. *)
  type origin = { system : string, axioms : string list }
  fun origins text : (string * origin) list =
    let
      fun origin (name, words) =
        case String.tokens Char.isSpace words of
            [system] => (name, { system = system, axioms = [] })
          | system :: "axioms" :: (axioms as _ :: _) => (name, { system = system, axioms = axioms })
          | _ => raise LabelError ("checked " ^ name ^ ": expected SYSTEM or SYSTEM axioms NAME ..., found " ^ words)
    in List.map origin (declarations "checked" text) end

  (* the names that a term uses, each once *)
  fun namesIn t =
    let
      fun add (n, acc) = if List.exists (fn m => m = n) acc then acc else n :: acc
      fun go (Var _, acc) = acc
        | go (Sym (f, args), acc) = List.foldl (fn ((_, a), acc) => go (a, acc)) (add (f, acc)) args
        | go (Meta (_, args), acc) = List.foldl go acc args
        | go (Par (_, args), acc) = List.foldl go acc args
    in go (t, []) end

  (* the theorems of a theory file with the names that their proofs cite *)
  fun citations blocks = List.mapPartial
    (fn TheoremBlock (name, _, proof) => SOME (name, namesIn proof)
      | SchemaBlock (name, _, _, proof) => SOME (name, namesIn proof)
      | AbbrevBlock ("abbrevPrf", name, _, _, proof) => SOME (name, namesIn proof)
      | _ => NONE) blocks

  (* name -> the axioms that its proof uses, directly or through what it cites, each once, in the order of the file.
     is_axiom: which of the names that an Axm or a Const block declares are axioms; the others are rules. *)
  fun axiomsUsed (is_axiom : string -> bool) (blocks : Block list) : string -> string list =
    let
      val table = HashArray.hash 4096 : (bool * string list) HashArray.hash   (* is an axiom; what the block cites *)
      fun declare (name, axiom, cited) = HashArray.update (table, name, (axiom, cited))
      val () = List.app (fn AxiomBlock (name, _, _) => declare (name, is_axiom name, [])
                          | AbbrevBlock (_, name, _, _, body) => declare (name, false, namesIn body)
                          | ConstBlock (typings, _) => List.app (fn (name, _) => declare (name, is_axiom name, [])) typings
                          | _ => ()) blocks
      val () = List.app (fn (name, cited) => declare (name, false, cited)) (citations blocks)
      val known = HashArray.hash 4096 : string list HashArray.hash
      fun union (xs, ys) = List.foldl (fn (x, acc) => if List.exists (fn y => y = x) acc then acc else x :: acc) ys xs
      (* a proof cites only what stands above it, so this ends *)
      fun axiomsOf name =
        case HashArray.sub (known, name) of
            SOME axioms => axioms
          | NONE =>
              let val axioms = case HashArray.sub (table, name) of
                                   SOME (true, _) => [name]
                                 | SOME (_, cited) => List.foldl (fn (c, acc) => union (axiomsOf c, acc)) [] cited
                                 | NONE => []
              in HashArray.update (known, name, axioms); axioms end
      val declared = List.concat (List.map (fn AxiomBlock (name, _, _) => [name] | ConstBlock (typings, _) => List.map #1 typings | _ => []) blocks)
    in fn name => let val used = axiomsOf name in List.filter (fn a => List.exists (fn u => u = a) used) declared end end

  (* The faults of the labels "checked", each in one line: names without a block, and axioms that are not those that the proofs of the
     file show. [WHY] Stage 2 finds the axioms itself, from what the checked proofs cite, so a page does not repeat a claim that
     its file contradicts. *)
  fun originFaults (blocks : Block list) (found : (string * origin) list) : string list =
    let
      val table = HashArray.hash 4096 : unit HashArray.hash      (* the names that a block declares *)
      val assumed = HashArray.hash 4096 : unit HashArray.hash    (* those of the Axm blocks *)
      fun declare name = HashArray.update (table, name, ())
      val () = List.app (fn AxiomBlock (name, _, _) => (declare name; HashArray.update (assumed, name, ()))
                          | AbbrevBlock (_, name, _, _, _) => declare name
                          | ConstBlock (typings, _) => List.app (declare o #1) typings
                          | TypeBlock (name, _) => declare name
                          | TheoremBlock (name, _, _) => declare name
                          | SchemaBlock (name, _, _, _) => declare name) blocks
      val axiomsOf = axiomsUsed (fn name => isSome (HashArray.sub (assumed, name))) blocks
      fun without xs ys = List.filter (fn x => not (List.exists (fn y => y = x) ys)) xs
      fun faults (name, { axioms, ... } : origin) =
        if not (isSome (HashArray.sub (table, name))) then [name ^ ": there is no such entry"]
        else
          let val shown = axiomsOf name
          in List.map (fn a => name ^ " uses " ^ a ^ ", which its label does not name") (without shown axioms) @
             List.map (fn a => name ^ " does not use " ^ a ^ ", which its label names") (without axioms shown) end
    in List.concat (List.map faults found) end

  (* the names that a file declares by a block of their own *)
  fun declared blocks = List.concat (List.map
    (fn TypeBlock (name, _) => [name]
      | ConstBlock (typings, _) => List.map #1 typings
      | AxiomBlock (name, _, _) => [name]
      | TheoremBlock (name, _, _) => [name]
      | SchemaBlock (name, _, _, _) => [name]
      | AbbrevBlock (_, name, _, _, _) => [name]) blocks)
end
end;
