(* program/obt/obt_labels.ML: the labels "discouraged" of a theory file (.obt), and what its proofs cite.

   discouraged NAME : REASON use A B allowed C D ;
   The type checker reads such a declaration and gives no block for it (obt_type_checker.ML), so a label changes no verdict.
   The reasons and the rules for a label: shared/libs/discouraged_usage.ML. tests/obt_labels.ML checks the labels of the files.
   Loaded after obt_type_checker.ML and shared/libs/discouraged_usage.ML. *)

structure ObtLabels =
struct
local
  open ObtTypeChecker
in
  (* The text of a file that the type checker reads. Raises DiscouragedUsage.DiscouragedError for a wrong label. *)
  fun labels (text : string) : (string * DiscouragedUsage.Advice) list =
    let
      (* a reason is a word, or words with - between them *)
      fun written (Word w :: rest) = w ^ (case rest of Word _ :: _ => " " | _ => "") ^ written rest
        | written (Mark m :: rest) = m ^ written rest
        | written _ = ""
      fun upToEnd acc (Mark ";" :: rest) = (written (List.rev acc), rest)
        | upToEnd acc (t :: rest) = upToEnd (t :: acc) rest
        | upToEnd acc [] = (written (List.rev acc), [])
      (* [WHY] A block begins with the text or after ; and no rule or section begins with two words before a colon. *)
      fun blocks found (Word "discouraged" :: Word name :: Mark ":" :: rest) =
            let val (advice, rest) = upToEnd [] rest
                val label = (name, DiscouragedUsage.readAdvice advice)
            in DiscouragedUsage.checkLabel found label; blocks (label :: found) rest end
        | blocks found tokens =
            let fun next (Mark ";" :: rest) = blocks found rest
                  | next (_ :: rest) = next rest
                  | next [] = List.rev found
            in next tokens end
    in blocks [] (List.map #1 (tokenize text)) end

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
