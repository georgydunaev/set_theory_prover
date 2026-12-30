(**
  program/shared/libs/entry_names.ML
  No rule, axiom or theorem has the name of a symbol (decision systems/rule-and-symbol-names).

  [WHY] In most systems rules and symbols have separate tables, so the pedestal accepts one name in both. The reader of a page or of a
  proof cannot tell which of the two is meant. The check is no part of the logic, so it is not in a pedestal: the libraries, the tests and
  the page generators call it.
**)

structure EntryNames =
struct
  exception SharedName of string

  (* the names of the first list that are in the second one too, each once *)
  fun shared (statements : string list, symbols : string list) : string list =
    let
      val table : unit HashArray.hash = HashArray.hash 1024
      val () = List.app (fn s => HashArray.update (table, s, ())) symbols
      fun add (n, found) =
        if isSome (HashArray.sub (table, n)) andalso not (List.exists (fn m => m = n) found) then n :: found else found
    in List.rev (List.foldl add [] statements) end

  (* place: the system or file of the message; statements: the names of the rules, axioms and theorems *)
  fun check place {statements, symbols} =
    case shared (statements, symbols) of
        [] => ()
      | names => raise SharedName (place ^ ": a rule, axiom or theorem has the name of a symbol: " ^ String.concatWith ", " names)
end;
