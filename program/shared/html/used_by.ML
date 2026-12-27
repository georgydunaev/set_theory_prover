(* program/shared/html/used_by.ML: the field "Used by" of an entry page and the page of the most used entries of a system.

   An entry is used by a theorem when the proof of the theorem cites it, not when a cited theorem does (operator, 2026-12-27).
   The generator of a system supplies the citations, read off the proofs; a system whose pedestal keeps no proofs has none and
   shows neither the field nor the page.
   Loaded by shared/html/html_common.ML. *)

use "shared/libs/sort.ML";

structure UsedBy =
struct
  (* how many users, and how many entries of a list, are shown at once *)
  val shown_at_once = 20
  val label = "Used by"

  type table = {users : string -> string list, count : string -> int}

  (* the largest number first; entries with the same number keep the order of the outline *)
  fun most_first xs = merge_sort (fn ((a, _), (b, _)) => Int.compare (b, a)) xs

  (* citations: for each theorem, in the order of the outline, the names that its own proof cites.
     The users of an entry: those that are used most themselves come first. *)
  fun table (citations : (string * string list) list) : table =
    let
      val users : string list HashArray.hash = HashArray.hash 1024
      fun found name = Option.getOpt (HashArray.sub (users, name), [])
      fun add (user, cited) =
        List.app (fn name =>
          case found name of
              us as (u :: _) => if u = user then () else HashArray.update (users, name, user :: us)
            | [] => if name = user then () else HashArray.update (users, name, [user]))
          (List.filter (fn name => name <> user) cited)
      val () = List.app add citations
      fun count name = List.length (found name)
      fun sorted name =
        List.map #2 (most_first (List.map (fn u => (count u, u)) (List.rev (found name))))
    in {users = sorted, count = count} end

  fun proofs 1 = "1 proof" | proofs n = Int.toString n ^ " proofs"

  (* the value of the field; link: the html of a name with a link to its page *)
  fun cell ({users, ...} : table) (link : string -> string) name =
    case users name of
        [] => "No proof cites it."
      | us =>
          let
            val n = List.length us
            fun links names = String.concatWith ", " (List.map link names)
          in
            proofs n ^ ": " ^
            (if n <= shown_at_once then links us
             else links (List.take (us, shown_at_once)) ^
                  htDetailsA [] (htSummaryA [] ("the other " ^ Int.toString (n - shown_at_once)) ^
                                 links (List.drop (us, shown_at_once))))
          end

  fun page system = system_file system "most_used.html"
  val page_title = "Most used entries"

  (* the body of the page: for each group of entries (title, names in the order of the outline) the most used ones *)
  fun ranking ({count, ...} : table) (link : string -> string) (groups : (string * string list) list) =
    let
      fun group (title, names) =
        let
          val used = List.filter (fn (n, _) => n > 0) (List.map (fn name => (count name, name)) names)
          val ranked = most_first used
          val top = if List.length ranked <= shown_at_once then ranked else List.take (ranked, shown_at_once)
          fun row (n, name) = htTr (htTd (link name) ^ htTd (Int.toString n))
        in
          if null top then "" else
          htSectionA [htAttr "class" "entries-section"]
            (htH2 title ^
             htP (Int.toString (List.length used) ^ " of " ^ Int.toString (List.length names) ^ " are cited by some proof.") ^
             htDivA [htAttr "class" "table-container"]
               (htTableA [htAttr "class" "section-external-table"]
                 (htThead (htTr (htTh "Entry" ^ htTh "Proofs that cite it")) ^
                  htTbody (String.concatWith "\n" (List.map row top))))) ^ "\n"
        end
    in
      htP ("A proof counts for an entry when it cites the entry itself; a use through another theorem does not count. Each list has at most " ^
           Int.toString shown_at_once ^ " entries.") ^ "\n" ^
      String.concat (List.map group groups)
    end
end;
