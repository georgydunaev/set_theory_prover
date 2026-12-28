(**
  program/shared/libs/discouraged_usage.ML
  Entries whose use in new proofs is discouraged, each with a reason and the entries to use instead
  (decision systems/discouraged-usage).

  A label stands beside its entry. In a library written in SML it is around the row of the entry (row) or after the
  lemma (label); in a .mktd1, .mktd3 or .obt file it is the declaration "discouraged" (readAdvice). The entries named under use
  may cite the labelled entry, and so may those under allowed; tests/discouraged_usage.ML (MKTD1A),
  tests/discouraged_usage_mktd3.ML and tests/obt_labels.ML refuse any other citation.
  [WHY] A label is advice about proofs and no part of the logic: the pedestal does not know it, and a proof that
  uses a discouraged entry is as valid as any other.
**)

structure DiscouragedUsage =
struct
  datatype Reason =
      ModelSpecific    (* shows how a notion is built; the theorems to use hold for every construction *)
    | Weaker           (* the entry to use has fewer premises or a stronger conclusion *)
    | SpecialCase      (* an instance of the entry to use *)
    | ProofStep        (* made for the proof of the entry to use *)
    | MoreAssumptions  (* the entry to use is proved without choice, excluded middle or Tarski's axiom *)
    | Unchecked        (* a postulate without a derivation *)
    | DerivedAxiom     (* a theorem that repeats the axiom to use *)
    | Restated         (* equivalent to the entry to use, in another form *)
    | Demonstration    (* shows a technique or a paradox *)

  val reasons : (string * Reason) list =
    [("model-specific", ModelSpecific), ("weaker", Weaker), ("special-case", SpecialCase), ("proof-step", ProofStep),
     ("more-assumptions", MoreAssumptions), ("unchecked", Unchecked), ("derived-axiom", DerivedAxiom),
     ("restated", Restated), ("demonstration", Demonstration)]

  fun reasonName r = #1 (valOf (List.find (fn (_, q) => q = r) reasons))
  fun reasonOf name = Option.map #2 (List.find (fn (n, _) => n = name) reasons)

  type Advice = { reason : Reason, use : string list, allowed : string list }

  exception DiscouragedError of string

  (* REASON use A B allowed C D: the declaration "discouraged" after the name of the entry and the colon *)
  fun readAdvice (text : string) : Advice =
    let
      fun refuse m = raise DiscouragedError m
      val (reasonText, words) = case String.tokens Char.isSpace text of [] => ("", []) | w :: ws => (w, ws)
      val reason = case reasonOf reasonText of
                       SOME r => r
                     | NONE => refuse ("unknown reason " ^ reasonText ^ "; the reasons are "
                                       ^ String.concatWith ", " (List.map #1 reasons))
      fun upToAllowed acc [] = (List.rev acc, [])
        | upToAllowed acc ("allowed" :: []) = refuse "no entry after allowed"
        | upToAllowed acc ("allowed" :: ws) = (List.rev acc, ws)
        | upToAllowed acc (w :: ws) = upToAllowed (w :: acc) ws
      val (use, allowed) = case words of
                               "use" :: ws => (case upToAllowed [] ws of ([], _) => refuse "no entry after use" | r => r)
                             | [] => ([], [])
                             | "allowed" :: _ => upToAllowed [] words
                             | w :: _ => refuse ("expected use or allowed, found " ^ w)
    in { reason = reason, use = use, allowed = allowed } end

  (* the labels of MKTD1A, the last first. [WHY] MKTD3 does not use the table: a program may read the same .mktd3 file
     twice, so PedestalTermReader returns the labels among the entries. *)
  val table : (string * Advice) list ref = ref []

  fun labels () : (string * Advice) list = List.rev (!table)
  fun advice name : Advice option = Option.map #2 (List.find (fn (n, _) => n = name) (!table))

  fun member l (x : string) = List.exists (fn y => y = x) l
  fun repeated [] = NONE
    | repeated (x :: xs) = if member xs x then SOME x else repeated xs

  (* [WHY] A postulate may have nothing to use instead yet, and a demonstration need not; every other reason speaks of
     another entry, so it must name one. *)
  fun needsInstead r = r <> Unchecked andalso r <> Demonstration

  (* refuses a label that is wrong by itself or that repeats a name of labels *)
  fun checkLabel (labels : (string * Advice) list) (name : string, { reason, use, allowed } : Advice) : unit =
    let fun refuse m = raise DiscouragedError (name ^ ": " ^ m)
    in
      if List.exists (fn (n, _) => n = name) labels then refuse "has a label already"
      else if null use andalso needsInstead reason then refuse (reasonName reason ^ " needs an entry to use instead")
      else if member (use @ allowed) name then refuse "names itself"
      else case repeated (use @ allowed) of
               SOME x => refuse ("names " ^ x ^ " twice")
             | NONE => ()
    end

  fun label (name : string) (a : Advice) : unit = (checkLabel (!table) (name, a); table := (name, a) :: !table)

  (* the row of an index entry, with its label *)
  fun row (a : Advice) (entry as (name, _)) = (label name a; entry)

  (* The faults of the labels, each in one line. known: is there an entry or theorem of this name? citations: each named
     theorem with the entries that its own proof cites. *)
  fun faults { labels : (string * Advice) list, known : string -> bool, citations : (string * string list) list } : string list =
    let
      fun labelled x = List.exists (fn (n, _) => n = x) labels
      fun cites user name = List.exists (fn (u, cs) => u = user andalso member cs name) citations
      fun faultsOf (name, { reason, use, allowed } : Advice) =
        let
          val instead = if null use then "" else "; use instead: " ^ String.concatWith " " use
        in
          (if known name then [] else [name ^ ": there is no such entry"])
          @ List.map (fn x => name ^ ": the entry to use instead does not exist: " ^ x) (List.filter (not o known) use)
          @ List.map (fn x => name ^ ": the entry to use instead is discouraged itself: " ^ x) (List.filter labelled use)
          @ List.map (fn x => name ^ ": is allowed to " ^ x ^ ", which does not cite it") (List.filter (fn x => not (cites x name)) allowed)
          @ List.mapPartial (fn (user, cs) =>
              if member cs name andalso not (member (use @ allowed) user)
              then SOME (user ^ " cites " ^ name ^ ", discouraged as " ^ reasonName reason ^ instead) else NONE) citations
        end
    in List.concat (List.map faultsOf labels) end
end;
