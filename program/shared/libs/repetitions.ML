(**
  set_theory_prover/program/shared/libs/repetitions.ML
  The repeated patterns of a theory (decision mktd3/no-repetition): a subterm with its variables, bound
  and free, and the names of its binders abstracted. Repetitions.report takes a view of the terms of one
  language: the .mktd3 files (mktd3/theories/nbg_repetitions.ML) or a theory file
  (obt/obt_repetitions.ML). It lists every pattern of minSymbols or more symbols that occurs twice or
  more, except one whose every occurrence lies in the same listed larger pattern (naming the larger one
  removes it). Invariants: repetitions.ML.dev.md.
**)

structure Repetitions =
struct
  val minSymbols = 6

  (* A term as a node: NONE for a variable; else the key of its shape (binder names left out), the
     number of symbols of the node itself (0 or 1) and its children. *)
  type 'a Node = { key : string, own : int, children : 'a list }
  type 'a View = { node : 'a -> 'a Node option, show : 'a -> string }

  (* ascending by less; ListMergeSort is not in the Basis *)
  fun sort (less : 'a * 'a -> bool) (xs : 'a list) : 'a list =
    let
      fun merge ([], ys) = ys
        | merge (xs, []) = xs
        | merge (x :: xs, y :: ys) = if less (y, x) then y :: merge (x :: xs, ys) else x :: merge (xs, y :: ys)
      fun split xs = (List.take (xs, length xs div 2), List.drop (xs, length xs div 2))
    in
      case xs of
          [] => [] | [_] => xs
        | _ => let val (a, b) = split xs in merge (sort less a, sort less b) end
    end

  (* The listed patterns of the terms (file, declaration, term) of a theory, each as its symbols, an
     example and its places (one per occurrence). Only a pattern whose occurrence counted accepts is
     listed; a pattern's parent is its nearest counted enclosing pattern. *)
  type Row = { symbols : int, example : string, places : (string * string) list }
  fun rows (view : 'a View) (counted : 'a -> bool) (terms : (string * string * 'a) list) : Row list =
    let
      (* [WHY] A pattern is numbered by its key and the numbers of its children, so that equal
         patterns get one number in time linear in the size of the theory. *)
      val buckets = 262144
      val table : (string * int) list Array.array = Array.array (buckets, [])
      val next = ref 1        (* 0 is the variable *)
      fun hash (s : string) = CharVector.foldl (fn (c, h) => (h * 31 + Char.ord c) mod buckets) 0 s
      fun number (key : string) : int =
        let
          val i = hash key
          val bucket = Array.sub (table, i)
        in
          case List.find (fn (k, _) => k = key) bucket of
              SOME (_, n) => n
            | NONE => (Array.update (table, i, (key, !next) :: bucket); next := !next + 1; !next - 1)
        end
      type Info = { symbols : int, example : unit -> string, places : (string * string) list ref,
                    parents : int option list ref, counted : bool ref }
      val infos : (int * Info) list Array.array = Array.array (buckets, [])
      fun info (n : int) : Info option =
        Option.map #2 (List.find (fn (m, _) => m = n) (Array.sub (infos, n mod buckets)))
      fun addInfo (n : int) (i : Info) =
        Array.update (infos, n mod buckets, (n, i) :: Array.sub (infos, n mod buckets))
      fun symbolsOf 0 = 0
        | symbolsOf n = case info n of SOME i => #symbols i | NONE => 0
      fun addParent (n : int) (p : int option) =
        case info n of SOME i => #parents i := p :: !(#parents i) | NONE => ()

      (* The number of the pattern of t and the counted patterns in t whose parent is not yet
         recorded (t's own if t counts). Each occurrence is recorded with its place; a counted t is
         recorded as the parent of the counted patterns below it up to the next counted one. *)
      fun visit (place : string * string) (t : 'a) : int * int list =
        case #node view t of
            NONE => (0, [])
          | SOME { key, own, children } =>
              let
                val visited = List.map (visit place) children
                val ids = List.map #1 visited
                val below = List.concat (List.map #2 visited)
                val n = number (key ^ "|" ^ String.concatWith "," (List.map Int.toString ids))
                val _ = case info n of
                            SOME _ => ()
                          | NONE => addInfo n { symbols = own + List.foldl (fn (c, k) => k + symbolsOf c) 0 ids,
                                                example = fn () => #show view t, places = ref [], parents = ref [],
                                                counted = ref false }
                val i = valOf (info n)
                val _ = #places i := place :: !(#places i)
              in
                if counted t
                then (#counted i := true; List.app (fn c => addParent c (SOME n)) below; (n, [n]))
                else (n, below)
              end

      val _ = List.app (fn (file, decl, t) => List.app (fn c => addParent c NONE) (#2 (visit (file, decl) t))) terms
      val all = List.concat (List.tabulate (buckets, fn b => Array.sub (infos, b)))
      val candidates =
        List.filter (fn (_, i : Info) => !(#counted i) andalso #symbols i >= minSymbols andalso List.length (!(#places i)) >= 2) all
      (* larger patterns first, so that a parent is decided before its children *)
      val ordered = sort (fn ((_, a : Info), (_, b : Info)) => #symbols a > #symbols b) candidates
      val listed = ref ([] : int list)
      fun isListed n = List.exists (fn m => m = n) (!listed)
      val _ = List.app
                (fn (n, i : Info) =>
                   case !(#parents i) of
                       SOME q :: rest =>
                         if isListed q andalso List.all (fn p => p = SOME q) rest then () else listed := n :: !listed
                     | _ => listed := n :: !listed) ordered
      val listedRows = List.filter (fn (n, _) => isListed n) ordered
    in
      List.map (fn (_, i : Info) => { symbols = #symbols i, example = #example i (), places = List.rev (!(#places i)) })
        listedRows
    end

  fun weight ({ symbols, places, ... } : Row) = symbols * (List.length places - 1)
  fun byWeight (rs : Row list) = sort (fn (a, b) => weight a > weight b) rs

  (* the places of a row, each once, with its number of occurrences *)
  fun placesText (places : (string * string) list) =
    let
      fun count [] acc = List.rev acc
        | count (p :: ps) acc =
            (case List.find (fn (q, _) => q = p) acc of
                 SOME _ => count ps (List.map (fn (q, k) => if q = p then (q, k + 1) else (q, k)) acc)
               | NONE => count ps ((p, 1) :: acc))
    in
      String.concatWith ", "
        (List.map (fn ((f, d), k) => f ^ " " ^ d ^ (if k > 1 then " (" ^ Int.toString k ^ ")" else ""))
           (count places []))
    end

  fun rowLines ({ symbols, example, places } : Row) =
    [Int.toString symbols ^ " symbols, " ^ Int.toString (List.length places) ^ " occurrences: " ^ example,
     "    in " ^ placesText places]

  (* The report, as lines, for the terms (file, declaration, term) of a theory: every node counts. *)
  fun report (view : 'a View) (terms : (string * string * 'a) list) : string list =
    let val rs = byWeight (rows view (fn _ => true) terms)
    in
      ("Repeated patterns: " ^ Int.toString (List.length rs)) ::
      ("(" ^ Int.toString minSymbols ^ " or more symbols, twice or more; the most text first)") :: "" ::
      List.concat (List.map rowLines rs)
    end

  (* The repeated fragments of the terms: the patterns whose occurrence counted accepts, in two
     sections, those in two or more declarations first, then those repeated inside one. *)
  fun fragments (view : 'a View) (counted : 'a -> bool) (terms : (string * string * 'a) list)
        : { across : Row list, within : Row list } =
    let
      fun declarations ({ places, ... } : Row) =
        List.foldl (fn (p, acc) => if List.exists (fn q => q = p) acc then acc else p :: acc) [] places
      val (across, within) = List.partition (fn r => List.length (declarations r) >= 2)
                               (byWeight (rows view counted terms))
    in { across = across, within = within } end
end;
