(**
  set_theory_prover/program/mktd3/theories/repetitions.ML
  The repeated patterns of the .nbg library of MKTD3 (decision mktd3/no-repetition, #8441).
  A pattern is a subterm as the files write it (abbreviations not expanded) with its variables,
  bound and free, and the names of its binders abstracted. Its symbols are its constants and term
  formers; a variable and an application are none. Repetitions.report lists every pattern of
  minSymbols or more symbols that occurs twice or more, except one whose every occurrence lies in
  the same listed larger pattern (naming the larger one removes it). Invariants:
  repetitions.ML.dev.md. Run by tools/mktd3_repetitions.py.
**)

structure Repetitions =
struct
  open DependentSyntax

  val minSymbols = 6

  (* the immediate children of t, and t with each of them replaced by a placeholder *)
  fun children (t : Term) : Term * Term list =
    let
      val root = ref true
      val found = ref ([] : Term list)
      fun f u = if !root then (root := false; NONE) else (found := u :: !found; SOME (Const "#"))
      val shape = mapTerm f t
    in (shape, List.rev (!found)) end

  fun spine (App (f, a)) args = spine f (a :: args)
    | spine h args = (h, args)

  fun anonymous (Pi (_, a, b)) = Pi ("?", a, b)
    | anonymous (Lam (_, a, b)) = Lam ("?", a, b)
    | anonymous (Sigma (_, a, b)) = Sigma ("?", a, b)
    | anonymous (Let (_, a, b, c)) = Let ("?", a, b, c)
    | anonymous t = t

  (* [WHY] A pattern is numbered by its shape and the numbers of its children, so that equal
     patterns get one number in time linear in the size of the library. *)
  val buckets = 262144
  val table : (string * int) list Array.array = Array.array (buckets, [])
  val next = ref 1        (* 0 is the variable *)
  fun hash (s : string) = CharVector.foldl (fn (c, h) => (h * 31 + Char.ord c) mod buckets) 0 s
  fun number (key : string) : int * bool =
    let
      val i = hash key
      val bucket = Array.sub (table, i)
    in
      case List.find (fn (k, _) => k = key) bucket of
          SOME (_, n) => (n, false)
        | NONE => (Array.update (table, i, (key, !next) :: bucket); next := !next + 1; (!next - 1, true))
    end

  type Info = { symbols: int, example: Term, places: (string * string) list ref, parents: int option list ref }
  val infos : (int * Info) list Array.array = Array.array (buckets, [])
  fun info (n : int) : Info option =
    Option.map #2 (List.find (fn (m, _) => m = n) (Array.sub (infos, n mod buckets)))
  fun addInfo (n : int) (i : Info) =
    Array.update (infos, n mod buckets, (n, i) :: Array.sub (infos, n mod buckets))

  fun symbolsOf 0 = 0
    | symbolsOf n = case info n of SOME i => #symbols i | NONE => 0

  fun addParent (n : int) (p : int option) =
    case info n of SOME i => #parents i := p :: !(#parents i) | NONE => ()

  (* The number of the pattern of t. Each occurrence of a subterm is recorded with its place, and
     each child with t as its parent; the caller records the parent of t. *)
  fun visit (place : string * string) (t : Term) : int =
    case t of
        Var _ => 0
      | _ =>
          let
            (* [WHY] an application is one node, its head and all its arguments, so that a partial
               application such as (typed T) of (typed T e) is no pattern of its own *)
            val (key, cs) =
              case t of
                  App _ => let val (h, args) = spine t [] in ("@" ^ Int.toString (length args), h :: args) end
                | _ => let val (shape, cs) = children t in (termToString (anonymous shape), cs) end
            val ids = List.map (visit place) cs
            val (n, _) = number (key ^ "|" ^ String.concatWith "," (List.map Int.toString ids))
            val _ = case info n of
                        SOME _ => ()
                      | NONE =>
                          addInfo n { symbols = (case t of App _ => 0 | _ => 1) +
                                                List.foldl (fn (c, k) => k + symbolsOf c) 0 ids,
                                      example = t, places = ref [], parents = ref [] }
            val i = valOf (info n)
            val _ = #places i := place :: !(#places i)
            val _ = List.app (fn c => if c = 0 then () else addParent c (SOME n)) ids
          in n end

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

  fun baseName (p : string) = List.last (String.fields (fn c => c = #"/") p)

  (* The report, as lines, for the library whose top file is path. *)
  fun report (path : string) : string list =
    let
      val terms = NbgTermLayer.sourceTerms path
      val _ = List.app (fn (file, decl, t) => addParent (visit (baseName file, decl) t) NONE) terms
      val all = List.concat (List.tabulate (buckets, fn b => Array.sub (infos, b)))
      val candidates =
        List.filter (fn (_, i : Info) => #symbols i >= minSymbols andalso List.length (!(#places i)) >= 2) all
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
      val rows = List.filter (fn (n, _) => isListed n) ordered
      fun weight (_, i : Info) = #symbols i * (List.length (!(#places i)) - 1)
      val rows = sort (fn (a, b) => weight a > weight b) rows
      fun placesText (i : Info) =
        let
          fun count [] acc = List.rev acc
            | count (p :: ps) acc =
                (case List.find (fn (q, _) => q = p) acc of
                     SOME _ => count ps (List.map (fn (q, k) => if q = p then (q, k + 1) else (q, k)) acc)
                   | NONE => count ps ((p, 1) :: acc))
        in
          String.concatWith ", "
            (List.map (fn ((f, d), k) => f ^ " " ^ d ^ (if k > 1 then " (" ^ Int.toString k ^ ")" else ""))
               (count (List.rev (!(#places i))) []))
        end
      fun row (_, i : Info) =
        [Int.toString (#symbols i) ^ " symbols, " ^ Int.toString (List.length (!(#places i))) ^ " occurrences: " ^
           termToString (#example i),
         "    in " ^ placesText i]
    in
      ("Repeated patterns: " ^ Int.toString (List.length rows)) ::
      ("(" ^ Int.toString minSymbols ^ " or more symbols, twice or more; the most text first)") :: "" ::
      List.concat (List.map row rows)
    end
end;
