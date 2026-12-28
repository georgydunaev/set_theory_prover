(**
  program/mktd1/site/derivation_reader.ML
  Reads the data of a derivation (MKTD1A/proofs/NAME.json, written by derivations.ML) and writes every name out: the
  result has the steps with their whole sequents (#8531). It uses nothing of the pedestal and nothing of the writer.
  mktd1_outline.ML reads every file that it has written and compares the result with the proof.
  Refused: a name that is used before its line, and every form that program/shared/html/outline_format.md does not describe.
**)

signature DERIVATION_READER =
sig
  exception Refused of string
  datatype premise = Step of int | Result of string
  datatype rule = Constructor of string * string option | Alias of string
  type step = {rule : rule, premises : premise list, theory : string, context : string, formula : string}
  val read : string -> {postulates : string list, names : int, steps : step list}
end;

structure DerivationReader :> DERIVATION_READER =
struct
  exception Refused of string
  datatype premise = Step of int | Result of string
  datatype rule = Constructor of string * string option | Alias of string
  type step = {rule : rule, premises : premise list, theory : string, context : string, formula : string}

  datatype json = String of string | Number of int | List of json list | Object of (string * json) list

  fun parse s : json =
    let
      val n = size s
      fun refuse i what = raise Refused (what ^ " at byte " ^ Int.toString i)
      fun at i = if i < n then String.sub (s, i) else refuse i "the text ends"
      fun skip i = if i < n andalso Char.isSpace (String.sub (s, i)) then skip (i + 1) else i
      fun expect c i = let val i = skip i in if at i = c then i + 1 else refuse i ("no " ^ String.str c) end
      fun string (start, i, out) =
        case at i of
            #"\"" => (String.concat (List.rev (String.substring (s, start, i - start) :: out)), i + 1)
          | #"\\" =>
              let val c = case at (i + 1) of #"n" => "\n" | #"r" => "\r" | #"t" => "\t" | #"\"" => "\"" | #"\\" => "\\"
                                           | _ => refuse i "an unknown escape"
              in string (i + 2, i + 2, c :: String.substring (s, start, i - start) :: out) end
          | _ => string (start, i + 1, out)
      fun number (i, k) = if i < n andalso Char.isDigit (String.sub (s, i))
                          then number (i + 1, 10 * k + Char.ord (String.sub (s, i)) - Char.ord #"0") else (k, i)
      (* the elements up to the closing bracket *)
      fun several (close, element) i =
        let fun more (i, out) =
              let val (x, i) = element i val i = skip i
              in if at i = #"," then more (i + 1, x :: out) else (List.rev (x :: out), expect close i) end
        in if at (skip i) = close then ([], skip i + 1) else more (i, []) end
      fun value i =
        let val i = skip i
        in case at i of
               #"\"" => let val (x, i) = string (i + 1, i + 1, []) in (String x, i) end
             | #"[" => let val (xs, i) = several (#"]", value) (i + 1) in (List xs, i) end
             | #"{" => let val (xs, i) = several (#"}", field) (i + 1) in (Object xs, i) end
             | #"-" => if Char.isDigit (at (i + 1)) then let val (k, i) = number (i + 1, 0) in (Number (~k), i) end
                       else refuse i "no number"
             | c => if Char.isDigit c then let val (k, i) = number (i, 0) in (Number k, i) end else refuse i "no value"
        end
      and field i =
        let val i = expect #"\"" i
            val (name, i) = string (i, i, [])
            val (x, i) = value (expect #":" i)
        in ((name, x), i) end
      val (result, i) = value 0
    in if skip i = n then result else refuse i "a text after the end" end

  fun read s =
    let
      val (postulates, lines) =
        case parse s of
            Object [("postulates", List ps), ("lines", List ls)] =>
              (List.map (fn String p => p | _ => raise Refused "a postulate is not a string") ps, ls)
          | _ => raise Refused "not the data of a derivation"
      val names = Array.array (List.length lines + 1, "")
      val count = ref 0
      fun name k = if 1 <= k andalso k <= !count then Array.sub (names, k)
                   else raise Refused ("the name " ^ Int.toString k ^ " is used before its line")
      fun piece (String t) = t
        | piece (Number k) = if k < 0 then "(" ^ name (~k) ^ ")" else name k
        | piece _ = raise Refused "a text has a part that is neither a string nor a number"
      fun text (List ps) = String.concat (List.map piece ps)
        | text t = piece t
      fun premise (Number k) = Step k | premise (String r) = Result r | premise _ = raise Refused "a premise"
      fun rule (("alias", String a) :: rest) = (Alias a, rest)
        | rule (("rule", String c) :: ("definition", String d) :: rest) = (Constructor (c, SOME d), rest)
        | rule (("rule", String c) :: rest) = (Constructor (c, NONE), rest)
        | rule _ = raise Refused "a line that is neither a name nor a step"
      fun define t = let val t = text t in count := !count + 1; Array.update (names, !count, t) end
      fun line (Object [("context", t)], steps) = (define t; steps)
        | line (Object [("formula", t)], steps) = (define t; steps)
        | line (Object [("term", t)], steps) = (define t; steps)
        | line (Object fields, (n, steps)) =
            let
              val (rule, rest) = rule fields
              val (premises, rest) = case rest of ("premises", List ps) :: rest => (List.map premise ps, rest) | _ => ([], rest)
              val _ = List.app (fn Step k => if 1 <= k andalso k <= n then () else raise Refused "a premise that is no earlier step"
                                 | Result _ => ()) premises
            in case rest of
                   [("sequent", List [t, c, f])] =>
                     (n + 1, {rule = rule, premises = premises, theory = text t, context = text c, formula = text f} :: steps)
                 | _ => raise Refused "a step without a sequent"
            end
        | line _ = raise Refused "a line is not an object"
      val (_, steps) = List.foldl line (0, []) lines
    in {postulates = postulates, names = !count, steps = List.rev steps} end
end;
