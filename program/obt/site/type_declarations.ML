(* program/obt/site/type_declarations.ML: the Type blocks of a theory file as entries of an outline (kind TypeDeclaration), and the names of
   their rules (decision systems/type-declarations).

   A rule has no name in the file. Its name is computed from its place: the name of the block, the section, and a number when the section has
   several rules: Sum.form, Sum.intro.1, Sum.intro.2, Sum.elim.
   [WHY] A written name could contradict its place, and obt_type_checker.ML, which is trusted, would have to read it. No name of a theory file
   contains a dot, so no rule has the name of a symbol.
   Loaded by type_theory_pages.ML, after obt_type_checker.ML. *)

structure TypeDeclarations =
struct
  val sections = [("Formation", "form"), ("Introduction", "intro"), ("Elimination", "elim"), ("Computation", "comp"), ("Uniqueness", "uniq"),
                  ("Typing", "typing")]
  fun short section =
    case List.find (fn (s, _) => s = section) sections of
        SOME (_, w) => w | NONE => raise Fail ("type_declarations.ML: unknown section " ^ section)

  (* the names of the rules of one section of a block *)
  fun names (block, section, rules : 'a list) : string list =
    let val stem = block ^ "." ^ short section
    in case rules of [_] => [stem] | _ => List.tabulate (List.length rules, fn i => stem ^ "." ^ Int.toString (i + 1)) end

  (* What the type checker does not keep of the text of a Type block: the comments and the number of its parameters. Remark: a line of a
     comment, without the sign; Rule: the next rule of the block. *)
  datatype item = Section of string | Remark of string | Rule
  type written = {above : string list, parameters : int, items : item list}

  (* the text of a line without its comment, and the comment; a line of a comment may be empty *)
  fun parted line =
    let val (code, rest) = Substring.splitl (fn c => c <> #"#") (Substring.full line)
    in (Substring.string code,
        if Substring.isEmpty rest then NONE
        else SOME (let val said = Substring.string (Substring.triml 1 rest) in if String.isPrefix " " said then String.extract (said, 1, NONE) else said end)) end
  fun is_blank s = CharVector.all Char.isSpace s
  (* the words, and the signs ( ) ; as words of their own *)
  fun words s = String.tokens Char.isSpace
    (String.translate (fn c => if Char.contains "();" c then " " ^ String.str c ^ " " else String.str c) s)
  (* a heading of the file, "# = Title", or a line that separates is no comment about the block below it *)
  fun is_separator s = case String.tokens Char.isSpace s of
      w :: _ => CharVector.all (fn c => c = #"=") w orelse String.isPrefix "---" w | [] => false

  (* the blocks that begin with one of the words, in the order of the text: (word, name, what is written) *)
  fun read (block_words : string list) (text : string) : (string * string * written) list =
    let
      (* one block, from the words of its first line on; depth: of the parentheses *)
      fun items ([], state) = state
        | items (line :: rest, state) =
            let
              val (code, said) = parted line
              fun word (w, (parameters, depth, found, ended)) =
                if ended then (parameters, depth, found, ended) else
                case w of
                    "(" => (if depth = 0 andalso null found then parameters + 1 else parameters, depth + 1, found, ended)
                  | ")" => (parameters, depth - 1, found, ended)
                  | ";" => (parameters, depth, Rule :: found, ended)
                  | "End" => (parameters, depth, found, true)
                  | _ => if depth = 0 andalso List.exists (fn (s, _) => s = w) sections then (parameters, depth, Section w :: found, ended)
                         else (parameters, depth, found, ended)
              val (parameters, depth, found, ended) = List.foldl word state (words code)
              val found = case said of SOME s => if ended orelse null found then found else Remark s :: found | NONE => found
            in if ended then (parameters, depth, found, ended) else items (rest, (parameters, depth, found, ended)) end
      fun go ([], _, done) = List.rev done
        | go (line :: rest, above, done) =
            let val (code, said) = parted line in
              if is_blank code then
                go (rest, case said of SOME s => if is_separator s then [] else s :: above | NONE => [], done)
              else
                case String.tokens Char.isSpace code of
                    w :: name :: _ =>
                      if List.exists (fn b => b = w) block_words andalso String.isPrefix w line then
                        let
                          (* the word and the name are no part of the parameters *)
                          val first = String.extract (line, size w, NONE)
                          val (parameters, _, found, _) =
                            if w = "Type" then items (first :: rest, (0, 0, [], false)) else (0, 0, [], true)
                        in go (rest, [], (w, name, {above = List.rev above, parameters = parameters, items = List.rev found}) :: done) end
                      else go (rest, [], done)
                  | _ => go (rest, [], done)
            end
    in go (String.fields (fn c => c = #"\n") text, [], []) end
end;
