(* program/obt/site/rule_names_tex.ML: the names of the rules (type_declarations.ML), such as Sum.intro.1, for the articles on the rules of
   the systems with a theory file. Writes docs/reference/rules/rule_names/NAME.tex, one line \rulename{NAME OF THE RULE}{WHAT IT PROVES} for
   each rule of a type; docs/reference/rules/rule_names.tex reads them.
   [WHY] The names are computed from the theory file each time that the articles are built (tools/build_models.sh), so an article cannot
   disagree with the outline. The files are not committed.
   Run from program/: poly -q --use obt/site/rule_names_tex.ML --eval "OS.Process.exit OS.Process.success" *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_declarations.ML";

structure RuleNamesTex =
struct
local
  open ObtTypeChecker
  (* The braces keep -- and << from becoming one sign. *)
  val escaped = String.translate (fn c => case c of
      #"\\" => "\\textbackslash{}" | #"~" => "\\textasciitilde{}" | #"^" => "\\textasciicircum{}"
    | #"-" => "{-}" | #"<" => "{<}" | #">" => "{>}" | #"'" => "\\textquotesingle{}"
    | _ => if Char.contains "{}_#$%&" c then "\\" ^ String.str c else String.str c)
  (* x. (B x) as an argument is written B, as in the files. An argument with its own sign, as in (Pi (x : A) -> (B x)), stays. *)
  fun short (Sym (f, [([], a), ([x], b)])) = Sym (f, [([], short a), ([x], short b)])
    | short (Sym (f, args)) = Sym (f, List.map
        (fn (xs, t as Meta (m, ts)) => if ts = List.map Var xs then ([], Meta (m, [])) else abstraction (xs, short t)
          | (xs, t) => abstraction (xs, short t)) args)
    | short (Meta (m, args)) = Meta (m, List.map short args)
    | short t = t
  (* [WHY] show writes (f x. b c), where one cannot see the end of the body; the files write (f (x. b) c). The text stands as a name. *)
  and abstraction ([], t) = ([], t)
    | abstraction (xs, t) =
        ([], Meta ("(" ^ String.concat (List.map (fn x => hd (String.fields (fn c => c = #"%") x) ^ ". ") xs) ^ show t ^ ")", []))
  val shown = show o short
  (* A computation rule is known by its two sides; its type is left out. *)
  fun proved ({ subject, other, ty, ... } : Rule) =
    case other of SOME u => shown subject ^ " =COMP= " ^ shown u | NONE => shown subject ^ " : " ^ shown ty
  fun file_text path = let val i = TextIO.openIn path in TextIO.inputAll i before TextIO.closeIn i end
in
  (* path: from program/. The rules of a file that it uses are in the article on that file. abbreviations: the blocks with a computation rule
     are abbreviations and no types, as in ZFCT (ZFCT_html_generator.ML). *)
  fun lines {path, abbreviations} =
    let
      (* SimplexTT is written in the files that it uses *)
      val own = case List.map #2 (TypeDeclarations.read ["Type"] (file_text path)) of
                    [] => List.map #2 (TypeDeclarations.read ["Type"] (theory_file_text path)) | names => names
      fun rules (b, sections) = List.concat (List.map (fn (s, rs) => ListPair.zip (TypeDeclarations.names (b, s, rs), rs)) sections)
      fun is_type (_, sections) =
        not (abbreviations andalso List.exists (List.exists (fn { other, ... } : Rule => isSome other) o #2) sections)
    in List.concat (List.mapPartial
         (fn TypeBlock (block as (b, _)) =>
               if List.exists (fn n => n = b) own andalso is_type block
               then SOME (List.map (fn (n, r) => "\\rulename{" ^ escaped n ^ "}{" ^ escaped (proved r) ^ "}\n") (rules block)) else NONE
           | _ => NONE) (read (theory_file_text path))) end

  val folder = "../docs/reference/rules/rule_names"
  fun write (name, path) =
    let val out = TextIO.openOut (folder ^ "/" ^ name ^ ".tex")
    in TextIO.output (out, String.concat (lines {path = path, abbreviations = name = "zfct"})); TextIO.closeOut out end
end
end;

val () = if OS.FileSys.access (RuleNamesTex.folder, []) then () else OS.FileSys.mkDir RuleNamesTex.folder;
val () = List.app (fn name => RuleNamesTex.write (name, "obt/" ^ name ^ ".obt"))
  ["rocq", "lean3", "lean4", "hott", "dihott", "antt", "hiobtt", "cuagda", "simplextt", "isabelle", "metamath", "zfct"];
val () = RuleNamesTex.write ("mktd3", "mktd3/theories/mktd3_types.obt");
