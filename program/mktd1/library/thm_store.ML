(** ThmStore: save and load theorems as the canonical text of their proof terms.

  toText th          Sexp text of Codec.enc_Prf (ThmWithPrf.prf th), one line
  fromText s         ThmWithPrf.check of the decoded proof: the pedestal derives the
                     statement again, so text can never introduce an unchecked theorem
  save path th       write toText th and a newline to the file path
  load path          fromText of the file's contents
  sameStmt (a, b)    the two theorems have syntactically identical statements

  saveTheory path names   the named theorems names and every named theorem they cite,
                          one line each, (Theorem "name" proof), in the order they were
                          entered, so every citation refers to an earlier line
  loadTheory path         check each line's proof in order and enter it under its name
                          (ThmWithPrf.name_theorem); returns the names

[WHY a theory file] A named theorem's proof is a citation PThm_prf "name" to the session's
table (07_theorems.ML, #8220), so one proof alone does not stand by itself. The file holds
each named theorem once, with its own proof, and loading rebuilds the table by checking.

[WHY the proof, not the statement] A stored statement would have to be trusted; a stored
proof is checked on load. Comparing the reloaded statement with an expected one is
sameStmt, under the global syntactic order (mktd1/pedestal/codec.ML.dev.md).

Malformed text, an unknown constructor, a non-canonical UnorderedList or a proof the
pedestal rejects all raise (Sexp.Codec or the pedestal's exception).
**)
structure ThmStore =
struct
  fun toText (th : ThmWithPrf.Thm) : string = Sexp.toString (Codec.enc_Prf (ThmWithPrf.prf th))

  fun fromText (s : string) : ThmWithPrf.Thm = ThmWithPrf.check (Codec.dec_Prf (Sexp.fromString s))

  fun sameStmt (a, b) =
    Sexp.compareBy Codec.enc_Stmt_Expre_sion
      (ThmWithPrf.Stmt_Expression a, ThmWithPrf.Stmt_Expression b) = EQUAL

  fun save (path : string) (th : ThmWithPrf.Thm) : unit =
    let val out = TextIO.openOut path
    in TextIO.output (out, toText th ^ "\n"); TextIO.closeOut out end

  fun load (path : string) : ThmWithPrf.Thm =
    let val ins = TextIO.openIn path
        val s = TextIO.inputAll ins
    in TextIO.closeIn ins; fromText s end

  (* The names a proof cites, read off its encoding. *)
  fun citations (p : Prf) : string list =
    let
      fun walk (Sexp.SNode ("PThm_prf", [Sexp.SAtom n]), acc) = n :: acc
        | walk (Sexp.SNode (_, xs), acc) = List.foldl walk acc xs
        | walk (Sexp.SAtom _, acc) = acc
    in walk (Codec.enc_Prf p, []) end

  fun ownProof nm = ThmWithPrf.prf (ThmWithPrf.named_theorem nm)

  (* The names closed under citation, in the order they were entered. *)
  fun closure (names : string list) : string list =
    let
      fun mem x l = List.exists (fn y => y = x) l
      fun add (nm, seen) = if mem nm seen then seen
                           else List.foldl add (nm :: seen) (citations (ownProof nm))
      val needed = List.foldl add [] names
    in List.filter (fn nm => mem nm needed) (ThmWithPrf.named_theorems ()) end

  fun entry nm = Sexp.SNode ("Theorem", [Sexp.SAtom nm, Codec.enc_Prf (ownProof nm)])

  fun saveTheory (path : string) (names : string list) : unit =
    let val out = TextIO.openOut path
    in List.app (fn nm => TextIO.output (out, Sexp.toString (entry nm) ^ "\n")) (closure names);
       TextIO.closeOut out
    end

  fun loadLine (line : string) : string =
    case Sexp.fromString line of
        Sexp.SNode ("Theorem", [Sexp.SAtom nm, p]) =>
          (ignore (ThmWithPrf.name_theorem nm (ThmWithPrf.check (Codec.dec_Prf p))); nm)
      | _ => raise Sexp.Codec "ThmStore: expected (Theorem name proof)"

  fun loadTheory (path : string) : string list =
    let
      val ins = TextIO.openIn path
      fun loop acc = case TextIO.inputLine ins of
          NONE => List.rev acc
        | SOME l => if CharVector.all Char.isSpace l then loop acc else loop (loadLine l :: acc)
      val names = loop [] handle e => (TextIO.closeIn ins; raise e)
    in TextIO.closeIn ins; names end
end;
