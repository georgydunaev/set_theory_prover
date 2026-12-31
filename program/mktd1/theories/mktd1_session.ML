(**
  program/mktd1/theories/mktd1_session.ML
  PLAN 8, point 4: a session that checks a .mktd1 proof while it is being written. tools/mktd1_session.py starts it with the
  library loaded and talks with the person; this file is the part that knows the proofs.
  One request is one line, a declaration as far as it is written, as String.toString writes it: "lemma t : A --> A" or
  "lemma t : A --> A; assume h; show A by h;". The answer is some of the lines (each text as String.toString writes it)
      CHECKED NAME TAB FORMULA    the lemma is complete, and the pedestal has accepted it; it can be cited from now on
      DONE KEYWORD                another declaration was read
      OPEN BLOCK                  every step so far is accepted, and the proof goes on, in the block "session: t, have r"
      REFUSED MESSAGE             the last step is refused, with the message of the reader
      FACT NAME TAB FORMULA       after OPEN and REFUSED: what is known here
      TOSHOW FORMULA              what is left to show in this block
      SHOWN [FORMULA TAB WANTED]  its show is there and qed must follow; with formulas if it shows another one than is wanted
      BRANCH KEYWORD              "case" or "part": the block needs one more branch, and TOSHOW is what that branch shows
      WAIT                        a rule: its steps are checked when its qed is there
  and ends with the line END. Formulas are written as Mktd1Reader.readable writes them.

  [WHY] Not trusted, like the reader: a theorem comes only from Mktd1Reader.lemma, by the pedestal.
  [WHY] Each request repeats the declaration from its beginning, so that the session keeps no state of its own inside a proof:
  a step is taken back by leaving it out. The proofs that a person types are short enough for it.
**)
(* [WHY] No use of the reader here: the saved state (tools/heap_debug.sh) has it, and a second reader would not
   know what the library has declared. *)
structure Mktd1Session =
struct
  open Mktd1Reader
  val file = "session"
  val abbrevs : Abbrev list ref = ref []

  fun say key texts = print (key ^ (if null texts then "" else " " ^ String.toString (String.concatWith "\t" texts)) ^ "\n")

  fun sayPlace () =
    case !place of
        NONE => ()
      | SOME { facts, toShow, shown = done, branch, ... } =>
          (List.app (fn (n, fm) => say "FACT" [n, readable fm]) (knownFacts facts);
           (case branch of SOME kw => say "BRANCH" [kw] | NONE => ());
           case (done, toShow) of
               (NONE, SOME fm) => say "TOSHOW" [readable fm]
             | (NONE, NONE) => ()
             (* [WHY] The reader compares only at the qed, whose message can be far from the mistake. *)
             | (SOME fm, SOME wanted) => if sameFormula (fm, wanted) then say "SHOWN" [] else say "SHOWN" [readable fm, readable wanted]
             | (SOME _, NONE) => say "SHOWN" [])

  fun nothingAfter where_ ([] : string list) = ()
    | nothingAfter where_ (s :: _) = fail where_ ("a step after the last qed: " ^ s)

  fun declaration (text : string) : unit =
    case pieces (stripComments text) of
        [] => say "DONE" [""]
      | d :: ds =>
          (case firstWord d of
               ("lemma", rest) =>
                 let
                   val (name, more) = splitColon file rest
                   (* the statement alone is an open proof, too *)
                   val (head, first) = case splitProof more of SOME hf => hf | NONE => (more, "")
                   (* [WHY] The pedestal would refuse the name only at the last qed. *)
                   val _ = if List.exists (fn n => n = name) (Thm.named_theorems ())
                              andalso not (sameFormula (concl (Thm.check (Prf_id (PThm_prf name))), formula (!abbrevs) file head))
                           then fail (file ^ ": " ^ name) "already names another statement" else ()
                 in case lemma file (!abbrevs) name head (if first = "" then ds else first :: ds) of
                        (Lemma { statement, ... }, after) => (nothingAfter (file ^ ": " ^ name) after; say "CHECKED" [name, readable statement])
                      | _ => ()
                 end
             | ("rule", rest) =>
                 if (ignore (collectRulePieces file ds); true) handle Mktd1Error _ => false
                 then (nothingAfter file (#2 (readRule file (!abbrevs) rest ds)); say "DONE" ["rule"])
                 else say "WAIT" []
             | ("abbrevFm", rest) => (readAbbrev abbrevs file rest; say "DONE" ["abbrevFm"])
             | ("abbrevTerm", rest) => (readAbbrev abbrevs file rest; say "DONE" ["abbrevTerm"])
             | ("definition", rest) => (ignore (readDefinition file (!abbrevs) rest); say "DONE" ["definition"])
             | ("defAlias", rest) => (readDefAlias file rest; say "DONE" ["defAlias"])
             | ("section", _) => say "DONE" ["section"]
             | ("subsection", _) => say "DONE" ["subsection"]
             | ("theory", "MKTD1A") => say "DONE" ["theory"]
             | (kw, _) => fail file ("unknown declaration " ^ kw))

  fun answer (text : string) : unit =
    let
      val _ = place := NONE
      fun refused m = (say "REFUSED" [m]; sayPlace ())
    in
      declaration text
      handle Mktd1Error m =>
               (case !place of
                    SOME { ended = true, block, ... } => (say "OPEN" [block]; sayPlace ())
                  | _ => refused m)
           | e => refused (file ^ ": " ^ exnMessage e)
    end

  fun run () : unit =
    case TextIO.inputLine TextIO.stdIn of
        NONE => ()
      | SOME line =>
          ((case String.fromString (String.substring (line, 0, String.size line - 1)) of
                SOME text => answer text
              | NONE => say "REFUSED" ["session: the request cannot be read"]);
           print "END\n"; TextIO.flushOut TextIO.stdOut; run ())
end;
