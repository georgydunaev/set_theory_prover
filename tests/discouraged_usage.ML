(* The labels "usage discouraged" (decision systems/discouraged-usage; program/shared/libs/discouraged_usage.ML).

   After mktd1/main/all.ML: every label names entries that exist, no entry to use instead is discouraged itself, and a
   discouraged entry is cited only by the theorems that its label allows. [WHY] For a model-specific entry this means: the
   other proofs hold for any construction with the theorems to use, and a new construction repairs only the proofs named here.
   A citation is one in a theorem's own proof, not one through another theorem. *)
local
  open DiscouragedUsage
  fun cited name = EntryProofs.cited (Thm.named_theorem name)
  val names = Thm.named_theorems ()
  (* [WHY] With OBELISK_ALL_CONGRUENCE=1 (verify_pedestals.sh) every definition has a congruence lemma, made from the definition itself.
     Such a lemma is a check and no use of the definition, unless a label names it. *)
  val generated = List.map (fn nm => DefGen.lemma_name nm "congruence") DefGenApplied.congruence_theorems
  val named = List.concat (List.map (fn (_, { allowed, ... } : Advice) => allowed) (labels ()))
  val citations = List.map (fn n => (n, cited n)) (List.filter (fn n => not (member generated n) orelse member named n) names)
  val entries = List.map #1 entry_registry
  val found = faults { labels = labels (), known = fn x => member entries x orelse member names x, citations = citations }

  (* the check itself finds each kind of fault *)
  val label1 : Advice = { reason = ModelSpecific, use = ["law"], allowed = ["old"] }
  fun trial labels citations = faults { labels = labels, known = member ["made", "law", "old", "new"], citations = citations }
  val good = [("law", ["made"]), ("old", ["made"]), ("new", ["law"])]
  val trials =
    [("a clean table", trial [("made", label1)] good, 0),
     ("a new use", trial [("made", label1)] (("new", ["made"]) :: good), 1),
     ("an allowed use that is gone", trial [("made", label1)] [("law", ["made"])], 1),
     ("an unknown entry", trial [("typo", { reason = Unchecked, use = [], allowed = [] })] good, 1),
     ("an unknown entry to use", trial [("made", { reason = Weaker, use = ["typo"], allowed = ["law", "old"] })] good, 1),
     ("a circle", trial [("made", label1), ("law", { reason = Weaker, use = ["made"], allowed = ["new"] })] good, 2)]
  fun refused f = (f (); false) handle DiscouragedError _ => true
  val refusals =
    [("a reason without an entry to use", fn () => label "trial_1" { reason = Weaker, use = [], allowed = [] }),
     ("an entry that names itself", fn () => label "trial_2" { reason = Weaker, use = ["trial_2"], allowed = [] }),
     ("a name given twice", fn () => label "trial_3" { reason = Weaker, use = ["a"], allowed = ["a"] })]
  val wrong = List.mapPartial (fn (what, fs, n) => if length fs = n then NONE else SOME (what ^ ": " ^ String.concatWith " | " fs)) trials
              @ List.mapPartial (fn (what, f) => if refused f then NONE else SOME (what ^ ": accepted")) refusals
in
val () = List.app (fn f => print ("discouraged_usage FAILED: " ^ f ^ "\n")) (found @ wrong)
val () = if null (found @ wrong) then print "discouraged_usage: OK\n" else ()
end;
