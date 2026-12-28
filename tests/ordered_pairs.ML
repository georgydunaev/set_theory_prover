(* The interface of ordered pairs (program/mktd1/library/ordered_pairs.ML), after mktd1/main/all.ML: a law that states
   another formula is refused. That the structures have the right laws is checked when they load. *)
local
  open PairLaw
  fun refused f = (f (); false) handle PairLawError _ => true
  fun setPair pair pair_set =
    checkSetPair { pair = pair, pair_set = pair_set, injective_on_sets = KuratowskiPair.injective_on_sets }
  fun classPair projection =
    let open DunaevPair in
      checkClassPair
        { pair = pair, first = projection, second = second, parts = parts, first_of_pair = first_of_pair,
          second_of_pair = second_of_pair, injective = injective, pair_set = pair_set, set_iff = set_iff,
          not_empty = not_empty, no_empty_member = no_empty_member, in_powers = in_powers }
    end
  fun tags untag_mark =
    checkTags { mark = TaggedElement.mark, untag = TaggedElement.untag, untag_mark = untag_mark,
                untag_set = TaggedElement.untag_set }
  val trials =
    [("the laws as they are", fn () => (setPair KuratowskiPair.pair KuratowskiPair.pair_set; classPair DunaevPair.first;
                                        tags TaggedElement.untag_mark), false),
     ("one law in the place of another", fn () => setPair KuratowskiPair.pair KuratowskiPair.injective_on_sets, true),
     ("the laws of one pair for the other", fn () => setPair DunaevPair.pair KuratowskiPair.pair_set, true),
     ("exchanged projections", fn () => classPair DunaevPair.second, true),
     ("a tag that is not taken off", fn () => tags TaggedElement.untag_set, true)]
  val wrong = List.mapPartial (fn (what, f, expected) => if refused f = expected then NONE else SOME what) trials
in
val () = List.app (fn w => print ("ordered_pairs FAILED: " ^ w ^ "\n")) wrong
val () = if null wrong then print "ordered_pairs: OK\n" else ()
end;
