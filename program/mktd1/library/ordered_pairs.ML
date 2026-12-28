(**
  program/mktd1/library/ordered_pairs.ML

  The interface of tags and ordered pairs. This file is the place where they are explained; other files link here.

    TAGGED_ELEMENT      puts a tag on each element of a class and gets the elements back
    SET_ORDERED_PAIR    a pair that determines its parts when both are sets
    CLASS_ORDERED_PAIR  a pair that determines its parts for all classes, proper ones included

    TaggedElement    : TAGGED_ELEMENT
    KuratowskiPair   : SET_ORDERED_PAIR
    DunaevPair       : CLASS_ORDERED_PAIR     (A, B) puts together A with the tag set1 and B with the tag set2
    DunaevPairOfSets : SET_ORDERED_PAIR       the same pair, used on sets only

    PAIR_RULES          the laws of a CLASS_ORDERED_PAIR as rules on theorems, for proofs in SML
    DunaevPairRules  : PAIR_RULES             the rules of DunaevPair; the library files open it

  Why there are two pairs, and why proofs cite these laws and not the definitions: decision mktd1/pair-interface.

  [WHY] In SML the type of a law is Thm, so a signature cannot say what a law states. The formula in the comment after
  each law is therefore compared with the theorem when this file is loaded (functors Checked...); a structure with a
  law that states something else does not load.
  [WHY] The structures name theorems proved elsewhere and copy no proof. The definitions of the tags and of the Dunaev
  pair stay in mktd1/pedestal/06_definitions.ML, because the definitions of the pedestal use the pair.
**)

signature TAGGED_ELEMENT =
sig
  val element : Class.Expression * Class.Expression -> Class.Expression  (* (a, n): the set a with the tag n *)
  val mark    : Class.Expression * Class.Expression -> Class.Expression  (* (A, n): each element of A with the tag n *)
  val untag   : Class.Expression * Class.Expression -> Class.Expression  (* (n, L): what has the tag n in L *)

  val element_definition : PedestalDefinitions.def_cert
  val mark_definition    : PedestalDefinitions.def_cert
  val untag_definition   : PedestalDefinitions.def_cert

  val untag_mark : Thm  (* forall A n. n set --> untag(n, mark(A, n)) = A *)
  val untag_set  : Thm  (* forall n L. L set --> untag(n, L) set *)
end;

signature SET_ORDERED_PAIR =
sig
  val pair       : Class.Expression * Class.Expression -> Class.Expression
  val definition : PedestalDefinitions.def_cert

  val pair_set          : Thm  (* forall a b. a set /\ b set --> pair(a, b) set *)
  val injective_on_sets : Thm  (* forall a b c d. (a set /\ b set) /\ (c set /\ d set) -->
                                    pair(a, b) = pair(c, d) --> a = c /\ b = d *)
end;

signature CLASS_ORDERED_PAIR =
sig
  val pair   : Class.Expression * Class.Expression -> Class.Expression
  val first  : Class.Expression -> Class.Expression
  val second : Class.Expression -> Class.Expression
  val parts  : Class.Expression -> (Class.Expression * Class.Expression) option  (* of the term pair(A, B): A and B *)

  val definition        : PedestalDefinitions.def_cert
  val first_definition  : PedestalDefinitions.def_cert
  val second_definition : PedestalDefinitions.def_cert

  val first_of_pair   : Thm  (* forall A B. first(pair(A, B)) = A *)
  val second_of_pair  : Thm  (* forall A B. second(pair(A, B)) = B *)
  val injective       : Thm  (* forall A B C D. pair(A, B) = pair(C, D) --> A = C /\ B = D *)
  val pair_set        : Thm  (* forall A B. A set /\ B set --> pair(A, B) set *)
  val set_iff         : Thm  (* forall A B. pair(A, B) set <--> A set /\ B set *)
  val not_empty       : Thm  (* forall A B. ~(pair(A, B) = EmptySet) *)
  val no_empty_member : Thm  (* forall A B. ~(EmptySet in pair(A, B)) *)
  val in_powers       : Thm  (* forall A B K. A c= K /\ B c= K --> pair(A, B) c= Power(Power(Power(Power(K)))) *)
end;

structure PairLaw =
struct
  exception PairLawError of string

  local open GlobVar in
    val A = EVar vA and B = EVar vB and C = EVar vC and D = EVar vD
  end

  (* th at the classes args states the formula expected
     [WHY] Compared at arguments, since the bound names of a theorem are those of the file that proves it. *)
  fun check law th args expected =
    if SeqKitBase.concl (SeqKitBase.allE (EqSubst.freshen th) args) = expected then ()
    else raise PairLawError (law ^ " does not state the formula in mktd1/library/ordered_pairs.ML")

  fun injectivity pair = Impl (Eq (pair (A, B)) (pair (C, D))) (And (Eq A C) (Eq B D))

  (* The laws of each signature. [WHY] Functions on records, since SML cannot catch the exception of a functor
     application; so tests/ordered_pairs.ML can show that a wrong law is refused. *)
  fun checkTags { mark, untag, untag_mark, untag_set } =
    (check "untag_mark" untag_mark [A, B] (Impl (Set B) (Eq (untag (B, mark (A, B))) A));
     check "untag_set" untag_set [A, B] (Impl (Set B) (Set (untag (A, B)))))

  fun checkSetPair { pair, pair_set, injective_on_sets } =
    (check "pair_set" pair_set [A, B] (Impl (And (Set A) (Set B)) (Set (pair (A, B))));
     check "injective_on_sets" injective_on_sets [A, B, C, D]
       (Impl (And (And (Set A) (Set B)) (And (Set C) (Set D))) (injectivity pair)))

  fun checkClassPair { pair, first, second, parts, first_of_pair, second_of_pair, injective, pair_set, set_iff,
                       not_empty, no_empty_member, in_powers } =
    let
      val p = pair (A, B)
      val empty = EInject CHEmptySet
    in
      if parts p = SOME (A, B) then () else raise PairLawError "parts does not take pair(A, B) apart";
      check "first_of_pair" first_of_pair [A, B] (Eq (first p) A);
      check "second_of_pair" second_of_pair [A, B] (Eq (second p) B);
      check "injective" injective [A, B, C, D] (injectivity pair);
      check "pair_set" pair_set [A, B] (Impl (And (Set A) (Set B)) (Set p));
      check "set_iff" set_iff [A, B] (EInject (HP (TpIff (Set p, And (Set A) (Set B)))));
      check "not_empty" not_empty [A, B] (Neg (Eq p empty));
      check "no_empty_member" no_empty_member [A, B] (Neg (In empty p));
      check "in_powers" in_powers [A, B, C]
        (Impl (And (Sub A C) (Sub B C)) (Sub p (Power (Power (Power (Power C))))))
    end
end;

functor CheckedTaggedElement (T : TAGGED_ELEMENT) : TAGGED_ELEMENT =
struct
  open T
  val () = PairLaw.checkTags { mark = mark, untag = untag, untag_mark = untag_mark, untag_set = untag_set }
end;

functor CheckedSetPair (P : SET_ORDERED_PAIR) : SET_ORDERED_PAIR =
struct
  open P
  val () = PairLaw.checkSetPair { pair = pair, pair_set = pair_set, injective_on_sets = injective_on_sets }
end;

functor CheckedClassPair (P : CLASS_ORDERED_PAIR) : CLASS_ORDERED_PAIR =
struct
  open P
  val () = PairLaw.checkClassPair
    { pair = pair, first = first, second = second, parts = parts, first_of_pair = first_of_pair,
      second_of_pair = second_of_pair, injective = injective, pair_set = pair_set, set_iff = set_iff,
      not_empty = not_empty, no_empty_member = no_empty_member, in_powers = in_powers }
end;

(* A pair for all classes is a pair for sets. *)
functor SetPairOfClassPair (P : CLASS_ORDERED_PAIR) : SET_ORDERED_PAIR = CheckedSetPair (
struct
  val pair = P.pair
  val definition = P.definition
  val pair_set = P.pair_set
  local
    open GlobVar PairLaw SeqKitBase
    val sets = And (And (Set A) (Set B)) (And (Set C) (Set D))
    val law = allE (EqSubst.freshen P.injective) [A, B, C, D]
    val equal = Eq (pair (A, B)) (pair (C, D))
  in
    val injective_on_sets =
      allI vA (allI vB (allI vC (allI vD (impI (impI (use law (hyp [equal, sets] equal)))))))
  end
end);

structure TaggedElement = CheckedTaggedElement (
struct
  val element = tagged_element
  val mark = mark_of
  fun untag (n, l) = EInject (CHSymClass "pr" [n, l])
  val element_definition = def_tagged_element_cert
  val mark_definition = def_mark_cert
  val untag_definition = def_tagged_projection_cert
  val untag_mark = Mktd1Reader.theorem "lem_tagged_projection_of_mark"
  val untag_set = Mktd1Reader.theorem "lem_tagged_projection_set"
end);

structure KuratowskiPair = CheckedSetPair (
struct
  fun pair (a, b) = EInject (CHSymClass "opairK" [a, b])
  val definition = PedestalDefinitions.lookup_cert "def_kuratowski_pair"
  val pair_set = Mktd1Reader.theorem "lem_kuratowski_pair_set"
  val injective_on_sets = Mktd1Reader.theorem "lem_kuratowski_pair_injective"
end);

structure DunaevPair = CheckedClassPair (
struct
  fun pair (a, b) = EInject (CHOPair (a, b))
  val first = CPr1
  val second = CPr2
  fun parts (EInject h) = destCHOPair h
    | parts _ = NONE
  val definition = def_dunaev_opair_cert
  val first_definition = def_pr1_cert
  val second_definition = def_pr2_cert
  val first_of_pair = Mktd1Reader.theorem "thm_dunaev_first_projection"
  val second_of_pair = Mktd1Reader.theorem "thm_dunaev_second_projection"
  val injective = Mktd1Reader.theorem "thm_dunaev_opair_injective"
  val pair_set = lem_dunaev_pair_set
  val set_iff = Mktd1Reader.theorem "lem_dunaev_pair_set_iff"
  val not_empty = lem_dunaev_pair_not_empty
  val no_empty_member = lem_dunaev_pair_no_empty_member
  val in_powers = lem_dunaev_pair_in_powers
end);

structure DunaevPairOfSets = SetPairOfClassPair (DunaevPair);

(* [WHY] The files of the library that use pairs had each written these rules from the laws. *)
signature PAIR_RULES =
sig
  exception NotAPair

  val pairParts    : Class.Expression -> Class.Expression * Class.Expression  (* of the term (a, b); else NotAPair *)
  val firstOf      : Class.Expression * Class.Expression -> Thm               (* |- first((a, b)) = a *)
  val secondOf     : Class.Expression * Class.Expression -> Thm               (* |- second((a, b)) = b *)
  val firstFrom    : Thm -> Thm  (* gl |- p = (a, b)  ==>  gl |- first(p) = a *)
  val secondFrom   : Thm -> Thm  (* gl |- p = (a, b)  ==>  gl |- second(p) = b *)

  (* The two premises may have different contexts, when one contains the other. *)
  val pairIsSet     : Thm -> Thm -> Thm  (* gl |- a set,  gl |- b set  ==>  gl |- (a, b) set *)
  val partsAreSets  : Thm -> Thm         (* gl |- (a, b) set  ==>  gl |- a set /\ b set *)
  val equalParts    : Thm -> Thm         (* gl |- (a, b) = (c, d)  ==>  gl |- a = c /\ b = d *)
  val equalPairs    : Thm -> Thm -> Thm  (* gl |- a = c,  gl |- b = d  ==>  gl |- (a, b) = (c, d) *)
  val emptyIsNoPair : Thm -> Thm         (* gl |- EmptySet = (a, b)  ==>  gl |- Bot *)
end;

functor PairRules (P : CLASS_ORDERED_PAIR) : PAIR_RULES =
struct
  exception NotAPair

  local
    open SeqKit
    val first_l = EqSubst.freshen P.first_of_pair and second_l = EqSubst.freshen P.second_of_pair
    val pair_set_l = EqSubst.freshen P.pair_set and set_iff_l = EqSubst.freshen P.set_iff
    val injective_l = EqSubst.freshen P.injective and not_empty_l = EqSubst.freshen P.not_empty
    fun sameContext (a, b) =
      let val gl = if length (gl_of a) >= length (gl_of b) then gl_of a else gl_of b in (lift gl a, lift gl b) end
    fun setTerm th = case setPart (concl th) of SOME t => t | NONE => raise Fail "PairRules: not a statement 't set'"
  in
    fun pairParts t = case P.parts t of SOME ab => ab | NONE => raise NotAPair
    fun firstOf (a, b) = allE first_l [a, b]
    fun secondOf (a, b) = allE second_l [a, b]
    fun partFrom part law e =
      let val (p, q) = dest_eq (concl e)
          val same = rw e (Eq (part p) (part q)) (eqRefl (gl_of e) (part p))
      in eqTrans same (lift (gl_of e) (law (pairParts q))) end
    val firstFrom = partFrom P.first firstOf
    val secondFrom = partFrom P.second secondOf
    fun pairIsSet sa sb =
      let val (sa, sb) = sameContext (sa, sb)
      in use (allE pair_set_l [setTerm sa, setTerm sb]) (andI sa sb) end
    fun partsAreSets s = let val (a, b) = pairParts (setTerm s) in fwd (lift (gl_of s) (allE set_iff_l [a, b])) s end
    fun equalParts e =
      let val (p, q) = dest_eq (concl e)
          val (a, b) = pairParts p and (c, d) = pairParts q
      in use (allE injective_l [a, b, c, d]) e end
    fun equalPairs e1 e2 =
      let val (e1, e2) = sameContext (e1, e2)
          val (a, c) = dest_eq (concl e1) and (b, d) = dest_eq (concl e2)
          fun step e p q = rw e (Eq p q) (eqRefl (gl_of e) p)
      in eqTrans (step e1 (P.pair (a, b)) (P.pair (c, b))) (step e2 (P.pair (c, b)) (P.pair (c, d))) end
    fun emptyIsNoPair e =
      let val (a, b) = pairParts (#2 (dest_eq (concl e)))
      in negE (lift (gl_of e) (allE not_empty_l [a, b])) (eqSym e) end
  end
end;

structure DunaevPairRules = PairRules (DunaevPair);

(* [WHY] The names of the files that do not cite DunaevPair yet. *)
val thm_dunaev_first_projection = DunaevPair.first_of_pair;
val thm_dunaev_second_projection = DunaevPair.second_of_pair;
val thm_dunaev_opair_injective = DunaevPair.injective;
val thm_dunaev_pair_set = DunaevPair.pair_set;
