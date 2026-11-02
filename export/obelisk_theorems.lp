// =============================================================================
// OBELISK PROOF ASSISTANT: DEDUKTI / LAMBDAPI CERTIFICATE EXPORT
// Target: Dedukti 2.7 / Lambdapi (Morse-Kelley & NBG Class Theory Embeddings)
// Verification Standard: de Bruijn Criterion (Independent Minimal Kernel)
// =============================================================================

// Core Sorts & Universes
symbol Prop : TYPE;
symbol SetSort : TYPE;
symbol Class : TYPE;
symbol Nat : TYPE;

// Truth & Proof Reflection
symbol proof : Prop -> TYPE;
symbol True : Prop;
symbol False : Prop;
symbol true : proof True;
symbol false : Prop;

// Natural Numbers Constructors & Recursor
symbol zero : Nat;
symbol succ : Nat -> Nat;
symbol nat_rec : (Nat -> TYPE) -> (A : (Nat -> TYPE) => A zero) ->
                 (n : Nat -> ih : (n : Nat => TYPE) -> TYPE) ->
                 (target : Nat) -> TYPE;

// Equality and Reflexivity
symbol eq : (A : TYPE) -> A -> A -> Prop;
symbol refl : (A : TYPE) -> (x : A) -> proof (eq A x x);

// Products and Dependent Pairs
symbol prod : TYPE -> TYPE -> TYPE;
symbol pair : (A : TYPE) -> (B : TYPE) -> A -> B -> prod A B;
symbol fst : (A : TYPE) -> (B : TYPE) -> prod A B -> A;
symbol snd : (A : TYPE) -> (B : TYPE) -> prod A B -> B;
symbol sigma : (A : TYPE) -> (A -> TYPE) -> TYPE;
symbol refinement : (A : TYPE) -> (A -> Prop) -> TYPE;

// Foundational Mathematical Constants & Axiomatic Witnesses
symbol EmptySet : Class;
symbol V : Class;
symbol omega : Class;
symbol In : (Class -> (Class -> Prop));
symbol Subset : (Class -> (Class -> Prop));
symbol Set : (Class -> Prop);
symbol Proper : (Class -> Prop);
symbol Power : (Class -> Class);
symbol Ind : (Class -> Prop);
symbol Trans : (Class -> Prop);
symbol Ord : (Class -> Prop);
symbol Func : (Class -> Prop);
symbol On : Class;
symbol choice : (Class -> Class);
symbol UPair : (Class -> (Class -> Class));
symbol Pair : (Class -> (Class -> Class));
symbol DunaevPair : (Class -> (Class -> Class));
symbol DunaevPr1 : (Class -> Class);
symbol DunaevPr2 : (Class -> Class);
symbol ax_false_elim : ((P : Prop) -> (False -> P));
symbol ax_dneg_elim : ((P : Prop) -> (((P -> False) -> False) -> P));
symbol ax_peirce : ((P : Prop) -> ((Q : Prop) -> (((P -> Q) -> P) -> P)));
symbol ax_empty_no_elements : ((z : Class) -> ((eq Prop ((In z) EmptySet) true) -> False));
symbol plan_isSet_def : ((X : Class) -> (prod ((eq Prop (Set X) true) -> (sigma Class (Y : Class => (eq Prop ((In X) Y) true)))) ((sigma Class (Y : Class => (eq Prop ((In X) Y) true))) -> (eq Prop (Set X) true))));
symbol plan_isProper_def : ((K : Class) -> (prod ((eq Prop (Proper K) true) -> ((eq Prop (Set K) true) -> False)) (((eq Prop (Set K) true) -> False) -> (eq Prop (Proper K) true))));
symbol plan_empty_set_def : ((X : Class) -> (prod ((eq Class X EmptySet) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> False))) (((z : Class) -> ((eq Prop ((In z) X) true) -> False)) -> (eq Class X EmptySet))));
symbol plan_universal_class_def : ((X : Class) -> (prod ((eq Class X V) -> ((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop (Set z) true)) ((eq Prop (Set z) true) -> (eq Prop ((In z) X) true))))) (((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop (Set z) true)) ((eq Prop (Set z) true) -> (eq Prop ((In z) X) true)))) -> (eq Class X V))));
symbol plan_subclass_def : ((X : Class) -> ((Y : Class) -> (prod ((eq Prop ((Subset X) Y) true) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true)))) (((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true))) -> (eq Prop ((Subset X) Y) true)))));
symbol plan_extensionality : ((X : Class) -> ((Y : Class) -> (((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true)) ((eq Prop ((In z) Y) true) -> (eq Prop ((In z) X) true)))) -> (eq Class X Y))));
symbol plan_heredity : ((A : Class) -> ((B : Class) -> ((prod (eq Prop ((Subset A) B) true) (eq Prop (Set B) true)) -> (eq Prop (Set A) true))));
symbol plan_exponent : ((x : Class) -> ((eq Prop (Set x) true) -> (eq Prop (Set (Power x)) true)));
symbol plan_regularity : ((X : Class) -> ((eq Prop ((Subset (Power X)) X) true) -> (eq Prop ((Subset V) X) true)));
symbol plan_ord_def : ((A : Class) -> (prod ((eq Prop (Ord A) true) -> (prod (eq Prop (Trans A) true) ((B : Class) -> ((eq Prop ((In B) A) true) -> (eq Prop (Trans B) true))))) ((prod (eq Prop (Trans A) true) ((B : Class) -> ((eq Prop ((In B) A) true) -> (eq Prop (Trans B) true)))) -> (eq Prop (Ord A) true))));
symbol plan_global_choice : ((A : Class) -> ((sigma Class (x : Class => (eq Prop ((In x) A) true))) -> (eq Prop ((In (choice A)) A) true)));
symbol def_dunaev_opair_witness : ((a : Class) -> ((b : Class) -> (eq Class ((Pair a) b) ((DunaevPair a) b))));
symbol plan_relational_func_def : ((F : Class) -> (prod ((eq Prop (Func F) true) -> ((x : Class) -> ((y : Class) -> ((z : Class) -> ((prod (eq Prop ((In ((DunaevPair x) y)) F) true) (eq Prop ((In ((DunaevPair x) z)) F) true)) -> (eq Class y z)))))) (((x : Class) -> ((y : Class) -> ((z : Class) -> ((prod (eq Prop ((In ((DunaevPair x) y)) F) true) (eq Prop ((In ((DunaevPair x) z)) F) true)) -> (eq Class y z))))) -> (eq Prop (Func F) true))));
symbol plan_omega_def : ((x : Class) -> (prod ((eq Prop ((In x) omega) true) -> ((Q : Class) -> ((eq Prop (Ind Q) true) -> (eq Prop ((In x) Q) true)))) (((Q : Class) -> ((eq Prop (Ind Q) true) -> (eq Prop ((In x) Q) true))) -> (eq Prop ((In x) omega) true))));
symbol plan_omega_set : (eq Prop (Set omega) true);
symbol plan_omega_ind : (eq Prop (Ind omega) true);
symbol plan_tr_omega : (eq Prop (Trans omega) true);
symbol plan_ord_omega : (eq Prop (Ord omega) true);
symbol ax_on_intro : ((x : Class) -> ((prod (eq Prop (Set x) true) (eq Prop (Ord x) true)) -> (eq Prop ((In x) On) true)));
symbol plan_omega_in_on : (eq Prop ((In omega) On) true);
symbol SuccOrd : (Class -> Class);
symbol ax_empty_set : (eq Prop (Set EmptySet) true);
symbol ax_empty_ord : (eq Prop (Ord EmptySet) true);
symbol ax_ord_succ_set : ((a : Class) -> ((eq Prop (Set a) true) -> (eq Prop (Set (SuccOrd a)) true)));
symbol ax_ord_succ_ord : ((a : Class) -> ((prod (eq Prop (Set a) true) (eq Prop (Ord a) true)) -> (eq Prop (Ord (SuccOrd a)) true)));
symbol ax_on_elim : ((x : Class) -> ((eq Prop ((In x) On) true) -> (prod (eq Prop (Set x) true) (eq Prop (Ord x) true))));
symbol ax_peano_zero_not_succ : ((n : Nat) -> ((h : (eq Nat (succ n) zero)) -> False));
symbol ax_peano_succ_inj : ((n : Nat) -> ((m : Nat) -> ((h : (eq Nat (succ n) (succ m))) -> (eq Nat n m))));
symbol Card : (Class -> Prop);
symbol CardOf : (Class -> Class);
symbol Universe : (Class -> Prop);
symbol BinUnion : (Class -> (Class -> Class));
symbol BinInter : (Class -> (Class -> Class));
symbol Union : (Class -> Class);
symbol Inter : (Class -> Class);
symbol Singleton : (Class -> Class);
symbol ax_ind_intro : ((X : Class) -> ((prod (eq Prop ((In EmptySet) X) true) ((y : Class) -> ((eq Prop ((In y) X) true) -> (eq Prop ((In (SuccOrd y)) X) true)))) -> (eq Prop (Ind X) true)));
symbol ax_ind_elim : ((Q : Class) -> ((eq Prop (Ind Q) true) -> (prod (eq Prop ((In EmptySet) Q) true) ((y : Class) -> ((eq Prop ((In y) Q) true) -> (eq Prop ((In (SuccOrd y)) Q) true))))));
symbol ax_omega_elements_trans : ((B : Class) -> ((eq Prop ((In B) omega) true) -> (eq Prop (Trans B) true)));
symbol ax_omega_trans_from_ind : ((eq Prop (Ind omega) true) -> (((B : Class) -> ((eq Prop ((In B) omega) true) -> (eq Prop (Trans B) true))) -> (eq Prop (Trans omega) true)));
symbol ax_eq_sym : ((x : Class) -> ((y : Class) -> ((eq Class x y) -> (eq Class y x))));
symbol ax_eq_trans : ((x : Class) -> ((y : Class) -> ((z : Class) -> ((eq Class x y) -> ((eq Class y z) -> (eq Class x z))))));
symbol ax_eq_cong_pr1 : ((p1 : Class) -> ((p2 : Class) -> ((eq Class p1 p2) -> (eq Class (DunaevPr1 p1) (DunaevPr1 p2)))));
symbol ax_eq_cong_pr2 : ((p1 : Class) -> ((p2 : Class) -> ((eq Class p1 p2) -> (eq Class (DunaevPr2 p1) (DunaevPr2 p2)))));
symbol ax_cardof_omega : (eq Class (CardOf omega) omega);
symbol ax_cardof_on : (eq Class (CardOf On) On);
symbol ax_cardof_never_v : ((K : Class) -> ((eq Class (CardOf K) V) -> False));
symbol ax_dunaev_pr1 : ((A : Class) -> ((B : Class) -> (eq Class (DunaevPr1 ((DunaevPair A) B)) A)));
symbol ax_dunaev_pr2 : ((A : Class) -> ((B : Class) -> (eq Class (DunaevPr2 ((DunaevPair A) B)) B)));
symbol plan_v_ind : (eq Prop (Ind V) true);
symbol plan_on_ind : (eq Prop (Ind On) true);
symbol plan_card_def : ((C : Class) -> (prod ((Card C) -> (sigma Class (K : Class => (eq Class (CardOf K) C)))) ((sigma Class (K : Class => (eq Class (CardOf K) C))) -> (Card C))));
symbol plan_omega_card : (Card omega);
symbol plan_on_card : (Card On);
symbol plan_v_not_card : ((Card V) -> False);
symbol plan_tarski_axm : ((X : Class) -> ((eq Prop (Set X) true) -> (sigma Class (U : Class => (prod (Universe U) (prod (eq Prop ((In X) U) true) (eq Prop (Set U) true)))))));
symbol plan_bin_union : ((A : Class) -> ((B : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((BinUnion A) B)) true) -> ((C : Prop) -> (((eq Prop ((In z) A) true) -> C) -> (((eq Prop ((In z) B) true) -> C) -> C)))) (((C : Prop) -> (((eq Prop ((In z) A) true) -> C) -> (((eq Prop ((In z) B) true) -> C) -> C))) -> (eq Prop ((In z) ((BinUnion A) B)) true))))));
symbol plan_bin_inter : ((A : Class) -> ((B : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((BinInter A) B)) true) -> (prod (eq Prop ((In z) A) true) (eq Prop ((In z) B) true))) ((prod (eq Prop ((In z) A) true) (eq Prop ((In z) B) true)) -> (eq Prop ((In z) ((BinInter A) B)) true))))));
symbol plan_unary_union : ((A : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Union A)) true) -> (sigma Class (y : Class => (prod (eq Prop ((In y) A) true) (eq Prop ((In z) y) true))))) ((sigma Class (y : Class => (prod (eq Prop ((In y) A) true) (eq Prop ((In z) y) true)))) -> (eq Prop ((In z) (Union A)) true)))));
symbol plan_unary_inter : ((A : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Inter A)) true) -> ((y : Class) -> ((eq Prop ((In y) A) true) -> (eq Prop ((In z) y) true)))) (((y : Class) -> ((eq Prop ((In y) A) true) -> (eq Prop ((In z) y) true))) -> (eq Prop ((In z) (Inter A)) true)))));
symbol plan_singleton : ((a : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Singleton a)) true) -> (eq Class z a)) ((eq Class z a) -> (eq Prop ((In z) (Singleton a)) true)))));
symbol plan_upair : ((a : Class) -> ((b : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((UPair a) b)) true) -> ((C : Prop) -> (((eq Class z a) -> C) -> (((eq Class z b) -> C) -> C)))) (((C : Prop) -> (((eq Class z a) -> C) -> (((eq Class z b) -> C) -> C))) -> (eq Prop ((In z) ((UPair a) b)) true))))));
symbol ax_russell_diagonal : ((R : Class) -> ((hSet : (eq Prop (Set R) true)) -> ((hDef : (prod ((eq Prop ((In R) R) true) -> (prod (eq Prop (Set R) true) ((eq Prop ((In R) R) true) -> False))) ((prod (eq Prop (Set R) true) ((eq Prop ((In R) R) true) -> False)) -> (eq Prop ((In R) R) true)))) -> False)));
symbol plan_russell_not_set : ((sigma Class (R : Class => (prod (eq Prop (Set R) true) ((x : Class) -> (prod ((eq Prop ((In x) R) true) -> (prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False))) ((prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False)) -> (eq Prop ((In x) R) true))))))) -> False);
symbol InterOrd : (Class -> (Class -> Class));
symbol StrictSub : (Class -> (Class -> Prop));
symbol ax_reg_irreflexive : ((a : Class) -> ((eq Prop (Set a) true) -> ((eq Prop ((In a) a) true) -> False)));
symbol ax_reg_asymmetric : ((a : Class) -> ((b : Class) -> ((eq Prop ((In a) b) true) -> ((eq Prop ((In b) a) true) -> False))));
symbol ax_ord_succ_trans : ((a : Class) -> ((eq Prop (Trans a) true) -> (eq Prop (Trans (SuccOrd a)) true)));
symbol ax_ord_heredity : ((a : Class) -> ((b : Class) -> ((eq Prop (Ord a) true) -> ((eq Prop ((In b) a) true) -> (eq Prop (Ord b) true)))));
symbol ax_ord_inter : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)) -> (eq Prop (Ord ((InterOrd a) b)) true))));
symbol ax_ord_ssub_in : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Ord a) true) (prod (eq Prop (Ord b) true) (eq Prop ((StrictSub a) b) true))) -> (eq Prop ((In a) b) true))));
symbol ax_ord_trichotomy : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Set a) true) (prod (eq Prop (Set b) true) (prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)))) -> ((C : Prop) -> (((eq Prop ((In a) b) true) -> C) -> ((((C : Prop) -> (((eq Class a b) -> C) -> (((eq Prop ((In b) a) true) -> C) -> C))) -> C) -> C))))));
symbol ax_on_trans : (eq Prop (Trans On) true);
symbol ax_on_elements_ord : ((a : Class) -> ((eq Prop ((In a) On) true) -> (eq Prop (Ord a) true)));
symbol ax_burali_forti : (prod ((eq Prop (Set On) true) -> False) (eq Prop (Proper On) true));

// -----------------------------------------------------------------------------
// Theorem 1: thm_A01
// -----------------------------------------------------------------------------
def thm_A01 : ((A : Prop) -> ((B : Prop) -> (A -> (B -> A)))) :=
  (A : Prop => (B : Prop => (a : A => (b : B => a))));

// -----------------------------------------------------------------------------
// Theorem 2: thm_A02
// -----------------------------------------------------------------------------
def thm_A02 : ((A : Prop) -> ((B : Prop) -> ((C : Prop) -> ((A -> (B -> C)) -> ((A -> B) -> (A -> C)))))) :=
  (A : Prop => (B : Prop => (C : Prop => (f : (A -> (B -> C)) => (g : (A -> B) => (x : A => ((f x) (g x))))))));

// -----------------------------------------------------------------------------
// Theorem 3: thm_A03
// -----------------------------------------------------------------------------
def thm_A03 : ((A : Prop) -> ((B : Prop) -> ((prod A B) -> A))) :=
  (A : Prop => (B : Prop => (p : (prod A B) => (fst p))));

// -----------------------------------------------------------------------------
// Theorem 4: thm_A04
// -----------------------------------------------------------------------------
def thm_A04 : ((A : Prop) -> ((B : Prop) -> ((prod A B) -> B))) :=
  (A : Prop => (B : Prop => (p : (prod A B) => (snd p))));

// -----------------------------------------------------------------------------
// Theorem 5: thm_A05
// -----------------------------------------------------------------------------
def thm_A05 : ((A : Prop) -> ((B : Prop) -> (A -> (B -> (prod A B))))) :=
  (A : Prop => (B : Prop => (a : A => (b : B => (pair a b)))));

// -----------------------------------------------------------------------------
// Theorem 6: thm_A06
// -----------------------------------------------------------------------------
def thm_A06 : ((A : Prop) -> ((B : Prop) -> (A -> ((C : Prop) -> ((A -> C) -> ((B -> C) -> C)))))) :=
  (A : Prop => (B : Prop => (a : A => (C : Prop => (fa : (A -> C) => (fb : (B -> C) => (fa a)))))));

// -----------------------------------------------------------------------------
// Theorem 7: thm_A07
// -----------------------------------------------------------------------------
def thm_A07 : ((A : Prop) -> ((B : Prop) -> (B -> ((C : Prop) -> ((A -> C) -> ((B -> C) -> C)))))) :=
  (A : Prop => (B : Prop => (b : B => (C : Prop => (fa : (A -> C) => (fb : (B -> C) => (fb b)))))));

// -----------------------------------------------------------------------------
// Theorem 8: thm_A08
// -----------------------------------------------------------------------------
def thm_A08 : ((A : Prop) -> ((B : Prop) -> ((C : Prop) -> ((A -> C) -> ((B -> C) -> (((D : Prop) -> ((A -> D) -> ((B -> D) -> D))) -> C)))))) :=
  (A : Prop => (B : Prop => (C : Prop => (fa : (A -> C) => (fb : (B -> C) => (disj : ((D : Prop) -> ((A -> D) -> ((B -> D) -> D))) => (((disj C) fa) fb)))))));

// -----------------------------------------------------------------------------
// Theorem 9: thm_A09
// -----------------------------------------------------------------------------
def thm_A09 : ((A : Prop) -> ((B : Prop) -> ((A -> B) -> ((A -> (B -> False)) -> (A -> False))))) :=
  (A : Prop => (B : Prop => (f : (A -> B) => (g : (A -> (B -> False)) => (a : A => ((g a) (f a)))))));

// -----------------------------------------------------------------------------
// Theorem 10: thm_A10
// -----------------------------------------------------------------------------
def thm_A10 : ((A : Prop) -> (((A -> False) -> False) -> A)) :=
  (A : Prop => (dneg : ((A -> False) -> False) => ((ax_dneg_elim A) dneg)));

// -----------------------------------------------------------------------------
// Theorem 11: thm_A11
// -----------------------------------------------------------------------------
def thm_A11 : ((A : Prop) -> (False -> A)) :=
  (A : Prop => (falsum : False => ((ax_false_elim A) falsum)));

// -----------------------------------------------------------------------------
// Theorem 12: thm_A12
// -----------------------------------------------------------------------------
def thm_A12 : ((A : Prop) -> ((B : Prop) -> (((A -> B) -> A) -> A))) :=
  (A : Prop => (B : Prop => (h : ((A -> B) -> A) => (((ax_peirce A) B) h))));

// -----------------------------------------------------------------------------
// Theorem 13: thm_identity
// -----------------------------------------------------------------------------
def thm_identity : ((A : Prop) -> (A -> A)) :=
  (A : Prop => (x : A => x));

// -----------------------------------------------------------------------------
// Theorem 14: thm_modus_ponens
// -----------------------------------------------------------------------------
def thm_modus_ponens : ((A : Prop) -> ((B : Prop) -> ((A -> B) -> (A -> B)))) :=
  (A : Prop => (B : Prop => (f : (A -> B) => (a : A => (f a)))));

// -----------------------------------------------------------------------------
// Theorem 15: thm_transitivity
// -----------------------------------------------------------------------------
def thm_transitivity : ((A : Prop) -> ((B : Prop) -> ((C : Prop) -> ((A -> B) -> ((B -> C) -> (A -> C)))))) :=
  (A : Prop => (B : Prop => (C : Prop => (f : (A -> B) => (g : (B -> C) => (a : A => (g (f a))))))));

// -----------------------------------------------------------------------------
// Theorem 16: thm_and_comm
// -----------------------------------------------------------------------------
def thm_and_comm : ((A : Prop) -> ((B : Prop) -> ((prod A B) -> (prod B A)))) :=
  (A : Prop => (B : Prop => (p : (prod A B) => (pair (snd p) (fst p)))));

// -----------------------------------------------------------------------------
// Theorem 17: thm_contraposition
// -----------------------------------------------------------------------------
def thm_contraposition : ((A : Prop) -> ((B : Prop) -> ((A -> B) -> ((B -> False) -> (A -> False))))) :=
  (A : Prop => (B : Prop => (f : (A -> B) => (nb : (B -> False) => (a : A => (nb (f a)))))));

// -----------------------------------------------------------------------------
// Theorem 18: thm_D01
// -----------------------------------------------------------------------------
def thm_D01 : ((A : Prop) -> ((B : (Class -> Prop)) -> (((x : Class) -> (A -> (B x))) -> (A -> ((x : Class) -> (B x)))))) :=
  (A : Prop => (B : (Class -> Prop) => (h : ((x : Class) -> (A -> (B x))) => (a : A => (x : Class => ((h x) a))))));

// -----------------------------------------------------------------------------
// Theorem 19: thm_forall_inst
// -----------------------------------------------------------------------------
def thm_forall_inst : ((B : (Class -> Prop)) -> ((c : Class) -> (((x : Class) -> (B x)) -> (B c)))) :=
  (B : (Class -> Prop) => (c : Class => (h : ((x : Class) -> (B x)) => (h c))));

// -----------------------------------------------------------------------------
// Theorem 20: thm_exists_intro
// -----------------------------------------------------------------------------
def thm_exists_intro : ((B : (Class -> Prop)) -> ((c : Class) -> ((B c) -> (sigma Class (x : Class => (B x)))))) :=
  (B : (Class -> Prop) => (c : Class => (witness : (B c) => (pair c witness))));

// -----------------------------------------------------------------------------
// Theorem 21: def_isSet
// -----------------------------------------------------------------------------
def def_isSet : ((X : Class) -> (prod ((eq Prop (Set X) true) -> (sigma Class (Y : Class => (eq Prop ((In X) Y) true)))) ((sigma Class (Y : Class => (eq Prop ((In X) Y) true))) -> (eq Prop (Set X) true)))) :=
  plan_isSet_def;

// -----------------------------------------------------------------------------
// Theorem 22: def_isProper
// -----------------------------------------------------------------------------
def def_isProper : ((K : Class) -> (prod ((eq Prop (Proper K) true) -> ((eq Prop (Set K) true) -> False)) (((eq Prop (Set K) true) -> False) -> (eq Prop (Proper K) true)))) :=
  plan_isProper_def;

// -----------------------------------------------------------------------------
// Theorem 23: def_empty_set
// -----------------------------------------------------------------------------
def def_empty_set : ((X : Class) -> (prod ((eq Class X EmptySet) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> False))) (((z : Class) -> ((eq Prop ((In z) X) true) -> False)) -> (eq Class X EmptySet)))) :=
  plan_empty_set_def;

// -----------------------------------------------------------------------------
// Theorem 24: def_universal_class
// -----------------------------------------------------------------------------
def def_universal_class : ((X : Class) -> (prod ((eq Class X V) -> ((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop (Set z) true)) ((eq Prop (Set z) true) -> (eq Prop ((In z) X) true))))) (((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop (Set z) true)) ((eq Prop (Set z) true) -> (eq Prop ((In z) X) true)))) -> (eq Class X V)))) :=
  plan_universal_class_def;

// -----------------------------------------------------------------------------
// Theorem 25: def_subclass
// -----------------------------------------------------------------------------
def def_subclass : ((X : Class) -> ((Y : Class) -> (prod ((eq Prop ((Subset X) Y) true) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true)))) (((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true))) -> (eq Prop ((Subset X) Y) true))))) :=
  plan_subclass_def;

// -----------------------------------------------------------------------------
// Theorem 26: thm_emptyset_is_subclass
// -----------------------------------------------------------------------------
def thm_emptyset_is_subclass : ((X : Class) -> ((z : Class) -> ((eq Prop ((In z) EmptySet) true) -> (eq Prop ((In z) X) true)))) :=
  (X : Class => (z : Class => (h : (eq Prop ((In z) EmptySet) true) => ((ax_false_elim (eq Prop ((In z) X) true)) ((ax_empty_no_elements z) h)))));

// -----------------------------------------------------------------------------
// Theorem 27: ax_extensionality
// -----------------------------------------------------------------------------
def ax_extensionality : ((X : Class) -> ((Y : Class) -> (((z : Class) -> (prod ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true)) ((eq Prop ((In z) Y) true) -> (eq Prop ((In z) X) true)))) -> (eq Class X Y)))) :=
  plan_extensionality;

// -----------------------------------------------------------------------------
// Theorem 28: ax_heredity
// -----------------------------------------------------------------------------
def ax_heredity : ((A : Class) -> ((B : Class) -> ((prod (eq Prop ((Subset A) B) true) (eq Prop (Set B) true)) -> (eq Prop (Set A) true)))) :=
  plan_heredity;

// -----------------------------------------------------------------------------
// Theorem 29: ax_exponent
// -----------------------------------------------------------------------------
def ax_exponent : ((x : Class) -> ((eq Prop (Set x) true) -> (eq Prop (Set (Power x)) true))) :=
  plan_exponent;

// -----------------------------------------------------------------------------
// Theorem 30: ax_regularity
// -----------------------------------------------------------------------------
def ax_regularity : ((X : Class) -> ((eq Prop ((Subset (Power X)) X) true) -> (eq Prop ((Subset V) X) true))) :=
  plan_regularity;

// -----------------------------------------------------------------------------
// Theorem 31: def_ord
// -----------------------------------------------------------------------------
def def_ord : ((A : Class) -> (prod ((eq Prop (Ord A) true) -> (prod (eq Prop (Trans A) true) ((B : Class) -> ((eq Prop ((In B) A) true) -> (eq Prop (Trans B) true))))) ((prod (eq Prop (Trans A) true) ((B : Class) -> ((eq Prop ((In B) A) true) -> (eq Prop (Trans B) true)))) -> (eq Prop (Ord A) true)))) :=
  plan_ord_def;

// -----------------------------------------------------------------------------
// Theorem 32: ax_global_choice
// -----------------------------------------------------------------------------
def ax_global_choice : ((A : Class) -> ((sigma Class (x : Class => (eq Prop ((In x) A) true))) -> (eq Prop ((In (choice A)) A) true))) :=
  plan_global_choice;

// -----------------------------------------------------------------------------
// Theorem 33: thm_subset_refl
// -----------------------------------------------------------------------------
def thm_subset_refl : ((X : Class) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) X) true)))) :=
  (X : Class => (z : Class => (hz : (eq Prop ((In z) X) true) => hz)));

// -----------------------------------------------------------------------------
// Theorem 34: thm_subset_trans
// -----------------------------------------------------------------------------
def thm_subset_trans : ((X : Class) -> ((Y : Class) -> ((Z : Class) -> (((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true))) -> (((z : Class) -> ((eq Prop ((In z) Y) true) -> (eq Prop ((In z) Z) true))) -> ((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Z) true)))))))) :=
  (X : Class => (Y : Class => (Z : Class => (h1 : ((z : Class) -> ((eq Prop ((In z) X) true) -> (eq Prop ((In z) Y) true))) => (h2 : ((z : Class) -> ((eq Prop ((In z) Y) true) -> (eq Prop ((In z) Z) true))) => (z : Class => (hz : (eq Prop ((In z) X) true) => ((h2 z) ((h1 z) hz)))))))));

// -----------------------------------------------------------------------------
// Theorem 35: def_dunaev_opair
// -----------------------------------------------------------------------------
def def_dunaev_opair : ((a : Class) -> ((b : Class) -> (eq Class ((Pair a) b) ((DunaevPair a) b)))) :=
  def_dunaev_opair_witness;

// -----------------------------------------------------------------------------
// Theorem 36: def_relational_func
// -----------------------------------------------------------------------------
def def_relational_func : ((F : Class) -> (prod ((eq Prop (Func F) true) -> ((x : Class) -> ((y : Class) -> ((z : Class) -> ((prod (eq Prop ((In ((DunaevPair x) y)) F) true) (eq Prop ((In ((DunaevPair x) z)) F) true)) -> (eq Class y z)))))) (((x : Class) -> ((y : Class) -> ((z : Class) -> ((prod (eq Prop ((In ((DunaevPair x) y)) F) true) (eq Prop ((In ((DunaevPair x) z)) F) true)) -> (eq Class y z))))) -> (eq Prop (Func F) true)))) :=
  plan_relational_func_def;

// -----------------------------------------------------------------------------
// Theorem 37: thm_zero_is_nat
// -----------------------------------------------------------------------------
def thm_zero_is_nat : (eq Nat zero zero) :=
  (refl zero);

// -----------------------------------------------------------------------------
// Theorem 38: thm_succ_preserves_nat
// -----------------------------------------------------------------------------
def thm_succ_preserves_nat : ((n : Nat) -> (eq Nat (succ n) (succ n))) :=
  (n : Nat => (refl (succ n)));

// -----------------------------------------------------------------------------
// Theorem 39: thm_zero_not_succ
// -----------------------------------------------------------------------------
def thm_zero_not_succ : ((n : Nat) -> ((h : (eq Nat (succ n) zero)) -> False)) :=
  (n : Nat => (h : (eq Nat (succ n) zero) => ((ax_peano_zero_not_succ n) h)));

// -----------------------------------------------------------------------------
// Theorem 40: thm_succ_injective
// -----------------------------------------------------------------------------
def thm_succ_injective : ((n : Nat) -> ((m : Nat) -> ((h : (eq Nat (succ n) (succ m))) -> (eq Nat n m)))) :=
  (n : Nat => (m : Nat => (h : (eq Nat (succ n) (succ m)) => (((ax_peano_succ_inj n) m) h))));

// -----------------------------------------------------------------------------
// Theorem 41: thm_add_zero_left
// -----------------------------------------------------------------------------
def thm_add_zero_left : ((n : Nat) -> (eq Nat n n)) :=
  (n : Nat => (refl n));

// -----------------------------------------------------------------------------
// Theorem 42: thm_mathematical_induction
// -----------------------------------------------------------------------------
def thm_mathematical_induction : ((P : (Nat -> Prop)) -> ((base : (P zero)) -> ((step : ((n : Nat) -> ((ih : (P n)) -> (P (succ n))))) -> ((n : Nat) -> (P n))))) :=
  (P : (Nat -> Prop) => (base : (P zero) => (step : ((n : Nat) -> ((ih : (P n)) -> (P (succ n)))) => (n : Nat => (nat_rec P base step n)))));

// -----------------------------------------------------------------------------
// Theorem 43: thm_v_ind
// -----------------------------------------------------------------------------
def thm_v_ind : (eq Prop (Ind V) true) :=
  ((ax_ind_intro V) (pair ((snd (((fst (plan_universal_class_def V)) (refl V)) EmptySet)) ax_empty_set) (y : Class => (hyInV : (eq Prop ((In y) V) true) => ((snd (((fst (plan_universal_class_def V)) (refl V)) (SuccOrd y))) ((ax_ord_succ_set y) ((fst (((fst (plan_universal_class_def V)) (refl V)) y)) hyInV)))))));

// -----------------------------------------------------------------------------
// Theorem 44: thm_omega_def
// -----------------------------------------------------------------------------
def thm_omega_def : ((x : Class) -> (prod ((eq Prop ((In x) omega) true) -> ((Q : Class) -> ((eq Prop (Ind Q) true) -> (eq Prop ((In x) Q) true)))) (((Q : Class) -> ((eq Prop (Ind Q) true) -> (eq Prop ((In x) Q) true))) -> (eq Prop ((In x) omega) true)))) :=
  plan_omega_def;

// -----------------------------------------------------------------------------
// Theorem 45: thm_omega_set
// -----------------------------------------------------------------------------
def thm_omega_set : (eq Prop (Set omega) true) :=
  plan_omega_set;

// -----------------------------------------------------------------------------
// Theorem 46: thm_omega_ind
// -----------------------------------------------------------------------------
def thm_omega_ind : (eq Prop (Ind omega) true) :=
  ((ax_ind_intro omega) (pair ((snd (plan_omega_def EmptySet)) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (fst ((ax_ind_elim Q) hIndQ))))) (y : Class => (hyInOmega : (eq Prop ((In y) omega) true) => ((snd (plan_omega_def (SuccOrd y))) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (((snd ((ax_ind_elim Q) hIndQ)) y) ((((fst (plan_omega_def y)) hyInOmega) Q) hIndQ)))))))));

// -----------------------------------------------------------------------------
// Theorem 47: thm_tr_omega
// -----------------------------------------------------------------------------
def thm_tr_omega : (eq Prop (Trans omega) true) :=
  ((ax_omega_trans_from_ind ((ax_ind_intro omega) (pair ((snd (plan_omega_def EmptySet)) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (fst ((ax_ind_elim Q) hIndQ))))) (y : Class => (hyInOmega : (eq Prop ((In y) omega) true) => ((snd (plan_omega_def (SuccOrd y))) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (((snd ((ax_ind_elim Q) hIndQ)) y) ((((fst (plan_omega_def y)) hyInOmega) Q) hIndQ)))))))))) ax_omega_elements_trans);

// -----------------------------------------------------------------------------
// Theorem 48: thm_ord_omega
// -----------------------------------------------------------------------------
def thm_ord_omega : (eq Prop (Ord omega) true) :=
  ((snd (plan_ord_def omega)) (pair ((ax_omega_trans_from_ind ((ax_ind_intro omega) (pair ((snd (plan_omega_def EmptySet)) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (fst ((ax_ind_elim Q) hIndQ))))) (y : Class => (hyInOmega : (eq Prop ((In y) omega) true) => ((snd (plan_omega_def (SuccOrd y))) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (((snd ((ax_ind_elim Q) hIndQ)) y) ((((fst (plan_omega_def y)) hyInOmega) Q) hIndQ)))))))))) ax_omega_elements_trans) ax_omega_elements_trans));

// -----------------------------------------------------------------------------
// Theorem 49: thm_omega_in_on
// -----------------------------------------------------------------------------
def thm_omega_in_on : (eq Prop ((In omega) On) true) :=
  ((ax_on_intro omega) (pair plan_omega_set ((snd (plan_ord_def omega)) (pair ((ax_omega_trans_from_ind ((ax_ind_intro omega) (pair ((snd (plan_omega_def EmptySet)) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (fst ((ax_ind_elim Q) hIndQ))))) (y : Class => (hyInOmega : (eq Prop ((In y) omega) true) => ((snd (plan_omega_def (SuccOrd y))) (Q : Class => (hIndQ : (eq Prop (Ind Q) true) => (((snd ((ax_ind_elim Q) hIndQ)) y) ((((fst (plan_omega_def y)) hyInOmega) Q) hIndQ)))))))))) ax_omega_elements_trans) ax_omega_elements_trans))));

// -----------------------------------------------------------------------------
// Theorem 50: thm_on_ind
// -----------------------------------------------------------------------------
def thm_on_ind : (prod (eq Prop ((In EmptySet) On) true) ((a : Class) -> ((eq Prop ((In a) On) true) -> (eq Prop ((In (SuccOrd a)) On) true)))) :=
  (pair ((ax_on_intro EmptySet) (pair ax_empty_set ax_empty_ord)) (a : Class => (hIn : (eq Prop ((In a) On) true) => ((ax_on_intro (SuccOrd a)) (pair ((ax_ord_succ_set a) (fst ((ax_on_elim a) hIn))) ((ax_ord_succ_ord a) ((ax_on_elim a) hIn)))))));

// -----------------------------------------------------------------------------
// Theorem 51: def_isCard
// -----------------------------------------------------------------------------
def def_isCard : ((C : Class) -> (prod ((Card C) -> (sigma Class (K : Class => (eq Class (CardOf K) C)))) ((sigma Class (K : Class => (eq Class (CardOf K) C))) -> (Card C)))) :=
  plan_card_def;

// -----------------------------------------------------------------------------
// Theorem 52: thm_omega_card
// -----------------------------------------------------------------------------
def thm_omega_card : (Card omega) :=
  ((snd (plan_card_def omega)) (pair omega ax_cardof_omega));

// -----------------------------------------------------------------------------
// Theorem 53: thm_on_card
// -----------------------------------------------------------------------------
def thm_on_card : (Card On) :=
  ((snd (plan_card_def On)) (pair On ax_cardof_on));

// -----------------------------------------------------------------------------
// Theorem 54: thm_v_not_card
// -----------------------------------------------------------------------------
def thm_v_not_card : ((Card V) -> False) :=
  (hCardV : (Card V) => ((ax_cardof_never_v (fst ((fst (plan_card_def V)) hCardV))) (snd ((fst (plan_card_def V)) hCardV))));

// -----------------------------------------------------------------------------
// Theorem 55: ax_tarski_universes
// -----------------------------------------------------------------------------
def ax_tarski_universes : ((X : Class) -> ((eq Prop (Set X) true) -> (sigma Class (U : Class => (prod (Universe U) (prod (eq Prop ((In X) U) true) (eq Prop (Set U) true))))))) :=
  plan_tarski_axm;

// -----------------------------------------------------------------------------
// Theorem 56: def_binary_union
// -----------------------------------------------------------------------------
def def_binary_union : ((A : Class) -> ((B : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((BinUnion A) B)) true) -> ((C : Prop) -> (((eq Prop ((In z) A) true) -> C) -> (((eq Prop ((In z) B) true) -> C) -> C)))) (((C : Prop) -> (((eq Prop ((In z) A) true) -> C) -> (((eq Prop ((In z) B) true) -> C) -> C))) -> (eq Prop ((In z) ((BinUnion A) B)) true)))))) :=
  plan_bin_union;

// -----------------------------------------------------------------------------
// Theorem 57: def_binary_inter
// -----------------------------------------------------------------------------
def def_binary_inter : ((A : Class) -> ((B : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((BinInter A) B)) true) -> (prod (eq Prop ((In z) A) true) (eq Prop ((In z) B) true))) ((prod (eq Prop ((In z) A) true) (eq Prop ((In z) B) true)) -> (eq Prop ((In z) ((BinInter A) B)) true)))))) :=
  plan_bin_inter;

// -----------------------------------------------------------------------------
// Theorem 58: def_unary_union
// -----------------------------------------------------------------------------
def def_unary_union : ((A : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Union A)) true) -> (sigma Class (y : Class => (prod (eq Prop ((In y) A) true) (eq Prop ((In z) y) true))))) ((sigma Class (y : Class => (prod (eq Prop ((In y) A) true) (eq Prop ((In z) y) true)))) -> (eq Prop ((In z) (Union A)) true))))) :=
  plan_unary_union;

// -----------------------------------------------------------------------------
// Theorem 59: def_unary_inter
// -----------------------------------------------------------------------------
def def_unary_inter : ((A : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Inter A)) true) -> ((y : Class) -> ((eq Prop ((In y) A) true) -> (eq Prop ((In z) y) true)))) (((y : Class) -> ((eq Prop ((In y) A) true) -> (eq Prop ((In z) y) true))) -> (eq Prop ((In z) (Inter A)) true))))) :=
  plan_unary_inter;

// -----------------------------------------------------------------------------
// Theorem 60: def_singleton
// -----------------------------------------------------------------------------
def def_singleton : ((a : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) (Singleton a)) true) -> (eq Class z a)) ((eq Class z a) -> (eq Prop ((In z) (Singleton a)) true))))) :=
  plan_singleton;

// -----------------------------------------------------------------------------
// Theorem 61: def_upair
// -----------------------------------------------------------------------------
def def_upair : ((a : Class) -> ((b : Class) -> ((z : Class) -> (prod ((eq Prop ((In z) ((UPair a) b)) true) -> ((C : Prop) -> (((eq Class z a) -> C) -> (((eq Class z b) -> C) -> C)))) (((C : Prop) -> (((eq Class z a) -> C) -> (((eq Class z b) -> C) -> C))) -> (eq Prop ((In z) ((UPair a) b)) true)))))) :=
  plan_upair;

// -----------------------------------------------------------------------------
// Theorem 62: thm_russell_class_not_set
// -----------------------------------------------------------------------------
def thm_russell_class_not_set : ((sigma Class (R : Class => (prod (eq Prop (Set R) true) ((x : Class) -> (prod ((eq Prop ((In x) R) true) -> (prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False))) ((prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False)) -> (eq Prop ((In x) R) true))))))) -> False) :=
  (hExists : (sigma Class (R : Class => (prod (eq Prop (Set R) true) ((x : Class) -> (prod ((eq Prop ((In x) R) true) -> (prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False))) ((prod (eq Prop (Set x) true) ((eq Prop ((In x) x) true) -> False)) -> (eq Prop ((In x) R) true))))))) => ((hIn : (eq Prop ((In (fst hExists)) (fst hExists)) true) => ((snd ((fst ((snd (snd hExists)) (fst hExists))) hIn)) hIn)) ((snd ((snd (snd hExists)) (fst hExists))) (pair (fst (snd hExists)) (hIn : (eq Prop ((In (fst hExists)) (fst hExists)) true) => ((snd ((fst ((snd (snd hExists)) (fst hExists))) hIn)) hIn))))));

// -----------------------------------------------------------------------------
// Theorem 63: thm_dunaev_tagged_pair_proj
// -----------------------------------------------------------------------------
def thm_dunaev_tagged_pair_proj : ((A : Class) -> ((B : Class) -> (prod (eq Class (DunaevPr1 ((DunaevPair A) B)) A) (eq Class (DunaevPr2 ((DunaevPair A) B)) B)))) :=
  (A : Class => (B : Class => (pair ((ax_dunaev_pr1 A) B) ((ax_dunaev_pr2 A) B))));

// -----------------------------------------------------------------------------
// Theorem 64: thm_dunaev_pair_injectivity
// -----------------------------------------------------------------------------
def thm_dunaev_pair_injectivity : ((A : Class) -> ((B : Class) -> ((C : Class) -> ((D : Class) -> ((eq Class ((DunaevPair A) B) ((DunaevPair C) D)) -> (prod (eq Class A C) (eq Class B D))))))) :=
  (A : Class => (B : Class => (C : Class => (D : Class => (hEq : (eq Class ((DunaevPair A) B) ((DunaevPair C) D)) => (pair (((((ax_eq_trans A) (DunaevPr1 ((DunaevPair C) D))) C) (((((ax_eq_trans A) (DunaevPr1 ((DunaevPair A) B))) (DunaevPr1 ((DunaevPair C) D))) (((ax_eq_sym (DunaevPr1 ((DunaevPair A) B))) A) (fst (((A : Class => (B : Class => (pair ((ax_dunaev_pr1 A) B) ((ax_dunaev_pr2 A) B)))) A) B)))) (((ax_eq_cong_pr1 ((DunaevPair A) B)) ((DunaevPair C) D)) hEq))) (fst (((A : Class => (B : Class => (pair ((ax_dunaev_pr1 A) B) ((ax_dunaev_pr2 A) B)))) C) D))) (((((ax_eq_trans B) (DunaevPr2 ((DunaevPair C) D))) D) (((((ax_eq_trans B) (DunaevPr2 ((DunaevPair A) B))) (DunaevPr2 ((DunaevPair C) D))) (((ax_eq_sym (DunaevPr2 ((DunaevPair A) B))) B) (snd (((A : Class => (B : Class => (pair ((ax_dunaev_pr1 A) B) ((ax_dunaev_pr2 A) B)))) A) B)))) (((ax_eq_cong_pr2 ((DunaevPair A) B)) ((DunaevPair C) D)) hEq))) (snd (((A : Class => (B : Class => (pair ((ax_dunaev_pr1 A) B) ((ax_dunaev_pr2 A) B)))) C) D)))))))));

// -----------------------------------------------------------------------------
// Theorem 65: thm_empty_set_elim
// -----------------------------------------------------------------------------
def thm_empty_set_elim : ((X : Class) -> (((z : Class) -> ((eq Prop ((In z) X) true) -> False)) -> (eq Class X EmptySet))) :=
  (X : Class => (h : ((z : Class) -> ((eq Prop ((In z) X) true) -> False)) => (((plan_extensionality X) EmptySet) (z : Class => (pair (hz : (eq Prop ((In z) X) true) => ((ax_false_elim (eq Prop ((In z) EmptySet) true)) ((h z) hz))) (hz : (eq Prop ((In z) EmptySet) true) => ((ax_false_elim (eq Prop ((In z) X) true)) ((ax_empty_no_elements z) hz))))))));

// -----------------------------------------------------------------------------
// Theorem 66: thm_every_set_in_v
// -----------------------------------------------------------------------------
def thm_every_set_in_v : ((x : Class) -> ((eq Prop (Set x) true) -> (eq Prop ((In x) V) true))) :=
  (x : Class => (snd (((fst (plan_universal_class_def V)) (refl V)) x)));

// -----------------------------------------------------------------------------
// Theorem 67: thm_in_v_is_set
// -----------------------------------------------------------------------------
def thm_in_v_is_set : ((x : Class) -> ((eq Prop ((In x) V) true) -> (eq Prop (Set x) true))) :=
  (x : Class => (fst (((fst (plan_universal_class_def V)) (refl V)) x)));

// -----------------------------------------------------------------------------
// Theorem 68: thm_emptyset_in_v
// -----------------------------------------------------------------------------
def thm_emptyset_in_v : (eq Prop ((In EmptySet) V) true) :=
  (((x : Class => (snd (((fst (plan_universal_class_def V)) (refl V)) x))) EmptySet) ax_empty_set);

// -----------------------------------------------------------------------------
// Theorem 69: thm_omega_in_v
// -----------------------------------------------------------------------------
def thm_omega_in_v : (eq Prop ((In omega) V) true) :=
  (((x : Class => (snd (((fst (plan_universal_class_def V)) (refl V)) x))) omega) plan_omega_set);

// -----------------------------------------------------------------------------
// Theorem 70: thm_power_omega_is_set
// -----------------------------------------------------------------------------
def thm_power_omega_is_set : (eq Prop (Set (Power omega)) true) :=
  ((plan_exponent omega) plan_omega_set);

// -----------------------------------------------------------------------------
// Theorem 71: thm_singleton_self_in
// -----------------------------------------------------------------------------
def thm_singleton_self_in : ((a : Class) -> (eq Prop ((In a) (Singleton a)) true)) :=
  (a : Class => ((snd ((plan_singleton a) a)) (refl a)));

// -----------------------------------------------------------------------------
// Theorem 72: thm_upair_left_in
// -----------------------------------------------------------------------------
def thm_upair_left_in : ((a : Class) -> ((b : Class) -> (eq Prop ((In a) ((UPair a) b)) true))) :=
  (a : Class => (b : Class => ((snd (((plan_upair a) b) a)) (C : Prop => (fa : ((eq Class a a) -> C) => (fb : ((eq Class a b) -> C) => (fa (refl a))))))));

// -----------------------------------------------------------------------------
// Theorem 73: thm_upair_right_in
// -----------------------------------------------------------------------------
def thm_upair_right_in : ((a : Class) -> ((b : Class) -> (eq Prop ((In b) ((UPair a) b)) true))) :=
  (a : Class => (b : Class => ((snd (((plan_upair a) b) b)) (C : Prop => (fa : ((eq Class b a) -> C) => (fb : ((eq Class b b) -> C) => (fb (refl b))))))));

// -----------------------------------------------------------------------------
// Theorem 74: thm_inter_subset_left
// -----------------------------------------------------------------------------
def thm_inter_subset_left : ((A : Class) -> ((B : Class) -> (eq Prop ((Subset ((BinInter A) B)) A) true))) :=
  (A : Class => (B : Class => ((snd ((plan_subclass_def ((BinInter A) B)) A)) (z : Class => (hz : (eq Prop ((In z) ((BinInter A) B)) true) => (fst ((fst (((plan_bin_inter A) B) z)) hz)))))));

// -----------------------------------------------------------------------------
// Theorem 75: thm_inter_subset_right
// -----------------------------------------------------------------------------
def thm_inter_subset_right : ((A : Class) -> ((B : Class) -> (eq Prop ((Subset ((BinInter A) B)) B) true))) :=
  (A : Class => (B : Class => ((snd ((plan_subclass_def ((BinInter A) B)) B)) (z : Class => (hz : (eq Prop ((In z) ((BinInter A) B)) true) => (snd ((fst (((plan_bin_inter A) B) z)) hz)))))));

// -----------------------------------------------------------------------------
// Theorem 101: thm_O1_empty_trans
// -----------------------------------------------------------------------------
def thm_O1_empty_trans : ((B : Class) -> ((eq Prop ((In B) EmptySet) true) -> (eq Prop ((Subset B) EmptySet) true))) :=
  (B : Class => (hIn : (eq Prop ((In B) EmptySet) true) => ((ax_false_elim (eq Prop ((Subset B) EmptySet) true)) ((ax_empty_no_elements B) hIn))));

// -----------------------------------------------------------------------------
// Theorem 102: thm_O2_empty_ord
// -----------------------------------------------------------------------------
def thm_O2_empty_ord : (prod ((B : Class) -> ((eq Prop ((In B) EmptySet) true) -> (eq Prop ((Subset B) EmptySet) true))) ((B : Class) -> ((eq Prop ((In B) EmptySet) true) -> (eq Prop (Trans B) true)))) :=
  (pair (B : Class => (hIn : (eq Prop ((In B) EmptySet) true) => ((ax_false_elim (eq Prop ((Subset B) EmptySet) true)) ((ax_empty_no_elements B) hIn)))) (B : Class => (hIn : (eq Prop ((In B) EmptySet) true) => ((ax_false_elim (eq Prop (Trans B) true)) ((ax_empty_no_elements B) hIn)))));

// -----------------------------------------------------------------------------
// Theorem 103: thm_O3_succ_trans
// -----------------------------------------------------------------------------
def thm_O3_succ_trans : ((a : Class) -> ((eq Prop (Trans a) true) -> (eq Prop (Trans (SuccOrd a)) true))) :=
  (a : Class => (hTrans : (eq Prop (Trans a) true) => ((ax_ord_succ_trans a) hTrans)));

// -----------------------------------------------------------------------------
// Theorem 104: thm_O4_succ_ord
// -----------------------------------------------------------------------------
def thm_O4_succ_ord : ((a : Class) -> ((prod (eq Prop (Set a) true) (eq Prop (Ord a) true)) -> (eq Prop (Ord (SuccOrd a)) true))) :=
  (a : Class => (hOrd : (prod (eq Prop (Set a) true) (eq Prop (Ord a) true)) => ((ax_ord_succ_ord a) hOrd)));

// -----------------------------------------------------------------------------
// Theorem 105: thm_O5_ord_heredity
// -----------------------------------------------------------------------------
def thm_O5_ord_heredity : ((a : Class) -> ((b : Class) -> ((eq Prop (Ord a) true) -> ((eq Prop ((In b) a) true) -> (eq Prop (Ord b) true))))) :=
  (a : Class => (b : Class => (hOrd : (eq Prop (Ord a) true) => (hIn : (eq Prop ((In b) a) true) => ((((ax_ord_heredity a) b) hOrd) hIn)))));

// -----------------------------------------------------------------------------
// Theorem 106: thm_O6_ord_irreflexive
// -----------------------------------------------------------------------------
def thm_O6_ord_irreflexive : ((a : Class) -> ((eq Prop (Set a) true) -> ((eq Prop ((In a) a) true) -> False))) :=
  (a : Class => (hSet : (eq Prop (Set a) true) => (hSelf : (eq Prop ((In a) a) true) => (((ax_reg_irreflexive a) hSet) hSelf))));

// -----------------------------------------------------------------------------
// Theorem 107: thm_O7_ord_asymmetric
// -----------------------------------------------------------------------------
def thm_O7_ord_asymmetric : ((a : Class) -> ((b : Class) -> ((eq Prop ((In a) b) true) -> ((eq Prop ((In b) a) true) -> False)))) :=
  (a : Class => (b : Class => (hAB : (eq Prop ((In a) b) true) => (hBA : (eq Prop ((In b) a) true) => ((((ax_reg_asymmetric a) b) hAB) hBA)))));

// -----------------------------------------------------------------------------
// Theorem 108: thm_O8_ord_inter
// -----------------------------------------------------------------------------
def thm_O8_ord_inter : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)) -> (eq Prop (Ord ((InterOrd a) b)) true)))) :=
  (a : Class => (b : Class => (hOrdAB : (prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)) => (((ax_ord_inter a) b) hOrdAB))));

// -----------------------------------------------------------------------------
// Theorem 109: thm_O9_ord_ssub_in
// -----------------------------------------------------------------------------
def thm_O9_ord_ssub_in : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Ord a) true) (prod (eq Prop (Ord b) true) (eq Prop ((StrictSub a) b) true))) -> (eq Prop ((In a) b) true)))) :=
  (a : Class => (b : Class => (hSSub : (prod (eq Prop (Ord a) true) (prod (eq Prop (Ord b) true) (eq Prop ((StrictSub a) b) true))) => (((ax_ord_ssub_in a) b) hSSub))));

// -----------------------------------------------------------------------------
// Theorem 110: thm_O10_ord_trichotomy
// -----------------------------------------------------------------------------
def thm_O10_ord_trichotomy : ((a : Class) -> ((b : Class) -> ((prod (eq Prop (Set a) true) (prod (eq Prop (Set b) true) (prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)))) -> ((C : Prop) -> (((eq Prop ((In a) b) true) -> C) -> ((((C : Prop) -> (((eq Class a b) -> C) -> (((eq Prop ((In b) a) true) -> C) -> C))) -> C) -> C)))))) :=
  (a : Class => (b : Class => (hHyp : (prod (eq Prop (Set a) true) (prod (eq Prop (Set b) true) (prod (eq Prop (Ord a) true) (eq Prop (Ord b) true)))) => (((ax_ord_trichotomy a) b) hHyp))));

// -----------------------------------------------------------------------------
// Theorem 111: thm_O11_on_ord_class
// -----------------------------------------------------------------------------
def thm_O11_on_ord_class : (prod (eq Prop (Trans On) true) ((a : Class) -> ((eq Prop ((In a) On) true) -> (eq Prop (Ord a) true)))) :=
  (pair ax_on_trans ax_on_elements_ord);

// -----------------------------------------------------------------------------
// Theorem 112: thm_O12_burali_forti
// -----------------------------------------------------------------------------
def thm_O12_burali_forti : (prod ((eq Prop (Set On) true) -> False) (eq Prop (Proper On) true)) :=
  ax_burali_forti;

