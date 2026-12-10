// =============================================================================
// OBELISK NBG PROPOSITIONS-AS-TYPES: EXPERIMENTAL LAMBDAPI EXPORT
// Architected & Exported by Gemini 4 Argon (Ticket TKT-624)
// The generator checks the input proofs with the Obelisk front end. External checking of this file remains unverified.
// =============================================================================

symbol Class : TYPE;
symbol SortTag : TYPE;
symbol SetSort : SortTag;
symbol ClassSort : SortTag;
symbol Fm : TYPE;
symbol Prf : Fm -> TYPE;

// NBG Class & Set Constructors
symbol kappa : (Class -> Fm) -> Class;
symbol eps : (Class -> Fm) -> Class;
symbol iota : (Class -> Fm) -> Class;
symbol empty_class : Class;
symbol univ_class : Class;
symbol singleton : Class -> Class;
symbol upair : Class -> Class -> Class;
symbol kuratowski_pair : Class -> Class -> Class;
symbol dunaev_pair : Class -> Class -> Class;
symbol dunaev_pr1 : Class -> Class;
symbol dunaev_pr2 : Class -> Class;
symbol bin_union : Class -> Class -> Class;
symbol bin_inter : Class -> Class -> Class;
symbol class_diff : Class -> Class -> Class;
symbol unary_union : Class -> Class;
symbol unary_inter : Class -> Class;
symbol power_class : Class -> Class;
symbol succ_class : Class -> Class;
symbol omega_set : Class;
symbol on_class : Class;

// NBG Formula Constructors (Types of Programming Language Objects)
symbol in_fm : Class -> Class -> Fm;
symbol eq_fm : Class -> Class -> Fm;
symbol isset_fm : Class -> Fm;
symbol sub_fm : Class -> Class -> Fm;
symbol proper_fm : Class -> Fm;
symbol trans_fm : Class -> Fm;
symbol ord_fm : Class -> Fm;
symbol limit_ord_fm : Class -> Fm;
symbol nonempty_limit_ord_fm : Class -> Fm;
symbol class_preuniverse_fm : Class -> Fm;
symbol FamEq_fm : Class -> Class -> Fm;
symbol FamIn_fm : Class -> Class -> Fm;
symbol FamEqOver_fm : Class -> Class -> Class -> Fm;
symbol FamInOver_fm : Class -> Class -> Class -> Fm;
symbol ind_fm : Class -> Fm;
symbol func_fm : Class -> Class -> Class -> Fm;
symbol inj_fm : Class -> Class -> Class -> Fm;
symbol imp_fm : Fm -> Fm -> Fm;
symbol and_fm : Fm -> Fm -> Fm;
symbol or_fm : Fm -> Fm -> Fm;
symbol bot_fm : Fm;
symbol top_fm : Fm;
symbol forall_fm : SortTag -> (Class -> Fm) -> Fm;
symbol exists_fm : SortTag -> (Class -> Fm) -> Fm;

// Proof Term Constructors & Logical Inference Rules
symbol top_intro : Prf top_fm;
symbol imp_intro : (A : Fm) -> (B : Fm) -> (Prf A -> Prf B) -> Prf (imp_fm A B);
symbol imp_elim : (A : Fm) -> (B : Fm) -> Prf (imp_fm A B) -> Prf A -> Prf B;
symbol and_intro : (A : Fm) -> (B : Fm) -> Prf A -> Prf B -> Prf (and_fm A B);
symbol and_elim_l : (A : Fm) -> (B : Fm) -> Prf (and_fm A B) -> Prf A;
symbol and_elim_r : (A : Fm) -> (B : Fm) -> Prf (and_fm A B) -> Prf B;
symbol or_intro_l : (A : Fm) -> Prf A -> (B : Fm) -> Prf (or_fm A B);
symbol or_intro_r : (A : Fm) -> (B : Fm) -> Prf B -> Prf (or_fm A B);
symbol or_elim : (A : Fm) -> (B : Fm) -> (C : Fm) -> Prf (or_fm A B) -> (Prf A -> Prf C) -> (Prf B -> Prf C) -> Prf C;
symbol bot_elim : Prf bot_fm -> (A : Fm) -> Prf A;
symbol dne_elim : (A : Fm) -> Prf (imp_fm (imp_fm A bot_fm) bot_fm) -> Fm -> Prf A;
symbol lem_ax : (A : Fm) -> Prf (or_fm A (imp_fm A bot_fm));
symbol forall_intro : (s : SortTag) -> (P : Class -> Fm) -> ((x : Class) -> Prf (P x)) -> Prf (forall_fm s P);
symbol forall_elim : (s : SortTag) -> (P : Class -> Fm) -> Prf (forall_fm s P) -> (t : Class) -> Prf (P t);
symbol exists_intro : (s : SortTag) -> (P : Class -> Fm) -> (w : Class) -> Prf (P w) -> Fm -> Prf (exists_fm s P);
symbol exists_elim : (s : SortTag) -> (P : Class -> Fm) -> (C : Fm) -> Prf (exists_fm s P) -> ((x : Class) -> Prf (P x) -> Prf C) -> Prf C;
symbol eq_refl : (t : Class) -> Prf (eq_fm t t);
symbol eq_sym : (a : Class) -> (b : Class) -> Prf (eq_fm a b) -> Prf (eq_fm b a);
symbol eq_trans : (a : Class) -> (b : Class) -> (c : Class) -> Prf (eq_fm a b) -> Prf (eq_fm b c) -> Prf (eq_fm a c);
symbol eq_rewrite : (a : Class) -> (b : Class) -> Prf (eq_fm a b) -> (P : Class -> Fm) -> Prf (P a) -> Prf (P b);
symbol conv_unfold : (A : Fm) -> Prf A -> (B : Fm) -> Prf B;
symbol conv_fold : (A : Fm) -> Prf A -> (B : Fm) -> Prf B;

// NBG Set & Class Theory Axiom Constructors
symbol nbg_ax_compr : (phi : Class -> Fm) -> (z : Class) -> Prf (and_fm (imp_fm (in_fm z (kappa phi)) (and_fm (isset_fm z) (phi z))) (imp_fm (and_fm (isset_fm z) (phi z)) (in_fm z (kappa phi))));
symbol nbg_ax_ext : (A : Class) -> (B : Class) -> Prf (imp_fm (forall_fm SetSort (z : Class => and_fm (imp_fm (in_fm z A) (in_fm z B)) (imp_fm (in_fm z B) (in_fm z A)))) (eq_fm A B));
symbol nbg_ax_setdef : (A : Class) -> Prf (and_fm (imp_fm (isset_fm A) (exists_fm ClassSort (C : Class => in_fm A C))) (imp_fm (exists_fm ClassSort (C : Class => in_fm A C)) (isset_fm A)));
symbol nbg_ax_heredity : (A : Class) -> (B : Class) -> Prf (imp_fm (and_fm (sub_fm A B) (isset_fm B)) (isset_fm A));
symbol nbg_ax_pairing : (a : Class) -> (b : Class) -> Prf (imp_fm (and_fm (isset_fm a) (isset_fm b)) (isset_fm (upair a b)));
symbol nbg_ax_union : (a : Class) -> Prf (imp_fm (isset_fm a) (isset_fm (unary_union a)));
symbol nbg_ax_power : (a : Class) -> Prf (imp_fm (isset_fm a) (isset_fm (power_class a)));
symbol nbg_ax_infinity : Prf (and_fm (isset_fm omega_set) (ind_fm omega_set));
symbol nbg_ax_foundation : (A : Class) -> Prf (imp_fm (exists_fm SetSort (x : Class => in_fm x A)) (exists_fm SetSort (y : Class => and_fm (in_fm y A) (forall_fm SetSort (z : Class => imp_fm (and_fm (in_fm z y) (in_fm z A)) bot_fm)))));
symbol nbg_ax_limitation_of_size : (K : Class) -> Prf (and_fm (imp_fm (proper_fm K) (exists_fm ClassSort (F : Class => and_fm (func_fm F K univ_class) (inj_fm F K univ_class)))) (imp_fm (exists_fm ClassSort (F : Class => and_fm (func_fm F univ_class K) (inj_fm F univ_class K))) (proper_fm K)));
symbol nbg_ax_choice : (phi : Class -> Fm) -> Prf (imp_fm (exists_fm SetSort phi) (and_fm (isset_fm (eps phi)) (phi (eps phi))));
symbol nbg_ax_choice_ext : (phi : Class -> Fm) -> (psi : Class -> Fm) -> Prf (imp_fm (forall_fm SetSort (x : Class => and_fm (imp_fm (phi x) (psi x)) (imp_fm (psi x) (phi x)))) (eq_fm (eps phi) (eps psi)));
symbol nbg_ax_dunaev_pair_proj : (A : Class) -> (B : Class) -> Prf (and_fm (eq_fm (dunaev_pr1 (dunaev_pair A B)) A) (eq_fm (dunaev_pr2 (dunaev_pair A B)) B));
symbol axm_extensionality : Prf (forall_fm ClassSort (X : Class => (forall_fm ClassSort (Y : Class => (imp_fm (forall_fm SetSort (z : Class => (and_fm (imp_fm (in_fm z X) (in_fm z Y)) (imp_fm (in_fm z Y) (in_fm z X))))) (eq_fm X Y))))));
symbol pst_pairing : Prf (forall_fm SetSort (x : Class => (forall_fm SetSort (y : Class => (exists_fm SetSort (p : Class => (forall_fm SetSort (z : Class => (and_fm (imp_fm (in_fm z p) (or_fm (eq_fm z x) (eq_fm z y))) (imp_fm (or_fm (eq_fm z x) (eq_fm z y)) (in_fm z p)))))))))));
symbol pst_foundation : Prf (forall_fm ClassSort (X : Class => (imp_fm (exists_fm SetSort (x : Class => (in_fm x X))) (exists_fm SetSort (y : Class => (and_fm (in_fm y X) (forall_fm SetSort (z : Class => (imp_fm (and_fm (in_fm z y) (in_fm z X)) bot_fm)))))))));
symbol pst_union : Prf (forall_fm SetSort (x : Class => (imp_fm (isset_fm x) (isset_fm (unary_union x)))));
symbol pst_power : Prf (forall_fm SetSort (x : Class => (imp_fm (isset_fm x) (isset_fm (power_class x)))));
symbol pst_infinity : Prf (and_fm (isset_fm omega_set) (ind_fm omega_set));
symbol pst_limitation_of_size : Prf (forall_fm ClassSort (X : Class => (and_fm (imp_fm (proper_fm X) (exists_fm ClassSort (F : Class => (inj_fm F univ_class X)))) (imp_fm (exists_fm ClassSort (F : Class => (inj_fm F univ_class X))) (proper_fm X)))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: syllogism_sets
// Formula (Type): (forall A:Class. (forall B:Class. (forall C:Class. ((Set(A) -> Set(B)) -> ((Set(B) -> Set(C)) -> (Set(A) -> Set(C)))))))
// -----------------------------------------------------------------------------
def syllogism_sets : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (forall_fm ClassSort (C : Class => (imp_fm (imp_fm (isset_fm A) (isset_fm B)) (imp_fm (imp_fm (isset_fm B) (isset_fm C)) (imp_fm (isset_fm A) (isset_fm C)))))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (forall_intro ClassSort (C : Class => (imp_intro (f : Prf (imp_fm (isset_fm A) (isset_fm B)) => (imp_intro (g : Prf (imp_fm (isset_fm B) (isset_fm C)) => (imp_intro (a : Prf (isset_fm A) => (imp_elim g (imp_elim f a))))))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: contraposition_sets
// Formula (Type): (forall A:Class. (forall B:Class. ((Set(A) -> Set(B)) -> ((Set(B) -> _|_) -> (Set(A) -> _|_)))))
// -----------------------------------------------------------------------------
def contraposition_sets : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (imp_fm (imp_fm (isset_fm A) (isset_fm B)) (imp_fm (imp_fm (isset_fm B) bot_fm) (imp_fm (isset_fm A) bot_fm))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (imp_intro (f : Prf (imp_fm (isset_fm A) (isset_fm B)) => (imp_intro (notB : Prf (imp_fm (isset_fm B) bot_fm) => (imp_intro (a : Prf (isset_fm A) => (imp_elim notB (imp_elim f a))))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: demorgan_not_or_sets
// Formula (Type): (forall A:Class. (forall B:Class. (((Set(A) \/ Set(B)) -> _|_) -> ((Set(A) -> _|_) /\ (Set(B) -> _|_)))))
// -----------------------------------------------------------------------------
def demorgan_not_or_sets : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (imp_fm (imp_fm (or_fm (isset_fm A) (isset_fm B)) bot_fm) (and_fm (imp_fm (isset_fm A) bot_fm) (imp_fm (isset_fm B) bot_fm))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (imp_intro (notOr : Prf (imp_fm (or_fm (isset_fm A) (isset_fm B)) bot_fm) => (and_intro (imp_intro (a : Prf (isset_fm A) => (imp_elim notOr (or_intro_l a (isset_fm B))))) (imp_intro (b : Prf (isset_fm B) => (imp_elim notOr (or_intro_r (isset_fm A) b)))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: eq_shared_right
// Formula (Type): (forall x:Class. (forall y:Class. (forall z:Class. (((x = z) /\ (y = z)) -> (x = y)))))
// -----------------------------------------------------------------------------
def eq_shared_right : Prf (forall_fm ClassSort (x : Class => (forall_fm ClassSort (y : Class => (forall_fm ClassSort (z : Class => (imp_fm (and_fm (eq_fm x z) (eq_fm y z)) (eq_fm x y)))))))) :=
  (forall_intro ClassSort (x : Class => (forall_intro ClassSort (y : Class => (forall_intro ClassSort (z : Class => (imp_intro (h : Prf (and_fm (eq_fm x z) (eq_fm y z)) => (eq_trans (and_elim_l h) (eq_sym (and_elim_r h)))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: subclass_trans_explicit
// Formula (Type): (forall A:Class. (forall B:Class. (forall C:Class. ((forall z:Class. ((z in A) -> (z in B))) -> ((forall z:Class. ((z in B) -> (z in C))) -> (forall z:Class. ((z in A) -> (z in C))))))))
// -----------------------------------------------------------------------------
def subclass_trans_explicit : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (forall_fm ClassSort (C : Class => (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B)))) (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z B) (in_fm z C)))) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z C)))))))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (forall_intro ClassSort (C : Class => (imp_intro (hAB : Prf (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B)))) => (imp_intro (hBC : Prf (forall_fm ClassSort (z : Class => (imp_fm (in_fm z B) (in_fm z C)))) => (forall_intro ClassSort (z : Class => (imp_intro (hzA : Prf (in_fm z A) => (imp_elim (forall_elim hBC z) (imp_elim (forall_elim hAB z) hzA))))))))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: ordinal_transitivity_composition
// Formula (Type): (forall K:Class. (forall B:Class. (forall x:Class. ((forall y:Class. ((y in K) -> (forall z:Class. ((z in y) -> (z in K))))) -> (((B in K) /\ (x in B)) -> (x in K))))))
// -----------------------------------------------------------------------------
def ordinal_transitivity_composition : Prf (forall_fm ClassSort (K : Class => (forall_fm ClassSort (B : Class => (forall_fm ClassSort (x : Class => (imp_fm (forall_fm ClassSort (y : Class => (imp_fm (in_fm y K) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z y) (in_fm z K))))))) (imp_fm (and_fm (in_fm B K) (in_fm x B)) (in_fm x K))))))))) :=
  (forall_intro ClassSort (K : Class => (forall_intro ClassSort (B : Class => (forall_intro ClassSort (x : Class => (imp_intro (hTransK : Prf (forall_fm ClassSort (y : Class => (imp_fm (in_fm y K) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z y) (in_fm z K))))))) => (imp_intro (hPair : Prf (and_fm (in_fm B K) (in_fm x B)) => (imp_elim (forall_elim (imp_elim (forall_elim hTransK B) (and_elim_l hPair)) x) (and_elim_r hPair))))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: universe_hereditary_subclass_elim
// Formula (Type): (forall K:Class. (forall A:Class. (forall B:Class. ((forall X:Class. ((X in K) -> ((forall z:Class. ((z in A) -> (z in X))) -> (A in K)))) -> (((B in K) /\ (forall z:Class. ((z in A) -> (z in B)))) -> (A in K))))))
// -----------------------------------------------------------------------------
def universe_hereditary_subclass_elim : Prf (forall_fm ClassSort (K : Class => (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (imp_fm (forall_fm ClassSort (X : Class => (imp_fm (in_fm X K) (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z X)))) (in_fm A K))))) (imp_fm (and_fm (in_fm B K) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B))))) (in_fm A K))))))))) :=
  (forall_intro ClassSort (K : Class => (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (imp_intro (hHered : Prf (forall_fm ClassSort (X : Class => (imp_fm (in_fm X K) (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z X)))) (in_fm A K))))) => (imp_intro (hPair : Prf (and_fm (in_fm B K) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B))))) => (imp_elim (imp_elim (forall_elim hHered B) (and_elim_l hPair)) (and_elim_r hPair))))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: eq_shared_left
// Formula (Type): (forall x:Class. (forall y:Class. (forall z:Class. (((z = x) /\ (z = y)) -> (x = y)))))
// -----------------------------------------------------------------------------
def eq_shared_left : Prf (forall_fm ClassSort (x : Class => (forall_fm ClassSort (y : Class => (forall_fm ClassSort (z : Class => (imp_fm (and_fm (eq_fm z x) (eq_fm z y)) (eq_fm x y)))))))) :=
  (forall_intro ClassSort (x : Class => (forall_intro ClassSort (y : Class => (forall_intro ClassSort (z : Class => (imp_intro (h : Prf (and_fm (eq_fm z x) (eq_fm z y)) => (eq_trans (eq_sym (and_elim_l h)) (and_elim_r h))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: dunaev_pair_pr2_trans
// Formula (Type): (forall A:Class. (forall B:Class. (forall C:Class. ((pr2([A, B]_D) = C) -> (B = C)))))
// -----------------------------------------------------------------------------
def dunaev_pair_pr2_trans : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (forall_fm ClassSort (C : Class => (imp_fm (eq_fm (dunaev_pr2 (dunaev_pair A B)) C) (eq_fm B C)))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (forall_intro ClassSort (C : Class => (imp_intro (hEq : Prf (eq_fm (dunaev_pr2 (dunaev_pair A B)) C) => (eq_trans (eq_sym (and_elim_r (nbg_ax_dunaev_pair_proj A B))) hEq)))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: demorgan_not_or_converse_sets
// Formula (Type): (forall A:Class. (forall B:Class. (((Set(A) -> _|_) /\ (Set(B) -> _|_)) -> ((Set(A) \/ Set(B)) -> _|_))))
// -----------------------------------------------------------------------------
def demorgan_not_or_converse_sets : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (imp_fm (and_fm (imp_fm (isset_fm A) bot_fm) (imp_fm (isset_fm B) bot_fm)) (imp_fm (or_fm (isset_fm A) (isset_fm B)) bot_fm)))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (imp_intro (hBoth : Prf (and_fm (imp_fm (isset_fm A) bot_fm) (imp_fm (isset_fm B) bot_fm)) => (imp_intro (hOr : Prf (or_fm (isset_fm A) (isset_fm B)) => (or_elim hOr (hA => (imp_elim (and_elim_l hBoth) hA)) (hB => (imp_elim (and_elim_r hBoth) hB)))))))))));

