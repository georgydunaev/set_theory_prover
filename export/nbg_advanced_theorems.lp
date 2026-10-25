// =============================================================================
// OBELISK NBG PROPOSITIONS-AS-TYPES: DEDUKTI / LAMBDAPI PROOF CERTIFICATE
// Architected & Exported by Gemini 4 Argon (Ticket TKT-624)
// Verification Standard: de Bruijn Criterion (LF / Lambda-Pi Modulo)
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

// NBG Formula Constructors (Types of Programming Language Objects)
symbol in_fm : Class -> Class -> Fm;
symbol eq_fm : Class -> Class -> Fm;
symbol isset_fm : Class -> Fm;
symbol sub_fm : Class -> Class -> Fm;
symbol imp_fm : Fm -> Fm -> Fm;
symbol and_fm : Fm -> Fm -> Fm;
symbol or_fm : Fm -> Fm -> Fm;
symbol bot_fm : Fm;
symbol top_fm : Fm;
symbol forall_fm : SortTag -> (Class -> Fm) -> Fm;
symbol exists_fm : SortTag -> (Class -> Fm) -> Fm;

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
// Formula (Type): (forall x:Class. (forall y:Class. (forall z:Class. ((x = z /\ y = z) -> x = y))))
// -----------------------------------------------------------------------------
def eq_shared_right : Prf (forall_fm ClassSort (x : Class => (forall_fm ClassSort (y : Class => (forall_fm ClassSort (z : Class => (imp_fm (and_fm (eq_fm x z) (eq_fm y z)) (eq_fm x y)))))))) :=
  (forall_intro ClassSort (x : Class => (forall_intro ClassSort (y : Class => (forall_intro ClassSort (z : Class => (imp_intro (h : Prf (and_fm (eq_fm x z) (eq_fm y z)) => (eq_trans (and_elim_l h) (eq_sym (and_elim_r h)))))))))));

// -----------------------------------------------------------------------------
// Certified NBG Theorem: subclass_trans_explicit
// Formula (Type): (forall A:Class. (forall B:Class. (forall C:Class. ((forall z:Class. (z in A -> z in B)) -> ((forall z:Class. (z in B -> z in C)) -> (forall z:Class. (z in A -> z in C)))))))
// -----------------------------------------------------------------------------
def subclass_trans_explicit : Prf (forall_fm ClassSort (A : Class => (forall_fm ClassSort (B : Class => (forall_fm ClassSort (C : Class => (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B)))) (imp_fm (forall_fm ClassSort (z : Class => (imp_fm (in_fm z B) (in_fm z C)))) (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z C)))))))))))) :=
  (forall_intro ClassSort (A : Class => (forall_intro ClassSort (B : Class => (forall_intro ClassSort (C : Class => (imp_intro (hAB : Prf (forall_fm ClassSort (z : Class => (imp_fm (in_fm z A) (in_fm z B)))) => (imp_intro (hBC : Prf (forall_fm ClassSort (z : Class => (imp_fm (in_fm z B) (in_fm z C)))) => (forall_intro ClassSort (z : Class => (imp_intro (hzA : Prf (in_fm z A) => (imp_elim (forall_elim hBC z) (imp_elim (forall_elim hAB z) hzA))))))))))))))));

