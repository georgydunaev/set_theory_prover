(* Resolve the pedestal and notation registries before any reference page is rendered. *)
structure MKTD3References =
struct
  structure Pedestal = VerifiedTheorems
  datatype role = Primary of {name: string, definition: string option}
                | NotationFor of string
                | Standalone
  type reference = {slug: string, title: string, explanation: string, role: role,
                    related: (string * string) list}
  fun primary name = Primary {name = name, definition = NONE}
  fun defined name id = Primary {name = name, definition = SOME id}

  val registry : reference list = [
    {slug = "conditionals-if-dep", title = "Dependent conditional branches", role = Standalone,
     explanation = "The checked branch elimination rules take a pair of branch proofs. The true branch applies the first proof to evidence for the proposition. The false branch applies the second to evidence for its negation.",
     related = [("thm_if_dep_true_branch", "Checked true branch"),
                ("thm_if_dep_false_branch", "Checked false branch")]},
    {slug = "exists-binder", title = "Existential quantification", role = Standalone,
     explanation = "An existential proposition admits elimination into any proposition. Its bounded form requires the witness to belong to the indicated class.", related = []},
    {slug = "lambda-binder", title = "Lambda abstraction", role = Standalone,
     explanation = ("A lambda " ^ g_greek_small_lamda ^ "(x : A) e introduces a dependent function. Applying it to a : A reduces to e with a substituted for x."),
     related = []},
    {slug = "fst-op", title = "First projection (fst)", role = Standalone,
     explanation = ("For a pair p : " ^ g_greek_cap_sigma ^ "(x : A) B, fst p has type A."),
     related = []},
    {slug = "snd-op", title = "Second projection (snd)", role = Standalone,
     explanation = ("For p : " ^ g_greek_cap_sigma ^ "(x : A) B, snd p has type B[fst p/x]."),
     related = []},
    {slug = "prop-sort", title = "Propositions (Prop)", role = primary "Prop",
     explanation = "If A : Prop, a term p : A is a proof of A.",
     related = []},
    {slug = "func-arrow", title = ("Function type (" ^ g_rightwards_arrow ^ ")"), role = Standalone,
     explanation = ("A " ^ g_rightwards_arrow ^ " B abbreviates a dependent product whose result type B is independent of the argument. Applying a function of this type to a term of type A gives a term of type B."),
     related = []},
    {slug = "prod-type", title = "Binary product", role = Standalone,
     explanation = ("In the .mktd3 surface language, A " ^ g_multiplication_sign ^ " B is the type of pairs with first component in A and second component in B."),
     related = []},
    {slug = "type-iff", title = "Type equivalence", role = Standalone,
     explanation = ("A " ^ g_left_right_arrow ^ " B is the defined type Iff A B (DependentEval.definitionTable): its only constructor pairs a function from A to B with a function from B to A, so A " ^ g_left_right_arrow ^ " B unfolds to (A " ^ g_rightwards_arrow ^ " B) " ^ g_multiplication_sign ^ " (B " ^ g_rightwards_arrow ^ " A). Statements name A and B once instead of twice. The .mktd3 surface language has the same notation (TIff)."),
     related = []},
    {slug = "Or", title = "Disjunction", role = defined "Or" "def_or",
     explanation = "Or A B follows from A, and it follows from B. Every proposition that follows from A and also follows from B follows from Or A B.",
     related = []},
    {slug = "unit-type", title = "Unit type", role = NotationFor "Unit",
     explanation = "Unit is the defined type Sum True False (DefTerm, #8226); its element is Tt, the only one up to proof irrelevance (thm_unit_eta). It differs from the proposition True, whose type is Prop.",
     related = []},
    {slug = "void-type", title = "Void type", role = NotationFor "Empty",
     explanation = "Empty is the defined type W Unit (fn _ => Unit) (DefTerm, #8226): every node has a child, so no tree is well founded, and EmptyElim maps it into every type. It differs from the proposition False, whose type is Prop.",
     related = []},
    {slug = "class-type", title = "Class", role = primary "Class",
     explanation = ("Class is a large base type: its carrier, the classes, is not a set. The type checker assigns it the sort " ^ DependentSyntax.largeTypeWord ^ "_1."),
     related = []},
    {slug = "type-sort", title = "Type and the large levels", role = Standalone,
     explanation = ("Type alone is the sort of all types; it is not itself a type. The large sorts are " ^ DependentSyntax.largeTypeWord ^ "_i : " ^ DependentSyntax.largeTypeWord ^ "_(i+1); for example " ^ DependentSyntax.largeTypeWord ^ "_0 : " ^ DependentSyntax.largeTypeWord ^ "_1 is a typing judgement. Small types, whose model is a set, form the separate hierarchy " ^ DependentSyntax.smallTypeWord ^ "_n (#8228)."),
     related = []},
    {slug = "binders", title = "Binders", role = Standalone,
     explanation = ("In " ^ g_greek_cap_pi ^ "(x : A) B the type B can depend on x. In " ^ g_greek_small_lamda ^ "(x : A) e the occurrence of x binds uses in the body e."),
     related = []},
    {slug = "variables", title = "Variables", role = Standalone,
     explanation = ("In the context x : A, the variable x has type A. In " ^ g_greek_small_lamda ^ "(x : A) x the occurrence in the body refers to the lambda binder."),
     related = []},
    {slug = "pi-binder", title = ("Dependent product (" ^ g_greek_cap_pi ^ ")"), role = Standalone,
     explanation = ("A term of type " ^ g_greek_cap_pi ^ "(x : A) B maps each a : A to a result of type B[a/x]. Lambda abstraction introduces a term of this type."),
     related = [("thm_pigraph_application", "The value of a member of the class product")]},
    {slug = "sigma-binder", title = ("Dependent sum (" ^ g_greek_cap_sigma ^ ")"), role = Standalone,
     explanation = ("A term of type " ^ g_greek_cap_sigma ^ "(x : A) B pairs a first component a : A with a second component of type B[a/x]."),
     related = []},
    {slug = "let-binder", title = "Let binding", role = Standalone,
     explanation = "In let x = t in e, x is bound in e. Zeta reduction substitutes t for x in the body.",
     related = []},
    {slug = "eq-pred", title = "Identity type", role = Standalone,
     explanation = "Reflexivity supplies evidence that a term equals itself. Equality transport uses an equality proof to move evidence between the corresponding propositions.",
     related = []},
    {slug = "ordered-pair", title = "Kuratowski pair", role = Standalone,
     explanation = "The .mktd3 surface constructor COPair(a,b) represents the set pair {{a},{a,b}} and prints as opairK(a,b).",
     related = []},
    {slug = "in-pred", title = ("Membership (" ^ g_element_of ^ ")"), role = primary "In",
     explanation = "In x A is the proposition that the class x belongs to A.",
     related = []},
    {slug = "sub-pred", title = ("Subclass inclusion (" ^ g_subset_of_or_equal_to ^ ")"), role = defined "Subclass" "def_subclass",
     explanation = "Subclass A B is the proposition that every element of A belongs to B.",
     related = []},
    {slug = "set-pred", title = "Sethood", role = defined "isSet" "def_is_set",
     explanation = "isSet x is the proposition that the class x is a set.",
     related = []},
    {slug = "proper-pred", title = "Proper class", role = defined "isProper" "def_is_proper",
     explanation = "isProper x is the proposition that x is a proper class.",
     related = []},
    {slug = "emptyset-const", title = "Empty set", role = defined "EmptySet" "def_empty_set",
     explanation = "A class X equals EmptySet (" ^ g_empty_set ^ ") exactly when X has no elements.",
     related = []},
    {slug = "universal-class-const", title = "Universal class", role = defined "V" "def_universal_class",
     explanation = "V denotes the class of all sets.",
     related = []},
    {slug = "power-op", title = "Powerclass", role = primary "Power",
     explanation = "Power A denotes the class of subsets of A.",
     related = []},
    {slug = "trans-pred", title = "Transitivity", role = primary "isTransClass",
     explanation = "isTransClass A expresses that A contains the elements of its elements.",
     related = []},
    {slug = "ord-pred", title = "Ordinal", role = defined "isOrdClass" "def_ord",
     explanation = "isOrdClass x is the proposition that x is an ordinal class: an ordinal, or the class ON of all ordinals.",
     related = []},
    {slug = "on-const", title = "Class of ordinals", role = defined "ON" "def_on",
     explanation = "ON denotes the class of ordinal sets.",
     related = []},
    {slug = "bigunion-op", title = "Union", role = defined "Union" "def_unary_union",
     explanation = "Union A collects the elements of the members of A.",
     related = []},
    {slug = "biginter-op", title = "Intersection", role = defined "Inter" "def_unary_inter",
     explanation = "Inter A collects the sets that belong to every member of A.",
     related = []},
    {slug = "binunion-op", title = "Binary union", role = defined "BinUnion" "def_binary_union",
     explanation = "BinUnion A B collects the elements belonging to A or B.",
     related = []},
    {slug = "Complement", title = "Complement", role = defined "Complement" "def_complement",
     explanation = "Complement A collects the sets that do not belong to A.",
     related = []},
    {slug = "Difference", title = "Difference", role = defined "Difference" "def_difference",
     explanation = "Difference A B collects the elements of A that do not belong to B.",
     related = []},
    {slug = "RelConverse", title = "Converse relation", role = defined "RelConverse" "def_rel_converse",
     explanation = "RelConverse R collects the pairs (x,y) whose reversal (y,x) belongs to R.",
     related = []},
    {slug = "bininter-op", title = "Binary intersection", role = defined "BinInter" "def_binary_inter",
     explanation = "BinInter A B collects the elements belonging to both A and B.",
     related = []},
    {slug = "dom-op", title = "Domain", role = primary "Dom",
     explanation = "Dom R gives the domain of the relation R.",
     related = []},
    {slug = "ClassFunction", title = "Class function", role = defined "isClassFunction" "def_class_function",
     explanation = "A class function maps its domain to V and consists entirely of graph pairs.", related = []},
    {slug = "IdentityClassFunction", title = "Identity class function", role = defined "IdentityClassFunction" "def_identity_class_function",
     explanation = "The graph consists of the pairs (x,x) for sets x.", related = []},
    {slug = "IndexedUnionClosed", title = "Closure under indexed unions", role = defined "isIndexedUnionClosed" "def_indexed_union_closed",
     explanation = "A class U is closed under unions indexed by its members when the values of the indexing class function belong to U.", related = []},
    {slug = "FamEqOver", title = "Family equality on an index class", role = defined "FamEqOver" "def_family_equality_over",
     explanation = "FamEqOver(F,G,A) says F(x) equals G(x) for each x in A.", related = []},
    {slug = "FamInOver", title = "Family membership on an index class", role = defined "FamInOver" "def_family_membership_over",
     explanation = "FamInOver(F,G,A) says F(x) belongs to G(x) for each x in A.", related = []},
    {slug = "FamEq", title = "Family equality", role = defined "FamEq" "def_family_equality",
     explanation = "FamEq(F,G) says that F and G have the same domain and equal values at every x in it.", related = []},
    {slug = "FamIn", title = "Family membership", role = defined "FamIn" "def_family_membership",
     explanation = "FamIn(F,G) says that F and G have the same domain and F(x) belongs to G(x) for every x in it.", related = []},
    {slug = "image-op", title = "Relational image", role = defined "Image" "def_relational_image",
     explanation = "Image(F,A) collects the set values F(x) for members x of A.",
     related = []},
    {slug = "singleton-op", title = "Singleton", role = defined "Singleton" "def_singleton",
     explanation = "Singleton takes one class argument and returns a class.",
     related = []},
    {slug = "upair-op", title = "Unordered pair", role = defined "UPair" "def_upair",
     explanation = "UPair takes two class arguments and returns their unordered pair.",
     related = []},
    {slug = "valof-op", title = "Value at an argument", role = primary "ValOf",
     explanation = "ValOf takes a class relation and a class argument and returns a class. It is a constant in the proof context.",
     related = []},
    {slug = "opair-op", title = "Dunaev ordered pair", role = defined "DOPair" "def_dunaev_opair",
     explanation = "DOPair encodes an ordered pair of classes. DunaevPr1 and DunaevPr2 recover its components.",
     related = []},
    {slug = "func-pred", title = "Function predicate", role = defined "isFunc" "def_relational_func",
     explanation = "isFunc f is a proposition about a class representing a function.",
     related = []},
    {slug = "TaggedElement", title = "Tagged element", role = defined "TaggedElement" "def_tagged_element",
     explanation = "TaggedElement(a,n) carries a with tag n in a marked class.", related = []},
    {slug = "Mark", title = "Class marking", role = defined "Mark" "def_mark",
     explanation = "Mark(A,n) tags the elements of A with n and includes a header carrying that tag.", related = []},
    {slug = "ClassMap", title = "Class map with specified domain and codomain", role = defined "ClassMap" "def_class_map",
     explanation = "A class map from A to B is a single-valued graph of pairs in A by B with an output for every member of A.", related = []},
    {slug = "AtMostOne", title = "At most one", role = defined "AtMostOne" "def_at_most_one",
     explanation = "AtMostOne P holds when any two classes satisfying P are equal.", related = []},
    {slug = "Injective", title = "Injective class", role = defined "isInjective" "def_injective",
     explanation = "F is injective when, for every y, at most one x has its edge (x,y) in F.", related = []},
    {slug = "ClassInjection", title = "Class injection", role = defined "isClassInjection" "def_class_injection",
     explanation = "A class injection is a class function that is injective.", related = []},
    {slug = "CardLessEq", title = "Cardinal comparison by injection", role = defined "CardLessEq" "def_card_less_eq",
     explanation = "A compares below B when a class injection with domain A takes its values in B.", related = []},
    {slug = "card-op", title = "Cardinality", role = primary "Cardinality",
     explanation = "Cardinality maps a class to its cardinality in the intended class model.",
     related = []},
    {slug = "card-pred", title = "Cardinal predicate", role = defined "isCard" "def_is_card",
     explanation = "isCard x is the proposition that x is a cardinal.",
     related = []},
    {slug = "class-preuniverse-pred", title = "Class-preuniverse predicate", role = defined "isClassPreuniverse" "def_class_preuniverse",
     explanation = "A transitive, hereditary, powerful, pairful and tight class.", related = []},
    {slug = "limit-ordinal", title = "Limit ordinal class", role = defined "isLimitOrd" "def_limit_ordinal",
     explanation = "An ordinal class closed under ordinal successor. The empty ordinal satisfies this definition.", related = []},
    {slug = "nonempty-limit-ordinal", title = "Nonempty limit ordinal class", role = defined "isNonemptyLimitOrd" "def_nonempty_limit_ordinal_class",
     explanation = "A successor-closed ordinal class distinct from the empty set.", related = []},
    {slug = "class-universe-pred", title = "Class-universe predicate", role = defined "isClassUniverse" "def_class_universe",
     explanation = "isClassUniverse U is the conjunction of omega in U and isClassPreuniverse U.",
     related = []},
    {slug = "universe-pred", title = "Universe predicate", role = defined "isUniverse" "def_universe",
     explanation = "isUniverse U is the conjunction of isClassUniverse U and isSet U.",
     related = []},
    {slug = "set1", title = "Ordinal one", role = defined "set1" "def_set1",
     explanation = "The set whose only element is the empty set.", related = []},
    {slug = "set2", title = "Ordinal two", role = defined "set2" "def_set2",
     explanation = "The set whose elements are the empty set and ordinal one.", related = []},
    {slug = "tagged-projection", title = "Projection at a tag", role = defined "pr" "def_tagged_projection",
     explanation = "pr(s)(L) contains the sets whose s-tagged elements belong to L.", related = []},
    {slug = "pr1-op", title = "First projection", role = defined "DunaevPr1" "def_first_projection",
     explanation = "DunaevPr1 returns the first component of a Dunaev pair.",
     related = []},
    {slug = "pr2-op", title = "Second projection", role = defined "DunaevPr2" "def_second_projection",
     explanation = "DunaevPr2 returns the second component of a Dunaev pair.",
     related = []},
    {slug = "ind-pred", title = "Inductive class", role = defined "isIndClass" "def_inductive",
     explanation = "isIndClass X expresses closure under ordinal successor together with membership of the empty set.",
     related = []},
    {slug = "omega-const", title = "Omega", role = defined "omega" "def_omega",
     explanation = "The class omega is the smallest successor-inductive ordinal.",
     related = []},
    {slug = "restrict-op", title = "Restriction", role = primary "Restrict",
     explanation = "Restrict restricts a class relation to a domain.",
     related = []},
    {slug = "subst-var-op", title = "Variable substitution", role = primary "SubstVar",
     explanation = "SubstVar takes three class arguments and returns a class.",
     related = []},
    {slug = "Pair", title = "Pair", role = defined "Pair" "def_dunaev_opair",
     explanation = "Pair agrees with DOPair on every pair of class arguments.", related = []}
  ]

  (* One sentence for each constant that has no row above. *)
  val constantExplanations = [
    ("True", "True is the proposition that every proposition follows from itself, so it has a proof."),
    ("False", "False is the empty proposition: a type with the one constructor false_intro and the eliminator false_elim."),
    ("false_intro", "false_intro f is the proof of False from a proof f of every proposition. It is the only constructor of False."),
    ("false_elim", "false_elim P e is the proof of P from a proof e of False. It computes: false_elim P (false_intro f) is f P."),
    ("Iff", "Iff A B is the proposition: (if A, then B) and (if B, then A)."),
    ("ConjList", "ConjList l is the conjunction of the propositions of the list l; the conjunction of the empty list is True."),
    ("DisjList", "DisjList l is the disjunction of the propositions of the list l; the disjunction of the empty list is False."),
    ("InPropList", "InPropList P l says that P is a member of the list l of propositions."),
    ("Kappa", "Kappa P is the class of the sets that satisfy P."),
    ("choice", "choice A is a class. The axiom axm_global_choice says that it is a member of A whenever A has a member."),
    ("Succ", "Succ a is the union of a and the singleton of a."),
    ("isHereditary", "isHereditary U says that every subclass of a member of U is a member of U."),
    ("isPowerful", "isPowerful U says that the power class of every member of U is a member of U."),
    ("isPairful", "isPairful U says that the unordered pair of two members of U is a member of U."),
    ("isTight", "isTight U says that a subclass B of U is not a member of U exactly when it is not smaller than U."),
    ("CardLess", "CardLess A B says that there is no class injection from B into A."),
    ("SameSize", "SameSize A B says that A has an injection into B and B has an injection into A."),
    ("SigmaModel", "SigmaModel F is the class of the Dunaev pairs (x,y) with x in the domain of F and y in F(x)."),
    ("PiGraph", "PiGraph F is the class of the functions f, as sets of Dunaev pairs, with domain Dom(F) and f(x) in F(x) for every x in Dom(F)."),
    ("RecOn", "RecOn G is the class of the pairs (b,y) derived by the rule: from a set function f on an ordinal b whose pairs are in RecOn G, the pair (b, G f). When G has bounds it is the function on the ordinals defined by transfinite recursion with the step G."),
    ("OrdIter", "OrdIter A S b is the value at b of the recursion that starts with A and applies the operation S of the index and the value: the union of A and of all S(c, OrdIter A S c) for c in b."),
    ("OrdSum", "OrdSum a b is the sum of the ordinals a and b: the successor operation iterated b times from a."),
    ("OrdProduct", "OrdProduct a b is the product of the ordinals a and b: the addition of a iterated b times from 0."),
    ("OrdPower", "OrdPower a b is the power of the ordinal a with exponent b, for a > 0: the multiplication by a iterated b times from 1."),
    ("RelCompose", "RelCompose R S is the composition of the relations R and S, first R, then S: the class of the pairs (x,z) such that for some y the pair (x,y) is in R and (y,z) is in S."),
    ("Equivalence", "Equivalence A R says that R is an equivalence relation on A: its pairs are pairs of members of A, and it is reflexive on A, symmetric and transitive."),
    ("EquivClass", "EquivClass R x is the class of the sets y such that the pair (x,y) is in R."),
    ("Quotient", "Quotient A R is the class of the sets EquivClass R x with x in A."),
    ("PartialOrder", "PartialOrder A R says that R is a partial order on A: its pairs are pairs of members of A, and it is reflexive on A, antisymmetric and transitive."),
    ("LinearOrder", "LinearOrder A R says that R is a partial order on A in which any two members of A are comparable."),
    ("StrictOrder", "StrictOrder A R says that R is a strict order on A: its pairs are pairs of members of A, and it is irreflexive and transitive."),
    ("WellOrder", "WellOrder A R says that R is a strict order on A, that two different members of A are always comparable, and that every subclass of A with a member has a member with no member of the subclass below it."),
    ("Times", "Times A B is the class of the Dunaev pairs (x,y) with x in A and y in B."),
    ("DisjointUnion", "DisjointUnion A B is the union of the pairs (0,x) with x in A and the pairs (1,y) with y in B."),
    ("Maps", "Maps A B is the class of the functions from A to B that are sets."),
    ("CardSum", "CardSum a b is the cardinality of the disjoint union of a and b."),
    ("CardProduct", "CardProduct a b is the cardinality of the class of the pairs of a member of a and a member of b."),
    ("CardPower", "CardPower a b is the cardinality of the class of the functions from b to a."),
    ("CardSucc", "CardSucc A is the class of the ordinals that have an injection into A. For a set A it is the least cardinal greater than the cardinality of A."),
    ("Aleph", "Aleph a is the infinite cardinal with index a: the next cardinal iterated a times from omega."),
    ("Unit", "Unit is the sum of the propositions True and False. By proof irrelevance Tt is its only element."),
    ("Tt", "Tt is the element of Unit given by the proof of True."),
    ("Empty", "Empty is the type of trees in which every node has a child. A well-founded tree of this kind does not exist."),
    ("EmptyElim", "EmptyElim gives an element of any type A from an element of Empty."),
    ("Bool", "Bool is the sum of two copies of Unit, so it has two elements."),
    ("NatToW", "NatToW maps a number of the primitive type Nat to the same number as a tree."),
    ("NatFromW", "NatFromW maps a number as a tree to the same number of the primitive type Nat."),
    ("ListToW", "ListToW A maps a list of the primitive type List A to the same list as a tree."),
    ("ListFromW", "ListFromW A maps a list as a tree to the same list of the primitive type List A."),
    ("TreeToW", "TreeToW A maps a tree of the primitive type Tree A to the same tree as an element of TreeW A."),
    ("TreeFromW", "TreeFromW A maps an element of TreeW A to the same tree of the primitive type Tree A.")]
  (* The trees of the W-type constants; DependentEval.strictWDefinitions derives a strict variant of
     each, named with strictWSuffix, and its sentence is derived the same way. *)
  val treeExplanations = [
    ("NatArity", "NatArity is the family of arities of the numbers as trees: the first label has no child, the second has one."),
    ("NatW", "NatW is the type of natural numbers as trees: zero has no child, a successor has one."),
    ("ZeroW", "ZeroW is the number zero, the tree without children."),
    ("SuccW", "SuccW n is the successor of n, the tree whose only child is n."),
    ("IsZeroW", "IsZeroW n is True if n is zero and False if n is a successor."),
    ("PredW", "PredW n is the predecessor of n. The predecessor of zero is zero."),
    ("ListArity", "ListArity is the family of arities of lists as trees: the label of the empty list has no child, a label from A has one."),
    ("ListW", "ListW A is the type of lists over A as trees: a nonempty list has its first element as label and its tail as child."),
    ("NilW", "NilW A is the empty list over A."),
    ("ConsW", "ConsW A h t is the list with first element h and tail t."),
    ("isNilW", "isNilW A l is True if the list l is empty and False otherwise."),
    ("HeadOrW", "HeadOrW A d l is the first element of l, or d if l is empty."),
    ("TailW", "TailW A l is the list l without its first element. The tail of the empty list is empty."),
    ("TreeArity", "TreeArity is the family of arities of binary trees: a label from A is a leaf without children, the other label has two children."),
    ("TreeW", "TreeW A is the type of binary trees with labels from A at the leaves."),
    ("LeafW", "LeafW A a is the tree that consists of one leaf with label a."),
    ("BranchW", "BranchW A l r is the tree with left subtree l and right subtree r."),
    ("isLeafW", "isLeafW A t is True if t is a leaf and False if t is a branch."),
    ("LabelOrW", "LabelOrW A d t is the label of t if t is a leaf, and d if t is a branch."),
    ("LeftW", "LeftW A t is the left subtree of a branch t. For a leaf t it is t."),
    ("RightW", "RightW A t is the right subtree of a branch t. For a leaf t it is t.")]
  fun explanationOf name =
    let
      fun find table n = Option.map #2 (List.find (fn (m, _) => m = n) table)
      val suffix = DependentEval.strictWSuffix
      val base = String.substring (name, 0, String.size name - Int.min (String.size suffix, String.size name))
    in
      case find (constantExplanations @ treeExplanations) name of
        SOME text => text
      | NONE => (case if base ^ suffix = name then find treeExplanations base else NONE of
                   SOME _ => name ^ " is " ^ base ^ " with arities that are small types, as " ^ nameMKTD2 ^ " requires."
                 | NONE => raise Fail ("mktd3_symbol_references.ML: no explanation for the constant " ^ name))
    end

  (* Former: a type former built into the pedestal (dependent_syntax.ML), not a context constant *)
  datatype kind = Constant | Postulate | Axiom | RecordedAxiom | Former
  type declaration = {name: string, number: string, statement: DependentSyntax.Term,
                      kind: kind, note: string, href: string, title: string, explanation: string,
                      definition: Pedestal.TheoremRecord option, related: (string * string) list}

  (* [WHY] The type formers of the
     pedestal are not declared in the context, so they are listed here once: name, signature (shown
     at universe level 0; each former exists at every level), and what introduces and eliminates
     its elements. The outline, the symbol index and the pages are generated from this list. *)
  local
    open DependentSyntax
    val T0 = Universe 0
    fun arrow (a, b) = Pi ("_", a, b)
    val family = Pi ("A", T0, arrow (arrow (Var "A", T0), T0))
  in
    val pedestalFormers : (string * Term * string) list = [
      (largeTypeWord, Universe 1,
       "The large types LargeType_0 : LargeType_1 : ...; modelled by external universes V_lambda_i above the classes; Prop is impredicative and lies in LargeType_0. \"Type\" alone is the sort of all types, not a type."),
      (smallTypeWord, SmallUniverse 1,
       "The small types SmallType_0 : SmallType_1 : ...; SmallType_n is modelled by the n-th Tarski universe U_n, a set. Nat, Prop and every proposition are small, and small types are closed under Pi, Sigma, Sum, List, Tree and W. A small type is accepted where a large sort is expected (U_n is a subset of V_kappa), never the other way (#8228)."),
      (* Prop and Class have a registry entry, which gives their page, title and explanation. *)
      ("Prop", T0, ""),
      ("Class", Universe 1, ""),
      ("Nat", T0,
       "The natural numbers, a pedestal base type; introduced by the numerals and succ, eliminated by nat_rec."),
      (setSortWord, T0,
       "The sort of sets, a pedestal base type; modelled by V_kappa. It is not small, and it differs from the predicate Set on classes (def_is_set)."),
      ("Pi", family,
       "Dependent functions Pi (x : A) B; introduced by lambda, eliminated by application."),
      ("Sigma", family,
       "Dependent pairs Sigma (x : A) B; introduced by (a, b), eliminated by fst and snd."),
      ("Id", Pi ("A", T0, arrow (Var "A", arrow (Var "A", TProp))),
       "The identity proposition Id_A(x, y); introduced by refl, eliminated by transport into propositions."),
      ("Sum", arrow (T0, arrow (T0, T0)),
       "Sum A B; introduced by inl and inr, eliminated by sumrec."),
      ("List", arrow (T0, T0),
       "Finite lists; introduced by nil and cons, eliminated by listrec. The library also defines ListW from W."),
      ("Tree", arrow (T0, T0),
       "Binary trees with labelled leaves; introduced by leaf and branch, eliminated by treerec. The library also defines TreeW from W."),
      ("W", family,
       "Well-founded trees W (x : A) B x (#8226); introduced by sup, eliminated by wrec. Unit, Empty, Bool, NatW, ListW and TreeW are defined from it.")
    ]
  end

  (* [WHY] Each system has its own complete record pages. Every record has
     a page under MKTD3/ (obt/site/mktd3_pages.ML); a record of MKTD2 (mktd2_classification.ML,
     #8231) also has one under MKTD2/ (MKTD2_html_generator.ML, which sets strictPages, so its
     links to MKTD2 records stay in MKTD2/). tools/publish_pages.py routes the logical names.
     Every link to a record goes through here. *)
  val strictPages = ref false
  fun recordSystem name =
    if !strictPages andalso MKTD2Classification.declarationInMKTD2 name then "mktd2" else "mktd3"
  fun recordPage name = recordSystem name ^ "_record_" ^ name ^ ".html"
  fun postulatePage name = recordSystem name ^ "_postulate_" ^ name ^ ".html"
  fun proofPage name = recordSystem name ^ "_proof_" ^ name ^ ".html"
  fun symbolPage slug = "mktd3_symbol_" ^ slug ^ ".html"

  fun requireUnique label keys =
    let fun check seen [] = ()
          | check seen (key :: rest) =
              if List.exists (fn other => other = key) seen then raise Fail (label ^ key)
              else check (key :: seen) rest
    in check [] keys end

  fun build (references: reference list) =
    let
      val records = Pedestal.allTheorems
      val context = Pedestal.globalTheoremContext
      fun record name = List.find (fn th => #name th = name) records
      fun requireConstant slug name =
        if List.exists (fn (n, _, _) => n = name) pedestalFormers orelse
           (List.exists (fn (n, _) => n = name) context andalso Pedestal.postulateClass name = NONE)
        then () else raise Fail (slug ^ ": unknown pedestal constant " ^ name)
      fun validate ({slug, role, related, ...}: reference) =
        (case role of Primary {name, ...} => requireConstant slug name
                    | NotationFor name => requireConstant slug name
                    | Standalone => ();
         List.app (fn (id, _) => if Option.isSome (record id) then ()
                         else raise Fail (slug ^ ": unknown related record " ^ id)) related)
      val _ = List.app validate references
      val primaries = List.mapPartial (fn r => case #role r of
        Primary {name, definition} => SOME (name, (r, definition)) | _ => NONE) references
      val _ = requireUnique "Duplicate primary symbol: " (map #1 primaries)

      fun checkedDefinition name id =
        case record id of
          SOME th => if Pedestal.proofKind th = Pedestal.Definitional andalso
                        (case Pedestal.verifyTheorem th of Pedestal.Verified _ => true | _ => false)
                     then th else raise Fail (name ^ ": expected checked definition " ^ id)
        | NONE => raise Fail (name ^ ": unknown definition " ^ id)

      fun resolve (index, (name, ty)) : declaration =
        let
          val (kind, note) = case Pedestal.postulateClass name of
              NONE => (Constant, "")
            | SOME "class-theory axiom" =>
                (case record name of
                     NONE => (Axiom, "class-theory axiom")
                   | SOME th => if Pedestal.proofKind th = Pedestal.Axiomatic
                       then (RecordedAxiom, "class-theory axiom") else raise Fail ("Conflicting axiom record " ^ name))
            | SOME cls => (Postulate, if cls = "theorem" then ("theorem assumed in " ^ nameMKTD3) else cls)
          val (stem, title, explanation, definition, related) =
            case List.find (fn (n, _) => n = name) primaries of
                SOME (_, (r, id)) => (#slug r, #title r, #explanation r, Option.map (checkedDefinition name) id, #related r)
              | NONE => (name, name, if kind = Constant then explanationOf name else note, NONE, [])
          val href = case kind of Constant => symbolPage stem
                                | Postulate => postulatePage name
                                | _ => recordPage name
        in {name = name, number = "P." ^ Int.toString (index + 1), statement = ty,
            kind = kind, note = note, href = href, title = title, explanation = explanation,
            definition = definition, related = related} end
      val formers = ListPair.map (fn (i, (name, ty, expl)) =>
            let val (stem, title, explanation, related) =
                  case List.find (fn (n, _) => n = name) primaries of
                      SOME (_, (r, _)) => (#slug r, #title r, #explanation r, #related r)
                    | NONE => (name, name, expl, [])
            in {name = name, number = "K." ^ Int.toString (i + 1), statement = ty, kind = Former,
                note = "pedestal type former, shown at level 0", href = symbolPage stem, title = title,
                explanation = explanation, definition = NONE, related = related} : declaration end)
          (List.tabulate (length pedestalFormers, fn i => i), pedestalFormers)
      val declarations = formers @ ListPair.map resolve (List.tabulate (length context, fn i => i), context)
      val declarationPages = List.filter (fn d => #kind d <> RecordedAxiom) declarations
      val symbols = List.filter (fn d => #kind d = Constant orelse #kind d = Former) declarations
      val notation = List.mapPartial (fn r =>
        let fun entry target = SOME {href = symbolPage (#slug r), title = #title r,
              explanation = #explanation r, target = target, related = #related r}
        in case #role r of Primary _ => NONE | Standalone => entry NONE
                         | NotationFor name => entry (SOME name) end) references
      val shared = List.mapPartial (fn (slug, _, sys) =>
        if sys = InNeither orelse slug = "mktd3-application.html" then
          SOME (OS.Path.base slug) else NONE) symbol_roles
      val _ = requireUnique "Duplicate page destination: "
        (symbolPage "index" :: map symbolPage shared @ map #href declarationPages @
         map #href notation @ map (recordPage o #name) records)
    in {declarations = declarations, declarationPages = declarationPages, symbols = symbols,
        notation = notation, shared = shared, records = records} end

  val index = build registry
  fun lookup name = List.find (fn d => #name d = name) (#declarations index)
  (* [WHY] An axiom or postulate has a page in each system that contains it (#8233), so its
     address depends on the pages being written (strictPages). It is computed when the link is
     written: frozen in the index, every MKTD2 page linked these to MKTD3/ (2026-12-10). *)
  fun declarationHref (d : declaration) =
    case #kind d of
      RecordedAxiom => recordPage (#name d)
    | Axiom => recordPage (#name d)
    | Postulate => postulatePage (#name d)
    | _ => #href d
  fun declarationPage name = case lookup name of SOME d => declarationHref d
    | NONE => raise Fail (("Unknown " ^ nameMKTD3 ^ " declaration ") ^ name)
end;
