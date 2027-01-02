(* program/shared/html/class_abbreviations.ML: what the abbreviations of the pedestals of NBGT and BASE say, for the comments of their
   outlines. Loaded by both page generators. [WHY] The two systems define the same notions under the same names, and the sentences are
   for readers only, so they stand here once; the definitions themselves stand in each pedestal. *)
structure ClassAbbreviations =
struct
  val meanings : (string * string) list =
    [("singleton", "the class whose only member is x, if x is a set"),
     ("pair", "the ordered pair of Kuratowski"),
     ("empty_class", "the class without members"),
     ("universal_class", "the class of all sets"),
     ("upair", "the class of the sets among a and b"),
     ("union", "the class of the members of the members of a"),
     ("power", "the class of the sets that are subclasses of a"),
     ("image", "the values of f at the members of a"),
     ("successor", "x with x itself as one more member"),
     ("omega", "the least inductive class; its members are the natural numbers"),
     ("isSet", "a set is a class that is a member of some class"),
     ("Subclass", "every member of a is a member of b"),
     ("isEmpty", "a has no members"),
     ("isSingleValued", "f relates each set to at most one set, so f is a function"),
     ("isIndClass", "a has the empty class as a member, and with each member its successor"),
     ("isOneToOne", "g relates at most one set to each set"),
     ("Injects", "some function maps a one-to-one into b"),
     ("isTransClass", "every member of u is a subclass of u"),
     ("isHereditary", "u has with each member all subclasses of it"),
     ("isPowerful", "u has with each member its power class"),
     ("isPairful", "u has with any two members their unordered pair"),
     ("isTight", "a subclass of u is a member of u if and only if u cannot be mapped one-to-one into it"),
     ("isClassUniverse", "u has omega as a member and is closed under the constructions of sets"),
     ("isUniverse", "a universe that is a set")]
end;
