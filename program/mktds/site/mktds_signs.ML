(* program/mktds/site/mktds_signs.ML: where the signs, letters and words of a statement of MKTDS lead, for the outline of the system
   (MKTDS_html_generator.ML) and for that of its library Selector proofs (library_rows.ML).
   Load after shared/html/minimal_system_pages.ML. *)

structure MKTDSSigns =
struct
  local
    structure M = MarkedSigns
    fun glossary entry = M.Page ("glossary/mktds.html#" ^ entry)
    val metavariable = glossary "metavariable"
    fun member xs x = List.exists (fn y => y = x) xs
  in
    (* The letters of the schemes. Upper case letters that are no formula stand for class terms. *)
    fun letter w =
      if member ["P", "Q", "R"] w then SOME (metavariable, "metavariable for a formula")
      else if member ["A", "B", "C", "F", "S", "T", "U", "X"] w then SOME (metavariable, "metavariable for a class term")
      else if w = "H" then SOME (metavariable, "metavariable for a list of assumptions")
      else if member ["x", "y"] w then SOME (metavariable, "metavariable for a variable")
      else NONE
    val condition = glossary "side-condition"
    val phrases =
      [("is not free in", M.Entry "NotFree", "side condition"), ("are not free in", M.Entry "NotFree", "side condition"),
       ("is free for", M.Entry "FreeFor", "side condition"), ("are free for", M.Entry "FreeFor", "side condition"),
       ("are different variables", M.Entry "Distinct", "side condition"),
       ("side condition C", condition, ""), ("side conditions", condition, ""), ("C holds", condition, ""), ("without C", condition, ""),
       ("tarski", M.Entry "tarski", ""), ("theorem scheme", glossary "theorem-scheme", ""), ("set", M.Entry "isSet", "that is a set")]
    val words = SignLinks.words {phrases = phrases, letters = letter, quoted = (glossary "code-of-a-name", "a list of bits"),
                                 substitution = (glossary "substitution", "substitution")}
    (* names: the entry of a function symbol or predicate symbol; constants: the names that stand without arguments *)
    fun link {names, constants} =
      let val {signs, quantifiers, exists} = SignLinks.class_signs {connective = M.Entry, forall_in = "forall_in", forall_sets = "forall_sets", exists_in = "exists_in"}
      in words o SignLinks.link
           {signs = signs, quantifiers = quantifiers, exists = exists, names = names, constants = constants,
            brackets = {class = "class_term", pair = "upair", single = "singleton", image = "image"}}
      end
  end
end;
