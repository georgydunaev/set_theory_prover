(* Names of variables that are written like LaTeX (program/shared/libs/display_name.ML, #8606): what is a name, how it is
   shown, what is refused, and that the ASCII parser and its printer keep it. Run by tests/test_display_names.py. *)
local
  val failures = ref 0
  fun check name good = if good then () else (failures := !failures + 1; print ("display_names FAILED: " ^ name ^ "\n"))
  fun same name (a, b) = check (name ^ ": " ^ a ^ " and not " ^ b) (a = b)
  fun has part s = String.isSubstring part s

  (* ---- what is shown ---- *)
  fun sub s = "[" ^ s ^ "]"     (* for the element of the page *)
  val html = DisplayName.html {old = (fn s => s), subscript = sub}
  val latex = DisplayName.latex (fn s => "old " ^ s)
  val names = [("\\Gamma", g_greek_cap_gamma, g_greek_cap_gamma), ("\\Gamma_1", g_greek_cap_gamma ^ "_1", g_greek_cap_gamma ^ sub "1"),
               ("\\omega_x", g_greek_small_omega ^ "_x", g_greek_small_omega ^ sub "x"),
               ("\\beta_{12}", g_greek_small_beta ^ "_{12}", g_greek_small_beta ^ sub "12"),
               ("A_{ij}", "A_{ij}", "A" ^ sub "ij"), ("A_{1}", "A_{1}", "A" ^ sub "1"), ("t_{prog}", "t_{prog}", "t" ^ sub "prog")]
  val _ = List.app (fn (name, plain, page) =>
            (check (name ^ " is new") (DisplayName.is_new name andalso DisplayName.may_occur name);
             same "plain" (DisplayName.plain name, plain); same "html" (html name, page); same "latex" (latex name, name ^ " "))) names
  (* old names stay as they are, with their underscores, digits and Unicode letters *)
  val old = ["x", "u_0", "w_y", "t_1", "A_t", "mu_A", "c_h", "x'", "Gamma", "12", salpha, "_", ""]
  val _ = List.app (fn name =>
            (check (name ^ " is old") (not (DisplayName.is_new name) andalso not (DisplayName.may_occur name));
             same "old" (DisplayName.check name, name); same "plain" (DisplayName.plain name, name);
             same "html" (html name, name); same "latex" (latex name, "old " ^ name))) old

  (* ---- what is refused ---- *)
  fun refused bad = (ignore (DisplayName.check bad); NONE) handle DisplayName.Malformed why => SOME why
  val _ = List.app (fn (bad, why) => check (bad ^ " is refused") (case refused bad of SOME m => has why m | NONE => false))
    [("\\gama", "Greek letter"), ("\\", "Greek letter"), ("\\Gamma1", "only a subscript"), ("\\Gamma'", "only a subscript"),
     ("\\Gamma_", "a subscript is"), ("\\Gamma_{}", "a subscript is"), ("\\Gamma_{a_b}", "a subscript is"),
     ("\\Gamma_12", "in braces, _{12}"), ("\\Gamma_{1}", "without braces, _1"), ("\\omega", "a sign of the notation"),
     ("A_{}", "a subscript is"), ("A_{i,j}", "a subscript is"), ("AB_{ij}", "follows one letter"), ("A_{ij}b", "a subscript is"),
     ("A_{ij}_1", "a subscript is"), ("A\\beta", "follows one letter")]

  (* ---- the ASCII parser ---- *)
  open AnsiiParser
  fun fails text why = check (text ^ " is refused by the parser")
        ((ignore (parseTruthExpression text); false) handle AnsiiParseError m => has why m)
  val _ = fails "\\gama in b" "Greek letter"
  val _ = fails "A_{i in b" "not closed"
  val _ = fails "\\Gamma_12 in b" "in braces"
  val _ = fails "x \\ y" "Greek letter"
  val (vG, vA, vt) = (zero_name "\\Gamma_1", zero_name "A_{ij}", zero_name "t_{prog}")
  val text = "forall \\Gamma_1, \\Gamma_1 in A_{ij} /\\ {t_{prog} | t_{prog} = \\Gamma_1}=A_{ij} \\/ \\beta in \\Gamma"
  val formula = Fora (TyVariable_id (vG, TClass)) (Disj [Conj [In (EVar vG) (EVar vA),
        Eq (EInject (HC (CpKappa (ClassBound vt (Eq (EVar vt) (EVar vG)))))) (EVar vA)], In (EVar (zero_name "\\beta")) (EVar (zero_name "\\Gamma"))])
  val _ = check "the parser reads the names" (parseTruthExpression text = formula)
  val _ = check ("printed and read: " ^ printAnsiiTruth formula) (parseTruthExpression (printAnsiiTruth formula) = formula)
in
val () = if !failures = 0 then print "display_names: OK\n" else ()
end;
