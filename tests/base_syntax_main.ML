(* tests/base_syntax_main.ML: base/base_syntax.ML and base/base_print.ML as a program from text to text, for tests/test_sml_to_obt.py. The input
   holds texts like base/theories/basic.base with a $ between two of them. For each the axioms and theorems are printed as formulas of the
   pedestal, with the abbreviations folded back and without, or the message of the refusal. The definitions of all texts are kept. *)
structure BaseSyntaxMain =
struct
  local open BaseLanguage BaseSyntax in
    fun code_term t =
      case t of
        Bound i => Int.toString i | Free x => x | App (f, ts) => "(" ^ String.concatWith " " (f :: List.map code_term ts) ^ ")" | Abs p => "{" ^ code p ^ "}"
    and code p =
      case p of
        Bot => "Bot" | In (s, t) => "(in " ^ code_term s ^ " " ^ code_term t ^ ")" | Eq (s, t) => "(= " ^ code_term s ^ " " ^ code_term t ^ ")"
      | Imp (p, q) => "(> " ^ code p ^ " " ^ code q ^ ")" | All p => "(all " ^ code p ^ ")"
      | Meta (m, ts) => "(meta " ^ String.concatWith " " (m :: List.map code_term ts) ^ ")"
    fun shown (c, p) = let val q = statement (c, p) in c ^ " : " ^ BasePrint.formula q ^ "\n  " ^ code q ^ "\n" end
    fun one d =
      case d of
        Use f => "use " ^ f ^ "\n"
      | Axiom t => "axiom " ^ shown t
      | Define (f, ps, t) => (BaseLibrary.define_term f ps t; "define " ^ f ^ " " ^ ps ^ "\n")
      | Predicate (P, ps, p) => (BaseLibrary.define_pred P ps p; "predicate " ^ P ^ " " ^ ps ^ "\n")
      | Theorem (c, p, _) => "theorem " ^ shown (c, p)
      | Lemma (c, p, _) => "lemma " ^ shown (c, p)
    fun outcome text =
      String.concat (List.map (fn (n, d) => n ^ " " ^ one d) (read text))
      handle BaseLanguage.BASE m => "refused: " ^ m ^ "\n" | BaseHilbert.HILBERT m => "no formula: " ^ m ^ "\n" | _ => "another exception\n"
  end
  fun main input = String.concatWith "----\n" (List.map outcome (String.fields (fn c => c = #"$") input))
end;
