(* program/site/NBGT_html_generator.ML: the one page of NBGT, NBGT/index.html. The language, the
   abbreviations, the rules, the axioms and the theorems are printed from program/nbgt/; each rule is
   shown by running it. Needs no MKTD kernel. Published by tools/publish_pages.py (owner NBGT).
   FROZEN with NBGT: see program/nbgt/nbgt_kernel.ML.dev.md.
   Run through site/export_NBGT.ML: bash tools/export_site.sh --only NBGT *)

use "libs/000_use_all_libs.ML";
use "site/html_common.ML";
use "nbgt/nbgt_kernel.ML";
use "nbgt/nbgt_theorems.ML";
use "nbgt/nbgt_print.ML";

local
  open NBGTLanguage
  val shown = htCode o html_escape
  val formula = shown o NBGTPrint.formula
  val theorem = shown o NBGTPrint.theorem
  fun row cells = htTr (String.concat (List.map htTd cells)) ^ "\n"
  fun table heads rows =
    htDivA (htClass "table-container")
      (htTable (htThead (htTr (String.concat (List.map htTh heads))) ^ "\n" ^
                htTbody (String.concat (List.map row rows)))) ^ "\n"
  fun section title body = htSectionA (htClass "entries-section") (htH2 title ^ "\n" ^ body) ^ "\n"

  (* the rules, each applied to small premises *)
  val (p, q, r) = (mem "a" "b", mem "b" "c", mem "a" "c")
  val from = NBGTKernel.assume
  val contradiction = NBGTKernel.impE (from (neg p)) (from p)
  fun rule name text premises result =
    [shown name, text, String.concatWith htBr (List.map theorem premises), theorem result]
  val rules =
    let open NBGTKernel in
      [rule "assume" "a formula follows from itself" [] (assume p),
       rule "impI" "discharge a hypothesis" [from p] (impI p (from p)),
       rule "impE" "modus ponens" [from (Imp (p, q)), from p] (impE (from (Imp (p, q))) (from p)),
       rule "raa" "classical contradiction: discharge the negation of the new conclusion"
         [contradiction] (raa p contradiction),
       rule "allI" "generalise a variable that is not free in a hypothesis"
         [refl "a"] (allI "a" (refl "a")),
       rule "allE" "put a variable in place of the bound one"
         [from (all "x" (mem "x" "b"))] (allE "c" (from (all "x" (mem "x" "b")))),
       rule "refl" "reflexivity of equality" [] (refl "a"),
       rule "subst" "replace a variable by an equal one"
         [from (eq "a" "b"), from r] (subst "x" (mem "x" "c") (from (eq "a" "b")) (from r)),
       rule "axiom" "a member of the list of axioms, by name"
         [] (axiom "extensionality")]
    end

  val primitives =
    [[formula Bot, "falsity"], [formula (mem "a" "b"), "membership, the only predicate"],
     [formula (eq "a" "b"), "equality"], [formula (Imp (p, q)), "implication"],
     [formula (all "x" (mem "x" "a")), "for all classes"]]

  val status =
    htP (nameNBGT ^ " is a minimalistic proof checker for von Neumann-Bernays-G&ouml;del class theory " ^
         "in its finite axiomatisation, with the axiom of Tarski. It is " ^ htStrong "frozen" ^
         ": it is not developed further unless the operator explicitly allows it.") ^
    htP ("It is predicative: there is no axiom schema, and class existence follows only from the axioms " ^
         "below, so it does not have the full class comprehension of Morse-Kelley. No equivalence with " ^
         String.concatWith ", " (List.filter (fn s => s <> nameNBGT) all_systems) ^ " is claimed.")
  val language =
    htP ("Classical first-order logic with equality over one sort, classes. The only terms are variables. " ^
         "The other connectives and the existential quantifier are classical abbreviations.") ^
    table ["Primitive formula", "Meaning"] primitives
  val definitions =
    htP "Each name stands for the formula on the right; it is not a symbol of the language." ^
    table ["Abbreviation", "Formula"] (List.map (fn (a, b) => [shown a, shown b]) NBGTPrint.definitions)
  val rule_table =
    htP "The functions that make theorems. Each is shown on an example that the kernel has just checked." ^
    table ["Rule", "Meaning", "Premises", "Result"] rules
  val axiom_table =
    htP ("Source: the finite axiomatisation of G&ouml;del and Bernays as presented in " ^
         htAA [htAttr "href" "https://en.wikipedia.org/wiki/Von_Neumann%E2%80%93Bernays%E2%80%93G%C3%B6del_set_theory"]
           "Wikipedia" ^ ", with Kuratowski pairs, global choice and the axiom of Tarski. The choices made are listed in " ^
         htCode "program/nbgt/nbgt_kernel.ML.dev.md" ^ ".") ^
    table ["Axiom", "Statement"] (List.map (fn (n, a) => [shown n, formula a]) axioms)
  val theorem_table =
    table ["Theorem", "Statement"] (List.map (fn (n, th) => [shown n, theorem th]) NBGTTheorems.theorems)

  val nav = ("../index.html", "Obelisk Portal") :: other_systems_nav nameNBGT
  val page =
    htComment " AUTO-GENERATED FILE. Generator: set_theory_prover/program/site/NBGT_html_generator.ML " ^ "\n" ^
    htDoctype ^ "\n" ^
    htHtmlA [htAttr "lang" "en"]
      (htHead (htMetaA [htAttr "charset" "UTF-8"] ^
               htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1"] ^
               htTitle nameNBGT ^ pages_css_link "") ^ "\n" ^
       htBody
         (htHeader (htDivA (htClass "header-inner")
            (htDivA (htClass "page-provenance")
               ("Generated by " ^ htCode "set_theory_prover/program/site/NBGT_html_generator.ML" ^ " from " ^
                htCode "nbgt/nbgt_kernel.ML" ^ ". " ^ build_stamp_html "" ^ " &bull; " ^
                htAA [htAttr "href" "glossary.html"] "Glossary") ^
             htNavA (htClass "nav-bar")
               (String.concatWith "\n" (List.map (fn (href, label) =>
                  htAA [htAttr "class" "nav-link", htAttr "href" href] label) nav)) ^
             htH1 nameNBGT ^
             htPA (htClass "subtitle") "NBG class theory with the axiom of Tarski")) ^ "\n" ^
          htMain (section "Status" status ^ section "Language" language ^
                  section "Abbreviations" definitions ^ section "Rules" rule_table ^
                  section "Axioms" axiom_table ^ section "Theorems" theorem_table))) ^ "\n"
  val stage = page_export_stage ()
in
  val _ = write_file (stage ^ "/" ^ system_index_page nameNBGT) page
  val _ = publish_pages nameNBGT stage
end;
