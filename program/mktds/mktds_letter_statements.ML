(* program/mktds/mktds_letter_statements.ML: if PA proves the four statements about the letter, then PA has, for each formula of a complete extension
   that is put for the letter, a proof of the statements about it; four templates give these proofs. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   Two names take turns: F.q_, which none of the four formulas contains apart from its own argument, and a parameter q above the four proofs. *)
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_proofs.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_absence.ML";
use "mktds/mktds_letter_proofs.ML";
structure MKTDSLetterStatements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSInvariantStatements MKTDSLetterTemplates
         MKTDSLetterImages MKTDSLetterSymbols MKTDSLetterAbsence MKTDSLetterProofs
    val [p, q, x] = List.map element [hp, hq, hm]
    val trees = MKTDSArithmeticNumbers.trees
    val shown = Fr.given_consistency
  in
    val turn_name = F.q_

    (* ---- the images of the statements, for the two names p and q ----
       [WHY] The argument p stands for the name of the statement, since only p and q are renamed. *)
    val image_of_start = image_is [] (invariant_starts p)
    val image_of_kept = image_is [] (invariant_is_kept p letter)
    (* here p is a name that the statement does not contain; it is the same as q in the use *)
    val image_of_goes_up = move (fn w => eq (image (invariant_goes_up turn_name letter)) (symbol "invariant_goes_up" [w, right_side (image_of_letter_itself ())]))
          (sym (point_of_tree_term [] turn_name)) (image_is [] (invariant_goes_up turn_name letter))
    val hr = R.closed_variable
    val r = element hr
    val no_proof = oneg (MKTDSExtensionOpenFormulas.code_proof_of r)                       (* the formula that says: z_ is no proof of r *)
    val no_proof_tree = tree_is [closed_tree hr] no_proof
    val image_of_end =
      let val d = R.definition (invariant_ends r letter)
          val own = own_image_is ([closed_tree hr], [allInE image_of_closed hr]) no_proof
          val th = trans (cong image d) (image_is [no_proof_tree] (definiens d))
          fun at w v = if v = image no_proof then w else case v of Node (f, xs, us) => Node (f, xs, List.map (at w) us) | _ => v
      in move (fn w => eq (left_side th) (at w (right_side th))) own th end

    (* ---- p0 and q0 replaced ----
       all in th that is supposed about p0 and q0 is proved for the names of |- p in names and |- q in names; apart_: |- not q = y for names y *)
    fun apart_from hq = parts (length F.all_names) (allInE R.parameters_are_apart hq)                        (* hq: |- q in parameters *)
    fun settled apart_ (hp', hq') th =
      let
        fun occurs_in v u = u = v orelse (case u of Node (_, _, us) => List.exists (occurs_in v) us | _ => false)
        val (p', q') = (element hp', element hq')
        fun given_ c = List.find (fn h => concl h = c) apart_
        fun differ (u, v) = case (given_ (neg (eq u v)), given_ (neg (eq v u))) of
            (SOME h, _) => h
          | (_, SOME h) => let val e = assume (eq u v) in notI (concl e) (notE h (sym e)) end
          | _ => F.apart u v
        fun prove c = if c = concl hp' then hp' else if c = concl hq' then hq' else case c of
            Node ("Not", _, [Node ("Eq", _, [u, v])]) => differ (u, v)
          | Node ("Eq", _, [u, _]) => refl u
          | _ => raise MKTDS "settled"
        val hs = List.filter (fn c => occurs_in p c orelse occurs_in q c) (hyps th)
        val th = alls [p', q'] (allI (V "p0") (allI (V "q0") (impIs hs th)))
        fun go 0 th = th | go n th = go (n - 1) (impE th (prove (case concl th of Node (_, _, [c, _]) => c | _ => raise MKTDS "settled")))
      in go (length hs) th end

    (* ---- the proofs ----
       |- all q in parameters. all u in trees. if u is below q and proves c in PA, a template gives in each complete extension h, for each formula m'
       that is put for the letter, a proof of c'. e: |- image c = c'; names_of gives |- p in names and |- q in names from |- q in parameters *)
    val (h', m', u, z) = (V "h", V "m'", V "u", V "z")
    fun gives c' template_ = all h' (all m' (imps [concl h_complete, letter_formula (Var m')]
          (judgement ("says_proof", [sy "filled_template" [vh_, template_, Var m'], put (Var m') c']))))
    and put m c' = replace x m c'
    and replace v w u = if u = v then w else case u of Node (f, xs, us) => Node (f, xs, List.map (replace v w) us) | _ => u
    fun statement_has_templates names_of e =
      let
        val c = case left_side e of Node ("letter_image", _, [_, _, _, c]) => c | _ => raise MKTDS "statement_has_templates"
        val hq' = assume (mem (Var (V "q")) Fr.parameters)
        val tu = assume (mem (Var u) trees)
        val (b, pr) = (assume (below_q (Var u)), assume (proof (Var u) c A.pa))
        val th = impEs (allE c (allInE (allInE (allInE proofs_have_templates hq) hp) tu)) [b, pr]
        val c' = right_side e
        val th = members (andE2 th, fn (hz, h) =>
          let val th = move (fn w => judgement ("says_proof", [sy "filled_template" [vh_, element hz, x], w])) e (used_template h)
              val th = allI h' (allI m' (allE (Var m') (allI (V "x0") (impIs [concl h_complete, concl h_letter] (shown th)))))
          in exInI z (gives c' (Var z)) hz th end)
      in allInI (V "q") Fr.parameters (allInI u trees (settled (apart_from hq') (names_of hq') (impIs [concl b, concl pr] th))) end
    fun name_at hq' = allInE Fr.parameters_are_names hq'
    fun in_turn hq' = (F.name_of turn_name, name_at hq')
    fun at_parameter hq' = (name_at hq', name_at hq')
    val start_has_templates = statement_has_templates in_turn image_of_start
    val kept_has_templates = statement_has_templates in_turn image_of_kept
    val goes_up_has_templates = statement_has_templates at_parameter image_of_goes_up
    val end_has_templates = allInI (V "r") E.closed_terms (statement_has_templates at_parameter image_of_end)
    (* one parameter is above the four proofs *)
    val statements_have_templates =
      let
        val statements = [invariant_starts turn_name, invariant_goes_up turn_name letter, invariant_is_kept turn_name letter, invariant_ends r letter]
        val theorems = [start_has_templates, goes_up_has_templates, kept_has_templates, allInE end_has_templates hr]
        val us = List.map (fn i => V ("u" ^ Int.toString i)) [1, 2, 3, 4]
        val [u1, u2, u3, u4] = List.map Var us
        val whole = by_mp u1 (by_mp u2 (by_mp u3 u4))
        val all_below =                                      (* what is below q0 as a whole is below it in its parts *)
          let val ts = List.map (fn u => assume (mem (Var u) trees)) us
              val b = assume (below_q whole)
              val bs = below_parts ["by_mp"] ts b
              val th = impI (concl b) (andIs (List.map (fn t => below_of bs (element t)) ts))
          in allI (V "q0") (List.foldr (fn (u, th) => allInI u trees th) th us) end
        val given_ = List.map (fn c => assume (proves A.pa c)) statements
        val found = List.map (fn (c, h) => impE (allInE MKTDSTreeProofs.trees_have_tree_proofs (tree_is [closed_tree hr] c)) h) (ListPair.zip (statements, given_))
        fun with_proofs done [] use = use (List.rev done)
          | with_proofs done (th :: ths) use = members (th, fn hu => with_proofs (hu :: done) ths use)
        val th = with_proofs [] found (fn hs =>
          let val ts = List.map #1 hs
              val [t1, t2, t3, t4] = List.map element ts
              val all_ = by_mp t1 (by_mp t2 (by_mp t3 t4))
          in members (allInE Fr.some_parameter_above (tree_is ts all_), fn (hq', b) =>
            let val bs = parts 4 (impE (List.foldl (fn (t, th) => allInE th t) (allE (element hq') all_below) ts) b)
                val ths = List.map (fn (th, (b, (hu, pr))) => impEs (allInE (allInE th hq') hu) [b, pr]) (ListPair.zip (theorems, ListPair.zip (bs, hs)))
                val th = andIs ths
                fun back w = replace (element hq') (Var (V "q")) w
            in exInI (V "q") (back (concl th)) hq' th end) end)
      in allInI (V "r") E.closed_terms (shown (impIs (List.map concl given_) th)) end
  end
end;
