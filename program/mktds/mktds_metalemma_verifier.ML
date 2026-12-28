(* program/mktds/mktds_metalemma_verifier.ML: a coded theory proves every side condition that holds. Load after mktds_arithmetic.ML
   and mktds_truth_classes.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A quotation of a name or code c is a closed term that denotes c, coded as the pedestal codes it. The relations name_quotations and
   quotations hold the pairs (quotation, c). The theorems say, for all names and codes: if NotFreeIn(x, c) holds, a coded theory
   that proves the few formulas of code_rules proves the formula "NotFreeIn(x, c)" about the quotations; FreeForIn likewise. *)
structure MKTDSMetalemmaVerifier =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure T = MKTDSTruthClasses
    val [p, q, t, w] = List.map V ["p", "q", "t", "w"]
    val [vp, vq, vt, vw] = List.map Var [p, q, t, w]
    fun swap p z e th = impE (replace z p e) th
    fun move f e th = let val z = fresh () in swap (f (Var z)) z e th end        (* f s, s = t: f t *)
    fun prove xs hs th = allIs xs (impIs hs th)
    fun bit0 a = sy "bit0" [a]
    fun bit1 a = sy "bit1" [a]
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun free_for t x c = sy "FreeForIn" [t, x, c]
    fun code_const a = sy "code_const" [a]
  in
    (* ---- the signs ----
       [WHY] The name of a symbol has 8 bits for each letter. A letter is a function on names, so that no definition is long. *)
    local
      fun letter_name c =
        if Char.isUpper c then "capital_" ^ str (Char.toLower c) else if Char.isDigit c then "digit_" ^ str c
        else if c = #"_" then "letter_underscore" else "letter_" ^ str c
      fun bits c = List.tabulate (8, fn i => Word.andb (Word.>> (Word.fromInt (Char.ord c), Word.fromInt (7 - i)), 0w1) = 0w1)
      val known : char list ref = ref []
      fun letter (c, t) =
        (if List.exists (fn d => d = c) (!known) then ()
         else (known := c :: !known;
               define_term (letter_name c, ["a"], List.foldr (fn (b, t) => if b then bit1 t else bit0 t) va (bits c)));
         sy (letter_name c) [t])
    in
      fun sign_of s = code_const (List.foldr letter zero (String.explode s))
      fun letters () = List.map letter_name (!known)
    end
    val quoted = [("empty_class", 0), ("bit0", 1), ("bit1", 1), ("code_var", 1), ("code_const", 1), ("code_app", 2), ("code_bind", 2),
                  ("NotFreeIn", 2), ("FreeForIn", 3)]
    fun quoted_name s = "quoted_" ^ s
    (* quoted_s(a, b) is the code of s(t, u), where a and b are the codes of t and u *)
    val () = List.app (fn (s, n) =>
      let val args = List.take (["a", "b", "c"], n)
      in define_term (quoted_name s, args, List.foldl (fn (x, f) => code_app f (Var (V x))) (sign_of s) args) end) quoted
    val quotation_symbols = List.map (quoted_name o #1) quoted @ letters ()
    val () = constructors := !constructors @ quotation_symbols
    fun quote s es = sy (quoted_name s) es
    val quoted_zero = quote "empty_class" []

    (* ---- the quotations ---- *)
    val name_quotations = sy "name_quotations" []
    val quotations = sy "quotations" []
    val codes = sy "codes" []
    fun is_name s x = mem (pair s x) name_quotations
    fun is_code t c = mem (pair t c) quotations
    fun inr t = mem t vr
    fun least closed = class x (all r (imp (sy closed [vr]) (mem vx vr)))
    local
      fun one_name (s, f) = all_sets [t, x] (imp (is_name vt vx) (inr (pair (quote s [vt]) (f vx))))
      fun bit (s, f) = all_sets [t, x] (imp (inr (pair vt vx)) (inr (pair (quote s [vt]) (f vx))))
    in
      val () = define_form ("isNameQuotationClosed", ["r"],
        conjs [inr (pair quoted_zero zero), bit ("bit0", bit0), bit ("bit1", bit1)])
      val () = define_term ("name_quotations", [], least "isNameQuotationClosed")
      val () = define_form ("isQuotationClosed", ["r"], conjs
        [one_name ("code_var", A.variable), one_name ("code_const", code_const),
         all_sets [s, a, t, b] (imps [inr (pair vs va), inr (pair vt vb)] (inr (pair (quote "code_app" [vs, vt]) (code_app va vb)))),
         all_sets [s, y, t, a] (imps [is_name vs vy, inr (pair vt va)] (inr (pair (quote "code_bind" [vs, vt]) (code_bind vy va))))])
      val () = define_term ("quotations", [], least "isQuotationClosed")
    end
    val () = define_form ("isCodeClosed", ["r"], conjs
      [all_in y A.names (inr (A.variable vy)), all_in y A.names (inr (code_const vy)),
       all_in a vr (all_in b vr (inr (code_app va vb))), all_in y A.names (all_in a vr (inr (code_bind vy va)))])
    val () = define_term ("codes", [], least "isCodeClosed")

    (* Induction on one of the two relations K, for a formula p with the variables u and v: |- p at the pair in hm.
       cases: for each clause a function of its variables, that they are sets, and its premises; a premise about K comes with p. *)
    fun pair_induction (closed_name, K) (u, v, p) cases hm =
      let
        val spec = (u, v, conj (mem (pair (Var u) (Var v)) K) p)
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        val goal = sy closed_name [whole]
        val ys = body_variables goal
        fun members (Node ("And", _, [p, q])) = p :: members q | members p = [p]
        fun walk i goal vs hs =
          case goal of
            Node ("AllSet", [y], [g]) => allSetI y (walk i g (vs @ [Var y]) hs)
          | Node ("Imp", _, [h, g]) => impI h (walk i g vs (hs @ [h]))
          | Node ("In", _, [z as Node ("pair", _, [a, b]), _]) =>
              let
                val sets = List.map (fn v => assume (set v)) vs
                fun fact h = case h of
                    Node ("In", _, [Node ("pair", _, [a, b]), k]) =>
                      if k = whole then let val th = impE (#2 (in_pairs sets spec (a, b))) (assume h) in (andE1 th, SOME (andE2 th)) end
                      else (assume h, NONE)
                  | _ => raise MKTDS "pair_induction"
                val facts = List.map fact hs
                val member = A.in_least (z, K) (is_set sets z) (fn (cs, lift) =>
                  impEs (at_with sets vs (List.nth (cs, i))) (List.map (fn (m, SOME _) => lift m | (m, NONE) => m) facts))
              in impE (#1 (in_pairs sets spec (a, b))) (andI2 member (List.nth (cases, i) (vs, sets, facts))) end
          | _ => raise MKTDS "pair_induction"
        val gs = members (definiens (unfold ys goal))
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g [] []) (numbered gs)))
        val (a, b) = case A.element hm of Node (_, _, [a, b]) => (a, b) | _ => raise MKTDS "pair_induction"
      in andE2 (impE (#2 (in_pairs [] spec (a, b))) (A.least_in hm closed_)) end
    val name_induction = pair_induction ("isNameQuotationClosed", name_quotations)
    val code_induction = pair_induction ("isQuotationClosed", quotations)
    (* the clause i of a relation, used for theorems: vs the terms for its variables *)
    fun clause K i z sets vs ths =
      A.in_least (z, K) (is_set sets z) (fn (cs, lift) => impEs (at_with (List.map (is_set sets) vs) vs (List.nth (cs, i)))
        (List.map (fn th => case concl th of Node (_, _, [_, k]) => if k = K then lift th else th | _ => th) ths))
  end
end;
