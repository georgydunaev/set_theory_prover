(* program/mktds/mktds_metalemma_verifier.ML: a coded theory proves every side condition that holds. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A quotation of a name or code c is a closed term that denotes c, coded as the pedestal codes it. The relations name_quotations and
   quotations hold the pairs (quotation, c). The theorems say, for all names and codes: if NotFreeIn(x, c) holds, a coded theory
   that proves the few formulas of code_rules proves the formula "NotFreeIn(x, c)" about the quotations; FreeForIn likewise. *)
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic.ML";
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
      val () = List.app define_form
        [("isApplicationQuoted", ["r"],
            all_sets [s, a, t, b] (imps [inr (pair vs va), inr (pair vt vb)] (inr (pair (quote "code_app" [vs, vt]) (code_app va vb))))),
         ("isBindingQuoted", ["r"],
            all_sets [s, y, t, a] (imps [is_name vs vy, inr (pair vt va)] (inr (pair (quote "code_bind" [vs, vt]) (code_bind vy va))))),
         ("isQuotationClosed", ["r"], conjs [one_name ("code_var", A.variable), one_name ("code_const", code_const),
            sy "isApplicationQuoted" [vr], sy "isBindingQuoted" [vr]])]
      val () = define_term ("quotations", [], least "isQuotationClosed")
    end
    fun is_clause e = case e of Node (_, [], [_]) => true | _ => false       (* a clause with a name of its own: isApplicationQuoted(r) *)
    fun opened_clause th = if is_clause (concl th) then open_def th else th
    val () = define_form ("isCodeClosed", ["r"], conjs
      [all_in y A.names (inr (A.variable vy)), all_in y A.names (inr (code_const vy)),
       all_in a vr (all_in b vr (inr (code_app va vb))), all_in y A.names (all_in a vr (inr (code_bind vy va)))])
    val () = define_term ("codes", [], least "isCodeClosed")

    (* Induction on one of the two relations K, for a formula p with the variables u and v: |- p at the pair in hm.
       cases: for each clause a function of its variables, that they are sets, and its premises; a premise about K comes with p. *)
    fun pair_induction (closed_name, K) (u, v, p) cases hm =
      let
        (* [WHY] New bound variables: the pair in hm may contain u and v. *)
        val (u', v') = (fresh (), fresh ())
        val spec = (u', v', conj (mem (pair (Var u') (Var v')) K) (put [] (Var v') v (put [] (Var u') u p)))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        val goal = sy closed_name [whole]
        val ys = body_variables goal
        fun members (Node ("And", _, [p, q])) = p :: members q | members p = [p]
        fun walk i goal vs hs =
          if is_clause goal then let val ys = body_variables goal in close_def_with ys goal (walk i (definiens (unfold ys goal)) vs hs) end
          else case goal of
            Node ("AllSet", [y], [g]) => allSetI y (walk i g (vs @ [Var y]) hs)
          | Node ("Imp", _, [h, g]) => impI h (walk i g vs (hs @ [h]))
          | Node ("In", _, [z as Node ("pair", _, [a, b]), _]) =>
              let
                val sets = List.map (fn v => assume (set v)) vs
                fun fact h = case h of
                    Node ("In", _, [Node ("pair", _, [a, b]), k]) =>
                      if k = whole then let val th = impE (#2 (in_pairs sets spec (a, b))) (assume h) in (andE1 th, SOME (andE2 th)) end
                      else (assume h, NONE)
                  | _ => (assume h, NONE)
                val facts = List.map fact hs
                val member = A.in_least (z, K) (is_set sets z) (fn (cs, lift) =>
                  impEs (at_with sets vs (opened_clause (List.nth (cs, i)))) (List.map (fn (m, SOME _) => lift m | (m, NONE) => m) facts))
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
      A.in_least (z, K) (is_set sets z) (fn (cs, lift) => impEs (at_with (List.map (is_set sets) vs) vs (opened_clause (List.nth (cs, i))))
        (List.map (fn th => case concl th of Node (_, _, [_, k]) => if k = K then lift th else th | _ => th) ths))

    (* ---- what a coded theory has to prove ---- *)
    val name_terms = sy "name_terms" []
    val code_terms = sy "code_terms" []
    fun same s t = A.equal s t
    fun differs s t = oneg (same s t)
    fun q_not_free s t = quote "NotFreeIn" [s, t]
    fun q_free_for w s t = quote "FreeForIn" [w, s, t]
    val (q0, q1) = (fn t => quote "bit0" [t], fn t => quote "bit1" [t])
    (* the rules: for each class its name, how many quoted names and quoted codes a formula is about, and the formulas *)
    fun wrong _ = raise MKTDS "rules"
    val rule_table =
      [("empty_name_rules", (2, 0), fn ([s, _], _) => [differs (q0 s) quoted_zero, differs quoted_zero (q0 s), differs (q1 s) quoted_zero, differs quoted_zero (q1 s)]
         | _ => wrong ()),
       ("bit_rules", (2, 0), fn ([s, t], _) => [differs (q0 s) (q1 t), differs (q1 s) (q0 t),
         oimp (differs s t) (differs (q0 s) (q0 t)), oimp (differs s t) (differs (q1 s) (q1 t))] | _ => wrong ()),
       ("not_free_leaf_rules", (2, 0), fn ([s, w], _) =>
         [oimp (differs s w) (q_not_free s (quote "code_var" [w])), q_not_free s (quote "code_const" [w])] | _ => wrong ()),
       ("not_free_rules", (2, 2), fn ([s, w], [t, v]) =>
         [oimp (q_not_free s t) (oimp (q_not_free s v) (q_not_free s (quote "code_app" [t, v]))),
          q_not_free s (quote "code_bind" [s, t]), oimp (q_not_free s t) (q_not_free s (quote "code_bind" [w, t]))] | _ => wrong ()),
       ("free_for_leaf_rules", (2, 2), fn ([s, w], [t, p]) =>
         [oimp (q_not_free s t) (q_free_for p s t), q_free_for p s (quote "code_var" [w])] | _ => wrong ()),
       ("free_for_rules", (2, 3), fn ([s, w], [t, v, p]) =>
         [oimp (q_free_for p s t) (oimp (q_free_for p s v) (q_free_for p s (quote "code_app" [t, v]))),
          oimp (q_not_free w p) (oimp (q_free_for p s t) (q_free_for p s (quote "code_bind" [w, t])))] | _ => wrong ())]
    fun one_of fs = Node ("Or", [], List.map (eq vx) fs)
    fun some_of xs p = List.foldr (fn (x, p) => ex x p) p xs
    val () = List.app define_term
      [("name_terms", [], class t (ex x (is_name vt vx))),
       ("code_terms", [], class t (ex x (is_code vt vx)))]
    val () = List.app (fn (name, (n, k), formulas) =>
      let val (xs, ys) = (List.take ([s, w], n), List.take ([t, v, p], k))
          val (ns, cs) = (List.map Var xs, List.map Var ys)
      in define_term (name, [], class x (some_of (xs @ ys) (conjs
           (List.map (fn n => mem n name_terms) ns @ List.map (fn c => mem c code_terms) cs @ [one_of (formulas (ns, cs))])))) end) rule_table
    val rule_classes = List.map #1 rule_table
    fun knows d = sy "provesCodeRules" [d]
    val () = define_form ("provesCodeRules", ["d"], conjs (List.map (fn k => all_in a (sy k []) (proves vd va)) rule_classes))

    val base = [theory vd, knows vd]
    val rules = parts (length rule_classes) (open_def (assume (knows vd)))
    fun some_term sets h = case concl h of       (* the pair (t, c) is a quotation  |- t in name_terms, or code_terms *)
        Node (_, _, [Node (_, _, [t, c]), Node (k, _, _)]) =>
          A.into_class (t, if k = "quotations" then code_terms else name_terms) (is_set sets t) (fn goal => case goal of
            Node ("Ex", [y], [r]) => exI y r c h | _ => raise MKTDS "some_term")
      | _ => raise MKTDS "some_term"
    (* |- Proves(d, f), for the formula number i of the class, about the names and codes that are quoted by the theorems hs and cs *)
    fun rule name i sets (hs, cs) =
      let
        val ((_, _, formulas), known) = valOf (List.find (fn ((n, _, _), _) => n = name) (ListPair.zip (rule_table, rules)))
        val (ns, ks) = (List.map (some_term sets) hs, List.map (some_term sets) cs)
        val ms = ns @ ks
        val f = List.nth (formulas (List.map A.element ns, List.map A.element ks), i)
        fun some p [] = by (refl f :: ms) p
          | some (Node ("Ex", [y], [r])) (m :: rest) = exI y r (A.element m) (some (put [] (A.element m) y r) rest)
          | some _ _ = raise MKTDS "rule"
      in allInE known (A.into_class (f, sy name []) (is_set sets f) (fn goal => some goal ms)) end
    fun inside_d sets q ths = derive sets vd q (List.foldl (fn (th, f) => App (f, Known th)) (Known (hd ths)) (tl ths))

    (* ---- names: different names have quotations that d proves to be different ----
       Both arguments are quoted names: an induction for the first, and in each case one for the second.
       zero, one: the cases where the second name has another first bit or none; p (s, x) (t, y) is proved. *)
    val h_name = assume (is_name vs vx)
    val zero_quoted = clause name_quotations 0 (pair quoted_zero zero) [] [] []
    fun next_name k sets (hs : thm) = case A.element hs of      (* k = 0, 1: with the bit k in front *)
        Node (_, _, [s, x]) => clause name_quotations (k + 1) (if k = 0 then pair (q0 s) (bit0 x) else pair (q1 s) (bit1 x)) sets [s, x] [hs]
      | _ => raise MKTDS "next_name"
    fun ends hs = case A.element hs of Node (_, _, [s, x]) => (s, x) | _ => raise MKTDS "ends"
    (* prove_case (i, j) sets (hs, ht, known): the kinds are 0: empty, 1: bit 0, 2: bit 1; hs and ht are the shorter names of the
       kinds 1 and 2, and known is p for them, if i = j > 0. It proves p for the longer names. *)
    fun double_induction p prove_case =
      let
        fun whole (s, x) = all_sets [t, y] (imp (is_name vt vy) (p (s, x) (vt, vy)))
        fun outer i (vs_, sets, facts) =
          let
            val (hs, known) = case facts of [(m, SOME k)] => (m, SOME k) | _ => (zero_quoted, NONE)
            val sx = if i = 0 then (quoted_zero, zero) else ends (next_name (i - 1) sets hs)
            fun inner j (_, more, facts) =
              let
                val all_sets_ = sets @ more
                val ht = case facts of [(m, _)] => m | _ => zero_quoted
                val shorter = if i = j andalso i > 0 then
                    let val (t0, y0) = ends ht in SOME (impE (at_with all_sets_ [t0, y0] (valOf known)) ht) end else NONE
              in prove_case (i, j) all_sets_ (hs, ht, shorter) end
            val ht = assume (is_name vt vy)
          in allSetIs [t, y] (impI (concl ht) (name_induction (t, y, p sx (vt, vy)) (List.map inner [0, 1, 2]) ht)) end
        val th = name_induction (s, x, whole (vs, vx)) (List.map outer [0, 1, 2]) h_name
      in allSetIs [s, x] (impI (concl h_name) th) end
    fun with_bit 1 = (bit0, q0) | with_bit _ = (bit1, q1)
    fun name_of 0 _ = zero | name_of i h = #1 (with_bit i) (#2 (ends h))
    fun quote_of 0 _ = quoted_zero | quote_of i h = #2 (with_bit i) (#1 (ends h))
    (* an equation of two names of different kinds gives Bot *)
    fun kinds_differ (i, j) sets (x, y) e =
      if i > j then kinds_differ (j, i) sets (y, x) (sym e)
      else if i = 0 then let val th = if j = 1 then MKTDSSideConditions.shorter0 else MKTDSSideConditions.shorter1
                         in notE (impE (at_with sets [y] th) (is_set sets y)) (sym e) end
      else notE (impEs (at [x, y] MKTDSSideConditions.other_bit) [is_set sets x, is_set sets y]) e
    val quotation_of_name_unique =
      double_induction (fn (s, x) => fn (t, y) => imp (eq x y) (eq s t)) (fn (i, j) => fn sets => fn (hs, ht, known) =>
        let val h = eq (name_of i hs) (name_of j ht)
            val goal = eq (quote_of i hs) (quote_of j ht)
        in if i <> j then impI h (raa goal (kinds_differ (i, j) sets (#2 (ends hs), #2 (ends ht)) (assume h)))
           else if i = 0 then impI h (refl quoted_zero)
           else
             let val e = #2 (pair_parts sets (impE (#2 (opened ["bit0", "bit1"] h)) (assume h)))
                 val (f, (s0, _)) = (#2 (with_bit i), ends hs)
             in impI h (move (fn u => eq (f s0) (f u)) (impE (valOf known) e) (refl (f s0))) end end)
    val different_names_verified =
      let
        val th = double_induction (fn (s, x) => fn (t, y) => imp (neg (eq x y)) (proves vd (differs s t))) (fn (i, j) => fn sets => fn (hs, ht, known) =>
          let val h = neg (eq (name_of i hs) (name_of j ht))
              val goal = proves vd (differs (quote_of i hs) (quote_of j ht))
              fun fact name k hs ht = up_to_plain goal (rule name k sets ([hs, ht], []))
              val (x0, y0) = (#2 (ends hs), #2 (ends ht))
              val th = case (i, j) of
                  (0, 0) => raa goal (notE (assume h) (refl zero))
                | (1, 0) => fact "empty_name_rules" 0 hs ht | (0, 1) => fact "empty_name_rules" 1 ht hs
                | (2, 0) => fact "empty_name_rules" 2 hs ht | (0, 2) => fact "empty_name_rules" 3 ht hs
                | (1, 2) => fact "bit_rules" 0 hs ht | (2, 1) => fact "bit_rules" 1 hs ht
                | _ =>
                    let val f = #1 (with_bit i)
                        val e = eq x0 y0
                        val no = notI e (notE (assume h) (move (fn u => eq (f x0) (f u)) (assume e) (refl (f x0))))
                    in inside_d sets (differs (quote_of i hs) (quote_of j ht)) [rule "bit_rules" (i + 1) sets ([hs, ht], []), impE (valOf known) no] end
          in impI h th end)
      in prove [d] base th end

    (* ---- what NotFreeIn and FreeForIn say of the parts of a code ----
       Both are least classes, so c is in each class that is closed under their clauses. For shape c it is enough that the class of
       all c with pred(c) and shape(c) is closed. cases: for each clause, |- shape(u) for the code u that it gives. *)
    fun least_parts pred shape cases =
      let
        val h = assume (pred vw)
        val th = open_def_with (body_variables (pred vw)) h
        val z = fresh ()
        val body = conj (pred (Var z)) (shape (Var z))
        val whole = class z body
        val th = allE whole th
        fun members (Node ("And", _, [p, q])) = p :: members q | members p = [p]
        fun walk i goal vs sets hs =
          case goal of
            Node ("AllSet", [y], [g]) => allSetI y (walk i g (vs @ [Var y]) (assume (set (Var y)) :: sets) hs)
          | Node ("All", [y], [g]) => allI y (walk i g (vs @ [Var y]) sets hs)
          | Node ("Imp", _, [h, g]) => impI h (walk i g vs (case h of Node ("In", _, _) => A.member_set (assume h) :: sets | _ => sets) (hs @ [h]))
          | Node ("In", _, [u, _]) =>
              let
                fun fact h = case h of
                    Node ("In", _, [v, _]) => andE1 (impE (class_elim z body v) (assume h)) | _ => assume h
                val facts = List.map fact hs
                val own = MKTDSSideConditions.closure (pred u) (i + 1) (fn (q, belongs) =>
                  impEs (at_with sets vs q) (ListPair.map (fn (Node ("In", _, _), f) => belongs f | (_, f) => f) (hs, facts)))
              in impEs (class_intro z body u) [is_set sets u, andI2 own (List.nth (cases, i) (u, vs, sets, facts))] end
          | _ => raise MKTDS "least_parts"
        val premise = case concl th of Node ("Imp", _, [q, _]) => q | _ => raise MKTDS "least_parts"
        val th = impE th (andIs (List.map (fn (i, g) => walk (i - 1) g [] [] []) (numbered (members premise))))
      in impI (pred vw) (andE2 (impE (class_elim z body vw) th)) end
    (* the shapes: for codes built in a way, what holds of the parts *)
    fun built_app [a, b] = code_app a b | built_app _ = raise MKTDS "built"
    fun built_bind [y, a] = code_bind y a | built_bind _ = raise MKTDS "built"
    fun built_var [y] = A.variable y | built_var _ = raise MKTDS "built"
    fun shape_of forms u = conjs (List.map (fn (xs, built, says) =>
      all_sets xs (imp (eq u (built (List.map Var xs))) (says (List.map Var xs)))) forms)
    (* |- shape(u), where u is built by the form number own from vs (none: no form), and th: says(vs) *)
    fun prove_shape forms u own vs sets th =
      andIs (List.map (fn (i, (xs, built, says)) =>
        let
          val ts = List.map Var xs
          val sets = List.map (assume o set) ts @ sets
          val e = eq u (built ts)
          fun parts_of 1 e = [e] | parts_of n e = let val (e1, e2) = pair_parts sets e in e1 :: parts_of (n - 1) e2 end
          val th = if own <> i then raa (says ts) (T.codes_differ sets (assume e))
                   else
                     let val es = parts_of (length ts) (#2 (T.as_pairs sets (assume e)))
                         fun step (done, [], th) = th
                           | step (done, (v, e) :: rest, th) =
                               step (done @ [definiens e], rest, move (fn w => says (done @ [w] @ List.map #1 rest)) e th)
                     in step ([], ListPair.zip (vs, es), th) end
        in allSetIs xs (impI e th) end) (numbered forms))
    (* the same for a code u of which only says' is known: from u = built(ts) *)
    fun prove_shape_by forms u sets by_form =
      andIs (List.map (fn (i, (xs, built, says)) =>
        let val ts = List.map Var xs val e = eq u (built ts)
        in allSetIs xs (impI e (by_form i ts (List.map (assume o set) ts @ sets) (assume e))) end) (numbered forms))

    val not_free_forms =
      [([y], built_var, fn [y] => neg (eq vx y) | _ => raise MKTDS "shape"),
       ([a, b], built_app, fn [a, b] => conj (not_free vx a) (not_free vx b) | _ => raise MKTDS "shape"),
       ([y, a], built_bind, fn [y, a] => disj (eq vx y) (not_free vx a) | _ => raise MKTDS "shape")]
    val not_free_parts =
      let
        fun shown own (u, vs, sets, facts) th = prove_shape not_free_forms u own vs sets th
        val cases =
          [fn k as (_, _, _, facts) => shown 1 k (hd facts),
           fn k => shown 0 k (refl zero),
           fn k as (_, _, _, facts) => shown 2 k (andI2 (hd facts) (List.last facts)),
           fn (u, vs, sets, _) => prove_shape not_free_forms u 3 (vx :: vs) sets (orI1 (not_free vx (hd vs)) (refl vx)),
           fn k as (_, vs, _, facts) => shown 3 k (orI2 (eq vx (hd vs)) (hd facts))]
      in allSetI x (allI w (least_parts (not_free vx) (shape_of not_free_forms) cases)) end
    (* what the form i of a lemma says: h is pred(u) and e is u = built(vs). The names in vs are not bound in the lemma, or u is a variable. *)
    fun part_by lemma ts i sets vs h e =
      let val u = case concl e of Node (_, _, [u, _]) => u | _ => raise MKTDS "part_by"
          val th = impE (at_with sets (ts @ [u]) lemma) h
          val th = List.nth (parts (count (concl th)) th, i)
      in impE (at_with (List.map (is_set sets) vs) vs th) e end
    and part_of lemma ts i built sets vs h = part_by lemma ts i sets vs h (refl (built vs))
    and count (Node ("And", _, [_, q])) = 1 + count q | count _ = 1
    val free_for_forms =
      [([a, b], built_app, fn [a, b] => conj (free_for vt vx a) (free_for vt vx b) | _ => raise MKTDS "shape"),
       ([y, a], built_bind, fn [y, a] => disj (not_free vx (code_bind y a)) (conj (not_free y vt) (free_for vt vx a)) | _ => raise MKTDS "shape")]
    fun absent_is_free sets c h = MKTDSSideConditions.closure (case concl h of Node (_, _, [x, _]) => free_for vt x c | _ => raise MKTDS "absent") 1
                                    (fn (q, _) => impE (at_with (is_set sets c :: sets) [c] q) h)
    val free_for_parts =
      let
        fun shown own (u, vs, sets, facts) th = prove_shape free_for_forms u own vs sets th
        val cases =
          [fn (u, vs, sets, facts) => prove_shape_by free_for_forms u sets (fn i => fn ts => fn sets => fn e =>
             if i = 1 then
               let val both = part_by not_free_parts [vx] 1 sets ts (hd facts) e
               in andI2 (absent_is_free sets (hd ts) (andE1 both)) (absent_is_free sets (List.last ts) (andE2 both)) end
             else orI1 (conj (not_free (hd ts) vt) (free_for vt vx (List.last ts))) (move (not_free vx) e (hd facts))),
           fn k => shown 0 k (refl zero),
           fn k as (_, _, _, facts) => shown 1 k (andI2 (hd facts) (List.last facts)),
           fn k as (_, vs, _, facts) => shown 2 k (orI2 (not_free vx (built_bind vs)) (andI2 (hd facts) (List.last facts)))]
      in allI t (allSetI x (allI w (least_parts (free_for vt vx) (shape_of free_for_forms) cases))) end

    (* ---- the verification ---- *)
    val name_sets = [assume (set vs), assume (set vx)]
    fun use_base lemma d = impEs (allE d lemma) (List.map assume base)
    (* all d. ... for all quoted names (s, x) and quoted codes (t, w): NotFreeIn(x, w) --> d proves "NotFreeIn(s, t)" *)
    val not_free_verified =
      let
        fun goal t = q_not_free vs t
        fun p t c = imp (not_free vx c) (proves vd (goal t))
        val hc = assume (is_code vt vw)
        fun parts_at i built sets vs h = part_of not_free_parts [vx] i built sets vs h
        fun known k h = impE (valOf k) h
        val cases =
          [fn ([t0, y0], sets, [(m, _)]) =>
             let val sets = sets @ name_sets val h = not_free vx (A.variable y0)
                 val no = parts_at 0 built_var sets [y0] (assume h)
                 val apart = impEs (at_with sets [t0, y0] (impE (at_with sets [vs, vx] (use_base different_names_verified vd)) h_name)) [m, no]
             in impI h (inside_d sets (goal (quote "code_var" [t0])) [rule "not_free_leaf_rules" 0 sets ([h_name, m], []), apart]) end
            | _ => raise MKTDS "case",
           fn ([t0, y0], sets, [(m, _)]) => impI (not_free vx (code_const y0)) (rule "not_free_leaf_rules" 1 (sets @ name_sets) ([h_name, m], []))
            | _ => raise MKTDS "case",
           fn ([s1, a1, t1, b1], sets, [(m1, k1), (m2, k2)]) =>
             let val sets = sets @ name_sets val h = not_free vx (code_app a1 b1)
                 val both = parts_at 1 built_app sets [a1, b1] (assume h)
             in impI h (inside_d sets (goal (quote "code_app" [s1, t1]))
                  [rule "not_free_rules" 0 sets ([h_name, h_name], [m1, m2]), known k1 (andE1 both), known k2 (andE2 both)]) end
            | _ => raise MKTDS "case",
           fn ([s1, y1, t1, a1], sets, [(m1, _), (m2, k)]) =>
             let val sets = sets @ name_sets val h = not_free vx (code_bind y1 a1)
                 val (e, no) = (eq vx y1, not_free vx a1)
                 val one = impEs (at_with sets [s1, y1] (impE (at_with sets [vs, vx] quotation_of_name_unique) h_name)) [m1, assume e]
                 val if_same = move (fn u => proves vd (goal (quote "code_bind" [u, t1]))) one (rule "not_free_rules" 1 sets ([h_name, m1], [m2, m2]))
                 val if_other = inside_d sets (goal (quote "code_bind" [s1, t1])) [rule "not_free_rules" 2 sets ([h_name, m1], [m2, m2]), known k (assume no)]
             in impI h (orE2 (parts_at 2 built_bind sets [y1, a1] (assume h)) if_same if_other) end
            | _ => raise MKTDS "case"]
        val th = code_induction (t, w, p vt vw) cases hc
      in prove [d] base (allSetIs [s, x] (impI (concl h_name) (allSetIs [t, w] (impI (concl hc) th)))) end
    (* all d. ... for a quoted code (p, q), quoted names (s, x), quoted codes (t, w): FreeForIn(q, x, w) --> d proves "FreeForIn(p, s, t)" *)
    val free_for_verified =
      let
        fun goal t = q_free_for vp vs t
        val (hp, hc) = (assume (is_code vp vq), assume (is_code vt vw))
        val outer = assume (set vp) :: assume (set vq) :: name_sets
        val lemma = at [vq, vx] free_for_parts
        fun parts_at i built sets vs h = part_of lemma [] i built sets vs h
        fun absent sets (hs, ht) h = case (ends hs, ends ht) of
            ((s0, x0), (t0, c0)) => impEs (at_with sets [t0, c0] (impE (at_with sets [s0, x0] (use_base not_free_verified vd)) hs)) [ht, h]
        fun known k h = impE (valOf k) h
        val cases =
          [fn ([_, y0], sets, [(m, _)]) =>
             impI (free_for vq vx (A.variable y0)) (rule "free_for_leaf_rules" 1 (sets @ outer) ([h_name, m], [hp, hp])) | _ => raise MKTDS "case",
           fn ([t0, y0], sets, [(m, _)]) =>
             let val sets = sets @ outer
                 val me = clause quotations 1 (pair (quote "code_const" [t0]) (code_const y0)) sets [t0, y0] [m]
             in impI (free_for vq vx (code_const y0)) (inside_d sets (goal (quote "code_const" [t0]))
                  [rule "free_for_leaf_rules" 0 sets ([h_name, h_name], [me, hp]), rule "not_free_leaf_rules" 1 sets ([h_name, m], [])]) end
            | _ => raise MKTDS "case",
           fn ([s1, a1, t1, b1], sets, [(m1, k1), (m2, k2)]) =>
             let val sets = sets @ outer val h = free_for vq vx (code_app a1 b1)
                 val both = parts_at 0 built_app sets [a1, b1] (assume h)
             in impI h (inside_d sets (goal (quote "code_app" [s1, t1]))
                  [rule "free_for_rules" 0 sets ([h_name, h_name], [m1, m2, hp]), known k1 (andE1 both), known k2 (andE2 both)]) end
            | _ => raise MKTDS "case",
           fn ([s1, y1, t1, a1], sets, [(m1, _), (m2, k)]) =>
             let val sets = sets @ outer val (u, c) = (quote "code_bind" [s1, t1], code_bind y1 a1)
                 val h = free_for vq vx c
                 val me = clause quotations 3 (pair u c) sets [s1, y1, t1, a1] [m1, m2]
                 val (no, both) = (not_free vx c, conj (not_free y1 vq) (free_for vq vx a1))
                 val sets' = is_set sets u :: is_set sets c :: sets
                 val if_absent = inside_d sets (goal u) [rule "free_for_leaf_rules" 0 sets ([h_name, h_name], [me, hp]), absent sets' (h_name, me) (assume no)]
                 val if_free = inside_d sets (goal u) [rule "free_for_rules" 1 sets ([h_name, m1], [m2, m2, hp]),
                                 absent sets (m1, hp) (andE1 (assume both)), known k (andE2 (assume both))]
             in impI h (orE2 (parts_at 1 built_bind sets [y1, a1] (assume h)) if_absent if_free) end
            | _ => raise MKTDS "case"]
        val th = code_induction (t, w, imp (free_for vq vx vw) (proves vd (goal vt))) cases hc
      in prove [d] base (allSetIs [p, q] (impI (concl hp) (allSetIs [s, x] (impI (concl h_name) (allSetIs [t, w] (impI (concl hc) th)))))) end

    (* ---- every name and every code has a quotation ---- *)
    fun quoted_by k x = ex t (conj (set vt) (mem (pair vt x) k))
    local
      val vx' = Var (V "@x")
      (* the class of what has a quotation is closed: use th k gives the quotation of one of its members *)
      fun total (closed_name, ys, k) hm cases =
        let
          val whole = class (V "@x") (quoted_by k vx')
          fun out th use = obtain (impE (class_elim (V "@x") (quoted_by k vx') (A.element th)) th) (fn (q, h) => use (Var q, andE1 h, andE2 h))
          val closed_ = close_def_with ys (sy closed_name [whole]) (andIs (cases (whole, out)))
        in impE (class_elim (V "@x") (quoted_by k vx') (A.element hm)) (A.least_in hm closed_) end
      fun enter k z sets (q, th) =          (* z in the class, from (q, z) in k *)
        impEs (class_intro (V "@x") (quoted_by k vx') z) [is_set sets z, exI t (conj (set vt) (mem (pair vt z) k)) q (andI2 (is_set sets q) th)]
      fun quotation th = case A.element th of Node (_, _, [q, z]) => (z, (q, th)) | _ => raise MKTDS "quotation"
      fun entered k sets th = let val (z, qh) = quotation th in enter k z sets qh end
    in
      val names_have_quotations =
        let
          val hm = assume (mem vx A.names)
          fun bit k (whole, out) =
            let val h = assume (mem va whole)
            in allInI a whole (out h (fn (q, sq, hq) => let val sets = [sq, A.member_set h] in entered name_quotations sets (next_name k sets hq) end)) end
          val th = total ("isNameClosed", [a], name_quotations) hm (fn w => [entered name_quotations [] zero_quoted, bit 0 w, bit 1 w])
        in allInI x A.names th end
      val codes_have_quotations =
        let
          val hm = assume (mem vx codes)
          val hy = assume (mem vy A.names)
          fun of_name k = obtain (allInE names_have_quotations hy) (fn (q, h) =>
            let val sets = [andE1 h, A.member_set hy]
                val (s, f) = if k = 0 then ("code_var", A.variable) else ("code_const", code_const)
            in entered quotations sets (clause quotations k (pair (quote s [Var q]) (f vy)) sets [Var q, vy] [andE2 h]) end)
          fun cases (whole, out) =
            let
              val (ha, hb) = (assume (mem va whole), assume (mem vb whole))
              val app = out ha (fn (p, sp, hp) => out hb (fn (q, sq, hq) =>
                let val sets = [sp, sq, A.member_set ha, A.member_set hb]
                in entered quotations sets (clause quotations 2 (pair (quote "code_app" [p, q]) (code_app va vb)) sets [p, va, q, vb] [hp, hq]) end))
              val binder = obtain (allInE names_have_quotations hy) (fn (p, h) => out ha (fn (q, sq, hq) =>
                let val sets = [andE1 h, sq, A.member_set hy, A.member_set ha]
                in entered quotations sets (clause quotations 3 (pair (quote "code_bind" [Var p, q]) (code_bind vy va)) sets [Var p, vy, q, va] [andE2 h, hq]) end))
              val ys = allInI y A.names
            in [ys (of_name 0), ys (of_name 1), allInI a whole (allInI b whole app), ys (allInI a whole binder)] end
        in allInI x codes (total ("isCodeClosed", [y, a, b], quotations) hm cases) end
    end

    (* ---- given conditions ----
       |- the pair (quotation, c) is in the relation, for a name or a code c that is written out *)
    fun quoted_name_theorem x = case x of
        Node ("empty_class", _, _) => zero_quoted
      | Node ("bit0", _, [y]) => next_name 0 [] (quoted_name_theorem y)
      | Node ("bit1", _, [y]) => next_name 1 [] (quoted_name_theorem y)
      | _ => raise MKTDS "quoted_name_theorem: no name"
    fun quoted_code_theorem c =
      let fun step i s f hs = let val vs = List.concat (List.map (fn h => let val (q, z) = ends h in [q, z] end) hs)
                                  val (qs, zs) = ListPair.unzip (List.map ends hs)
                              in clause quotations i (pair (quote s qs) (f zs)) [] vs hs end
      in case c of
          Node ("code_var", _, [y]) => step 0 "code_var" built_var [quoted_name_theorem y]
        | Node ("code_const", _, [y]) => step 1 "code_const" (code_const o hd) [quoted_name_theorem y]
        | Node ("code_app", _, [a, b]) => step 2 "code_app" built_app [quoted_code_theorem a, quoted_code_theorem b]
        | Node ("code_bind", _, [y, a]) => step 3 "code_bind" built_bind [quoted_name_theorem y, quoted_code_theorem a]
        | _ => raise MKTDS "quoted_code_theorem: no code" end
    (* For a side condition without metavariables that holds: |- all d. base --> d proves the coded condition. The metalemma gives that
       it holds, and the theorems above that d proves it: nothing is searched in d. *)
    fun verified condition =
      let
        val lemma = MKTDSSideConditions.metalemma condition
        fun use th h = let val (s, x) = ends h in impE (at_with [is_set [] s, is_set [] x] [s, x] th) h end
        val th = case concl lemma of
            Node ("NotFreeIn", _, [x, c]) => use (use (use_base not_free_verified vd) (quoted_name_theorem x)) (quoted_code_theorem c)
          | Node ("FreeForIn", _, [e, x, c]) =>
              use (use (use (use_base free_for_verified vd) (quoted_code_theorem e)) (quoted_name_theorem x)) (quoted_code_theorem c)
          | Node ("Not", _, [Node ("Eq", _, [x, y])]) => use (use (use_base different_names_verified vd) (quoted_name_theorem x)) (quoted_name_theorem y)
          | _ => raise MKTDS "verified"
      in prove [d] base (impE th lemma) end

    (* ---- an example of such a theory ----
       The formulas that are true when every atom is true that is no equation: a consistent theory that proves the rules. *)
    val consistent_theory_proves_rules =
      let
        val all_symbols = quotation_symbols @ A.language @ T.code_symbols
        (* an equation of two codes with different signs in front gives Bot *)
        fun clash sets e = case concl e of
            Node (_, _, [Node ("pair", _, [t1, r1]), Node ("pair", _, [t2, r2])]) =>
              let val (tags, rest) = pair_parts sets e
              in if t1 <> t2 then T.tags_differ tags
                 else case (r1, r2) of
                     (Node ("pair", _, _), Node ("pair", _, _)) => clash sets (#1 (pair_parts sets rest))
                   | _ => notE (MKTDSSideConditions.different r1 r2) rest end
          | _ => raise MKTDS "clash"
        fun apart sets s t = let val e = eq s t in notI e (clash sets (impE (#2 (opened all_symbols e)) (assume e))) end
        fun no_implication sets f =
          let val h = sy "isImplication" [f]
          in notI h (obtain (open_def (assume h)) (fn (_, h) => obtain h (fn (_, h) => case parts 3 h of
               [sa, sb, e] => clash (sa :: sb :: sets) (impE (#2 (opened all_symbols (concl e))) e) | _ => raise MKTDS "no_implication"))) end
        val atoms_body = all s (all t (imps [set vs, set vt] (neg (eq vz (same vs vt)))))
        val atoms = class z atoms_body
        val vd' = Var (V "@d")
        val ht = assume (sy "isTruthClass" [vd', atoms])
        val atom_rule = List.last (parts 3 (open_def ht))
        fun atom_facts sets f =
          let
            val sf = is_set sets f
            val at_f = impE (at_with [sf] [f] atom_rule) (no_implication sets f)
          in case f of
               Node ("pa_eq", _, [u, v]) =>
                 let val h = mem f atoms
                     val no = notI h (notE (impEs (at [u, v] (impE (class_elim z atoms_body f) (assume h))) [is_set sets u, is_set sets v]) (refl f))
                 in by [at_f, no] (neg (mem f vd')) end
             | _ =>
                 let val (ss, st) = (set vs, set vt)
                     val yes = impEs (class_intro z atoms_body f) [sf, allIs [s, t] (impIs [ss, st] (apart (assume ss :: assume st :: sets) f (same vs vt)))]
                 in by [at_f, yes, apart sets f code_bot] (mem f vd') end end
        fun atoms_of f = case f of Node ("code_imp", _, [a, b]) => atoms_of a @ atoms_of b | _ => if f = code_bot then [] else [f]
        fun true_ sets f = let val g = plain f
                           in up_to_plain (mem f vd') (by (T.truth_facts ht sets [g] @ List.map (atom_facts sets) (atoms_of g)) (mem g vd')) end
        fun proves_class k =
          let
            val h = assume (mem va (sy k []))
            fun open_all th = case concl th of Node ("Ex", _, _) => obtain th (fn (_, th) => open_all th) | _ =>
              let
                val ps = parts (count (concl th)) th
                val sets = List.map A.member_set (List.take (ps, length ps - 1))
                fun one f = let val e = eq va f val m = true_ sets f
                            in move (proves vd') (sym (assume e)) (impE (at_with [A.member_set m] [vd', f] proves_axiom) m) end
              in case concl (List.last ps) of
                   Node ("Or", _, es) => orE (proves vd' va) (List.last ps) (List.map (fn Node (_, _, [_, f]) => one f | _ => raise MKTDS "proves_class") es)
                 | _ => raise MKTDS "proves_class" end
          in allInI a (sy k []) (open_all (A.out_of h)) end
        val knows_ = close_def_with [a] (knows vd') (andIs (List.map proves_class rule_classes))
        val theory_ = T.is_theory vd' (fn f => fn sets => by (T.truth_facts ht sets [f]) (mem f vd'))
        val reflexive = close_def_with [x] (sub vd' vd') (allInI x vd' (assume (mem vx vd')))
        val consistent_ = let val h = proves vd' code_bot in close_def_with [] (consistent vd')
              (notI h (notE (hd (parts 3 (open_def ht))) (impEs (at [vd', atoms, vd', code_bot] T.truth_class_is_sound) [ht, reflexive, assume h]))) end
        fun q d = conjs [theory d, consistent d, knows d]
        val th = exI d (q vd) vd' (andIs [theory_, consistent_, knows_])
      in obtain (allE atoms T.truth_class_exists) (fn (t', h) => impE (allE (Var t') (allI (V "@d") (impI (concl ht) th))) h) end
  end
end;
