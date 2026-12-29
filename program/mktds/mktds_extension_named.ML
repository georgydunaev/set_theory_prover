(* program/mktds/mktds_extension_named.ML: terms of PA without variables and their values in a complete extension. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isNamedIn(h, t, x): t is a term without variables, and PA proves t = q for the numeral q of x. *)
use "mktds/mktds_extension_numeral_sums.ML";
structure MKTDSExtensionNamed =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    fun left_side th = case concl th of Node (_, _, [s, _]) => s | _ => raise MKTDS "left_side"
    fun cong f e = move (fn u => eq (f (left_side e)) (f u)) e (refl (f (left_side e)))
    val (k, t, s, x, y) = (V "k", V "t", V "s", V "x", V "y")
    val [vk, vt, vs, vx, vy] = List.map Var [k, t, s, x, y]
    val [ht, hs_, hx, hy] = List.map point_of [vt, vs, vx, vy]
    val [xx, xy, xz, xu, xw, xt] = List.map v rule_names
    val [n1, n2, n3, n4, n5, n6] = rule_names
    val (equal, plus, times, succ) = (A.equal, A.plus, A.times, A.succ)
    val hw = point_of (Var (V "w'"))
    val tw = assume (tree (Var (V "w'")))
  in
    fun names_numeral (t, x) = ex_in k points (conj (numeral vk x) (provable_point (p_eq t vk)))
    val () = define_form ("isNamedIn", ["h", "t", "x"], conj (closed_facts vt) (names_numeral (vt, vx)))
    fun named t x = sy "isNamedIn" [vh_, t, x]
    fun named_parts th = case concl th of Node (_, _, [_, t, x]) => (t, x) | _ => raise MKTDS "named_parts"
    fun name_intro (t, x) facts hq kq p = folded_ (named t x) (andI2 facts (exInI k (conj (numeral vk x) (provable_point (p_eq t vk))) hq (andI2 kq p)))
    fun name_facts_of hs th = let val (t, _) = named_parts th in andE1 (renamed_to (conj (closed_facts t) (names_numeral (named_parts th))) (opened_fresh th)) end
    (* a named term as MKTDSExtensionRulesProvable puts it for a variable *)
    fun named_term hs th : quoted = let val (t, _) = named_parts th val [t1, t2, a] = parts 3 (name_facts_of hs th)
          in {point = point hs t, is_tree = t1, is_term = t2, absent = a, quotes = t1} end
    (* use gets |- q in points, |- (q, x) is a numeral and |- PA proves t = q *)
    fun with_name hs th use = members (andE2 (renamed_to (conj (closed_facts (#1 (named_parts th))) (names_numeral (named_parts th))) (opened_fresh th)), fn (hq, th) => use (hq, andE1 th, andE2 th))
    (* the instance of a provable "for all ..., a" for such terms; opaque x: what is known of the other parts, for the name x *)
    fun at_terms hs opaque th qs =
      let val hs = List.map (fn q : quoted => #point q) qs @ hs
          fun go _ [] th = th | go before_ (q :: qs) th = go (before_ @ [q]) qs (instantiated hs q (fn x => opaque x @ List.map (opaque_quoted x) before_) th)
      in go [] qs th end
    fun nothing _ = []
    fun logic ys c prove = provable_theorem (by_points (code_all_ ys c) (fn q => walk (length ys) q (fn hs => fn p => given_premises p (fn hs' => fn q => prove (hs, hs') q))))
    (* [WHY] by replacement: the equations of equation_theorem are used once each, and from the left to the right *)
    fun replacement ys c prove = logic ys c (fn (_, es) => fn _ => prove es)
    val reflexive = equation_theorem [n1] (equal xx xx)
    val same_values = replacement [n1, n2, n3] (oimp (equal xx xy) (oimp (equal xz xy) (equal xx xz))) (fn es => trans (hd es) (sym (List.nth (es, 1))))
    val next_values = replacement [n1, n2] (oimp (equal xx xy) (equal (succ xx) (succ xy))) (fn es => cong next (hd es))
    fun operation f f' = replacement [n1, n2, n3, n4, n5] (oimp (equal xx xy) (oimp (equal xz xu) (oimp (equal (f xy xu) xw) (equal (f xx xz) xw))))
          (fn [e1, e2, e3] => trans (cong (fn w => f' w (left_side e2)) e1) (trans (cong (f' (right_side e1)) e2) e3) | _ => raise MKTDS "operation")
    val (sum_values, product_values) = (operation plus sum, operation times product)
    val different_values = logic [n1, n2, n3, n4] (oimp (equal xx xy) (oimp (equal xz xu) (oimp (oneg (equal xy xu)) (oneg (equal xx xz)))))
      (fn (_, [e1, e2, no]) => (fn q => case q of Node (_, _, [e]) => notI e (notE no (trans (sym e1) (trans (assume e) e2))) | _ => raise MKTDS "") | _ => raise MKTDS "")

    (* ---- names of numerals, sums and products ---- *)
    val numeral_is_named =        (* all q x. (q, x) is a numeral --> q is a name of x *)
      let val h = assume (numeral vt vx) val q = numeral_term [ht, hx] h
          val facts = impE (at_points numeral_facts [hx, ht]) h
      in all_points [t, x] (impI (concl h) (name_intro (vt, vx) facts ht h (at_terms [ht, hx] nothing reflexive [q]))) end
    fun name_of_numeral hs h = case concl h of Node (_, _, [_, Node (_, _, [_, q, x])]) => impE (at_points numeral_is_named [point hs q, point hs x]) h | _ => raise MKTDS "name_of_numeral"
    val zero_is_named = name_of_numeral [] zero_is_numeral
    val next_is_named = all_points [t, x] (
      let val h = assume (named vt vx) val f = name_facts_of [] h val hs = [ht, hx]
          val [t1, t2, a] = parts 3 f val u = symbol "pa_succ" [vt]
          val facts = andIs [true_tree hs [t1] u, true_term hs [t1, t2] u, allInI (V "w'") points (impI (concl tw) (true_absent (hw :: hs) [tw, t1, impE (allInE a hw) tw] (Var (V "w'")) u))]
      in impI (concl h) (with_name hs h (fn (hq, kq, p) =>
           let val hs = hq :: hs val k' = impE (at_points next_is_numeral [hq, hx]) kq
           in name_intro (u, next vx) facts (point hs (next_point (element hq))) k' (detached hs (at_terms hs nothing next_values [named_term hs h, numeral_term hs kq]) [p]) end)) end)
    fun two_named f (p_f, f') provable_ law = all_points [t, s, x, y] (
      let val (h1, h2) = (assume (named vt vx), assume (named vs vy)) val hs = [ht, hs_, hx, hy]
          val u = p_f vt vs
          val ([t1, m1, a1], [t2, m2, a2]) = (parts 3 (name_facts_of hs h1), parts 3 (name_facts_of hs h2))
          val facts = andIs [true_tree hs [t1, t2] u, true_term hs [t1, m1, t2, m2] u, allInI (V "w'") points (impI (concl tw)
                (true_absent (hw :: hs) [tw, t1, t2, impE (allInE a1 hw) tw, impE (allInE a2 hw) tw] (Var (V "w'")) u))]
          val z = f' vx vy
      in impIs [concl h1, concl h2] (with_name hs h1 (fn (hq, kq, p) => with_name hs h2 (fn (hr, kr, p') => members (at_points numerals_exist [point hs z], fn (hk, kk) =>
           let val hs = hq :: hr :: hk :: point hs z :: hs
               val e = impEs (at_points provable_ [hy, hx, hq, hr, hk]) [kq, kr, kk]
               val law = at_terms hs nothing law [named_term hs h1, numeral_term hs kq, named_term hs h2, numeral_term hs kr, numeral_term hs kk]
           in name_intro (u, z) facts hk kk (detached hs law [p, p', e]) end)))) end)
    val sum_is_named = two_named "pa_plus" (p_sum, sum) sums_are_provable sum_values
    val product_is_named = two_named "pa_times" (p_product, product) products_are_provable product_values

    (* ---- names of terms with symbols ----
       |- t is a name of x, where t is point_number_f(t1, ...) and x is point_f(x1, ...), from |- t1 is a name of x1, ... *)
    val name_lemmas = ref [] : ((string * string) * thm) list ref
    fun name_by hs ths (t, x) =
      let val goal = named t x in case known ths goal of
          SOME th => th
        | NONE => (case (t, x) of
            (Node ("point_pa_zero", _, _), Node ("point_zero", _, _)) => zero_is_named
          | (Node ("point_pa_succ", _, [_, t]), Node ("point_next", _, [_, x])) => impE (at_points next_is_named [point hs t, point hs x]) (name_by hs ths (t, x))
          | (Node ("point_pa_plus", _, [_, t, s]), Node ("point_sum", _, [_, x, y])) => two_ sum_is_named hs ths (t, s, x, y)
          | (Node ("point_pa_times", _, [_, t, s]), Node ("point_product", _, [_, x, y])) => two_ product_is_named hs ths (t, s, x, y)
          | (Node (f, _, _ :: ts), Node (g, _, _ :: xs)) =>
              let val key = (f, g)
                  val th = (case List.find (fn (k, _) => k = key) (!name_lemmas) of SOME (_, th) => th | NONE => add_name_lemma key (length ts, length xs))
              in impEs (at_points th (List.map (point hs) (ts @ xs))) (ListPair.mapEq (name_by hs ths) (ts, xs)) end
          | _ => raise MKTDS "name_by") end
    and two_ th hs ths (t, s, x, y) = impEs (at_points th (List.map (point hs) [t, s, x, y])) [name_by hs ths (t, x), name_by hs ths (s, y)]
    and add_name_lemma (f, g) (n, m) =
      if n <> m then raise MKTDS ("name_by: " ^ f ^ " and " ^ g) else
      let
        val vs = List.take (leaves, 2 * n)
        val hs = List.map (point_of o Var) vs
        val us = List.map Var vs
        val (ts, xs) = (List.take (us, n), List.drop (us, n))
        val given_ = List.map (fn (t, x) => assume (named t x)) (ListPair.zip (ts, xs))
        val (t, x) = (sy f (vh_ :: ts), sy g (vh_ :: xs))
        val (dt, dx) = (R.definition t, R.definition x)
        val th = name_by hs given_ (right_side dt, right_side dx)
        val th = move (fn w => named w x) (sym dt) (move (named (right_side dt)) (sym dx) th)
        val th = all_points vs (impIs (List.map concl given_) th)
      in (name_lemmas := ((f, g), th) :: !name_lemmas; th) end

    (* ---- equations between named terms ---- *)
    val same_value_is_proved = all_points [t, s, x] (       (* names of one number: PA proves t = s *)
      let val (h1, h2) = (assume (named vt vx), assume (named vs vx)) val hs = [ht, hs_, hx]
      in impIs [concl h1, concl h2] (with_name hs h1 (fn (hq, kq, p) => with_name hs h2 (fn (hr, kr, p') =>
           let val hs = hq :: hr :: hs val e = same_numeral hs kr kq
               val p' = move (fn w => provable_point (p_eq vs w)) e p'
           in detached hs (at_terms hs nothing same_values [named_term hs h1, numeral_term hs kq, named_term hs h2]) [p, p'] end))) end)
    val other_value_is_refuted = all_points [t, s, x, y] (  (* names of different numbers: PA proves not t = s *)
      let val (h1, h2, no) = (assume (named vt vx), assume (named vs vy), assume (neg (eq vx vy))) val hs = [ht, hs_, hx, hy]
      in impIs [concl h1, concl h2, concl no] (with_name hs h1 (fn (hq, kq, p) => with_name hs h2 (fn (hr, kr, p') =>
           let val hs = hq :: hr :: hs val d = impEs (at_points differences_are_provable [hy, hx, hq, hr]) [kq, kr, no]
           in detached hs (at_terms hs nothing different_values [named_term hs h1, numeral_term hs kq, named_term hs h2, numeral_term hs kr]) [p, p', d] end))) end)
  end
end;
