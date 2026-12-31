(* program/mktds/mktds_inner_products.ML: Example 2 of S. Artemov, arXiv:2403.12272, inside Peano arithmetic: PA proves for all numbers x and y of polynomials
   at once that for the number z of a polynomial PA proves the equation x * y = z. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_inner_polynomials.ML.dev.md. *)
use "mktds/mktds_inner_polynomial_sums.ML";
structure MKTDSInnerProducts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionReflection MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSInnerPolynomials MKTDSInnerPolynomialLaws MKTDSInnerPolynomialSums
    val v = A.variable
    val [xn, xy, xz] = List.map v [F.n_, F.y_, F.z_]
    val [s, t, b, c, w, z, x] = List.map v names7
    val (plus, times, zero) = (A.plus, A.times, A.pa_zero)
    val [f, g, m, r] = List.map V ["f1", "g1", "m1", "r1"]
    val [vf, vg] = List.map Var [f, g]
    fun implied_ q = case q of Node ("Imp", _, [p, q]) => (p, q) | _ => raise MKTDS "implied_"
    fun wrong s = raise MKTDS ("inner products: " ^ s)
  in
    (* ---- a part times x, and times a power ---- *)
    val [first_times_x, next_times_x] =
      [law [] (times (times b w) x, times b (times w x)), law [(once, (times s x, z))] (times (plus s (times b w)) x, plus z (times b (times w x)))]
    val parts_times_x = by_induction [F.y_] (oimp (code_part xy xn) (code_equals_part (next_in in_terms xy) (times_in in_terms (xn, code_x))))
      (fn (hs, before_) => fn [h] => (fn goal => by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q =>
         let val p = hd facts val k = List.last facts val p1 = next_power hs p
         in if i = 2 then part_intro q hs (first_part hs p1 k) (apply hs first_times_x [(b, k), (w, p), (x, x_is_inner)] []) else
            let val p' = List.nth (facts, 1) val (w', s1) = part_sides p'
            in with_part hs (impE (allInE (before_ (smaller hs es s1)) (point hs w')) p') (fn (hs, f, e) =>
                 part_intro q hs (next_part hs p1 f k) (apply hs next_times_x [(s, p'), (b, k), (w, p), (z, f), (x, x_is_inner)] [e])) end end)) | _ =>
                      wrong "parts_times_x")
    fun times_x hs p use = let val (w, s) = part_sides p in with_part hs (impE (at_points parts_times_x [point hs s, point hs w]) p) use end
    val [x_times, next_power_times] = [law [(once, (times s x, z))] (times x s, z), law [(by_x, (times w s, t)), (once, (times t x, z))]
         (times (times w x) s, z)]
    val powers_times_parts = by_induction [F.y_] (oimp (code_power xn) (oimp (code_part code_x xy) (code_equals_part (next_in in_terms xn)
         (times_in in_terms (xn, xy)))))
      (fn (hs, before_) => fn [h, h'] => (fn goal => by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q =>
         if i = 0 then times_x hs h' (fn (hs, f, e) => part_intro q hs f (apply hs x_times [(s, h'), (z, f), (x, x_is_inner)] [e])) else
         let val p = hd facts val (_, s1) = part_sides h'
         in with_part hs (impEs (at_points (before_ (smaller hs es (power_of p))) [point hs s1]) [p, h']) (fn (hs, f, e) => times_x hs f (fn (hs, f', e') =>
              part_intro q hs f' (apply hs next_power_times [(s, h'), (t, f), (w, p), (z, f'), (x, x_is_inner)] [e, e']))) end)) | _ =>
                   wrong "powers_times_parts")

    (* ---- polynomials ---- *)
    (* goal, from |- g is a polynomial: number gets |- (g, m) is a numeral; sum_ gets |- g = s + b, |- (x, s) is a part and |- (b, m) is a numeral *)
    fun by_polynomial goal h number sum_ = case concl h of
        Node (_, _, [_, Var y]) =>
          let val th = opened_fresh h
              fun at e th = move (fn w => put [] w y goal) (sym e) th
              val (p1, p2) = (case concl th of Node (_, _, [p1, p2]) => (p1, p2) | _ => wrong "by_polynomial")
          in orE2 th (with_points_ 1 (assume p1) (fn hs => fn th => number hs th goal))
               (with_points_ 3 (assume p2) (fn hs => fn th => case parts 3 th of
                  [e, p, k] => at e (sum_ hs p k (put [] (case concl e of Node (_, _, [_, u]) => u | _ => wrong "by_polynomial") y goal)) | _ =>
                       wrong "by_polynomial")) end
      | _ => wrong "by_polynomial"
    fun numeral_polynomial hs k =
      let val (q, m) = numeral_sides k val p = polynomial q
      in folded_ p (case body_of p of q as Node (_, _, [q1, q2]) => orI1 q2 (intro_ q1 [point hs m] (fn q => renamed_to q k)) | _ =>
           wrong "numeral_polynomial") end
    fun sum_polynomial hs p k =
      let val (_, s) = part_sides p val (b, m) = numeral_sides k val u = plus_ (s, b) val p' = polynomial u
      in folded_ p' (case body_of p' of Node (_, _, [q1, q2]) => orI2 q1 (intro_ q2 (List.map (point hs) [s, b, m]) (fn q =>
           renamed_to q (andIs [refl u, p, k])))
           | _ => wrong "sum_polynomial") end
    val polynomials_are_inner = all_points [g] (
      let val h = assume (polynomial vg) val hs = [point_of vg]
      in impI (concl h) (by_polynomial (inner vg) h (fn hs' => fn k => fn _ => numeral_is_inner (hs' @ hs) k) (fn hs' => fn p => fn k => fn _ =>
           let val hs = hs' @ hs in inner_by hs [inner_of hs p, numeral_is_inner hs k] (plus_ (#2 (part_sides p), #1 (numeral_sides k))) end)) end)
    fun polynomial_term hs h = case concl h of Node (_, _, [_, g]) => impE (allInE polynomials_are_inner (point hs g)) h | _ => wrong "polynomial_term"

    (* ---- a power, a part and a numeral times a polynomial ---- *)
    val [power_times_numeral, power_times_sum] = [law [] (times w c, times c w), law [(once, (times w s, z))] (times w (plus s b), plus z (times b w))]
    val powers_times_polynomials = all_points [f, g] (
      let val (p, h) = (assume (power vf), assume (polynomial vg)) val hs = List.map point_of [vf, vg]
      in impIs [concl p, concl h] (by_polynomial (equals_part vf (times_ (vf, vg))) h
           (fn hs' => fn k => fn q => let val hs = hs' @ hs in part_intro q hs (first_part hs p k) (apply hs power_times_numeral [(w, p), (c, k)] []) end)
           (fn hs' => fn p' => fn k => fn q => let val hs = hs' @ hs val (_, s1) = part_sides p'
              in with_part hs (impEs (at_points powers_times_parts [hd (List.drop (hs, length hs')), point hs s1]) [p, p']) (fn (hs, f, e) =>
                   part_intro q hs (next_part hs p f k) (apply hs power_times_sum [(s, p'), (b, k), (w, p), (z, f)] [e])) end)) end)
    val [first_times, more_terms, next_times] =
      [law [(by_b, (times w x, s)), (once, (times s b, z))] (times (times b w) x, z),
       law [(once, (times s x, c)), (once, (plus (plus c (times zero w)) t, z))] (plus (times s x) t, z),
       law [(by_b, (times w x, t)), (once, (times t b, c)), (once, (plus (times s x) c, z))] (times (plus s (times b w)) x, z)]
    val parts_times_polynomials = by_induction [F.y_, F.z_] (oimp (code_part xy xn) (oimp (code_polynomial xz)
         (code_equals_part xy (times_in in_terms (xn, xz)))))
      (fn (hs, before_) => fn [h, h'] => (fn goal => by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q =>
         let
           val p = hd facts val k = List.last facts
           val (w', (b', m')) = (power_of p, numeral_sides k)
           val g' = (case concl h' of Node (_, _, [_, g]) => g | _ => wrong "parts_times_polynomials")
           val gt = polynomial_term hs h'
         in with_part hs (impEs (at_points powers_times_polynomials [point hs w', point hs g']) [p, h']) (fn (hs, f0, e0) =>
              with_part hs (impEs (at_points multiples_of_parts (List.map (point hs) [#2 (part_sides f0), w', b', m'])) [f0, k]) (fn (hs, f2, e2) =>
                if i = 2 then part_intro q hs f2 (apply hs first_times [(s, f0), (b, k), (w, p), (z, f2), (x, gt)] [e0, e2]) else
                let val p' = List.nth (facts, 1) val (w1, s1) = part_sides p'
                in with_part hs (impEs (at_points (before_ (smaller hs es s1)) [point hs w1, point hs g']) [p', h']) (fn (hs, f1, e1) =>
                     let val f1' = next_part hs p f1 zero_is_numeral                           (* z1 + 0 * w: a part for w, from the part z1 for w * x *)
                     in with_part hs (impEs (at_points sums_of_parts (List.map (point hs) [#2 (part_sides f1'), w', #2 (part_sides f2)]))
                          [f1', f2]) (fn (hs, f, e) =>
                          let val e3 = apply hs more_terms [(s, p'), (c, f1), (w, p), (t, f2), (z, f), (x, gt)] [e1, e]
                          in part_intro q hs f (apply hs next_times [(s, p'), (b, k), (w, p), (t, f0), (c, f2), (z, f), (x, gt)] [e0, e2, e3]) end) end) end))
                               end))
         | _ => wrong "parts_times_polynomials")
    fun polynomial_intro q hs h e = case concl h of
        Node (_, _, [_, z]) => folded_ q (intro_ (body_of q) [point hs z] (fn q => renamed_to q (andI2 h e))) | _ => wrong "polynomial_intro"
    val numeral_times_sum = law [(once, (times s c, z)), (once, (times c b, t))] (times c (plus s b), plus z t)
    val numerals_times_polynomials = all_points [r, m, g] (                     (* (r, m) is a numeral, g a polynomial *)
      let val (k, h) = (assume (numeral (Var r) (Var m)), assume (polynomial vg)) val hs = List.map (point_of o Var) [r, m, g]
      in impIs [concl k, concl h] (by_polynomial (equals_polynomial (times_ (Var r, vg))) h
           (fn hs' => fn k' => fn q => numeral_product (hs' @ hs) k k' (fn (hs, k2, e) => polynomial_intro q hs (numeral_polynomial hs k2) e))
           (fn hs' => fn p => fn k' => fn q => let val hs = hs' @ hs val (w1, s1) = part_sides p
              in with_part hs (impEs (at_points multiples_of_parts (List.map (point hs) [s1, w1, Var r, Var m])) [p, k]) (fn (hs, f, e1) =>
                   numeral_product hs k k' (fn (hs, k2, e2) => polynomial_intro q hs (sum_polynomial hs f k2)
                     (apply hs numeral_times_sum [(s, p), (c, k), (b, k'), (z, f), (t, k2)] [e1, e2]))) end)) end)
    val [sum_and_numeral, sum_and_sum] =
      [law [(once, (times s x, z)), (once, (times b x, c))] (times (plus s b) x, plus z c),
       law [(once, (times s x, z)), (once, (plus z t, w))] (plus (times s x) (plus t c), plus w c)]
    val sums_times = law [(once, (times b x, t)), (once, (plus (times s x) t, z))] (times (plus s b) x, z)
    (* in h: for all numbers f and g of polynomials PA proves f * g = z for the number z of a polynomial *)
    val products_of_polynomials = all_points [f, g] (
      let val (h1, h2) = (assume (polynomial vf), assume (polynomial vg)) val hs = List.map point_of [vf, vg]
          fun numeral_times hs k = let val (r, m) = numeral_sides k in impEs (at_points numerals_times_polynomials [point hs r, point hs m, point hs vg])
               [k, h2] end
          val gt = polynomial_term hs h2
      in impIs [concl h1, concl h2] (by_polynomial (equals_polynomial (times_ (vf, vg))) h1
           (fn hs' => fn k => fn q => renamed_to q (numeral_times (hs' @ hs) k))
           (fn hs' => fn p => fn k => fn q => let val hs = hs' @ hs val (w1, s1) = part_sides p
              in with_part hs (impEs (at_points parts_times_polynomials (List.map (point hs) [s1, w1, vg])) [p, h2]) (fn (hs, f, e1) =>
                   with_points_ 1 (opened_fresh (numeral_times hs k)) (fn hz => fn th =>
                     let val hs = hz @ hs val (h3, e2) = (andE1 th, andE2 th)
                         val z2 = element (hd hz)
                         val goal = imp (equal_ (times_ (#1 (numeral_sides k), vg)) z2) q
                     in impE (by_polynomial goal h3
                          (fn hs' => fn k' => fn goal => let val hs = hs' @ hs val (p2, q) = implied_ goal val e2 = assume p2 in impI (concl e2)
                             (polynomial_intro q hs (sum_polynomial hs f k') (apply hs sum_and_numeral [(s, p), (b, k), (x, gt), (z, f), (c, k')]
                                  [e1, e2])) end)
                          (fn hs' => fn p' => fn k' => fn goal => let val hs = hs' @ hs val (p2, q) = implied_ goal val e2 = assume p2
                               val s2 = #2 (part_sides p')
                             in with_part hs (impEs (at_points sums_of_parts (List.map (point hs) [#2 (part_sides f), X, s2])) [f, p']) (fn (hs, f', e3) =>
                                  let val e4 = apply hs sum_and_sum [(s, p), (x, gt), (z, f), (t, p'), (w, f'), (c, k')] [e1, e3]
                                      val total = sum_polynomial hs f' k'
                                      val t2 = polynomial_term hs (sum_polynomial hs p' k')
                                  in impI (concl e2) (polynomial_intro q hs total
                                       (apply hs sums_times [(s, p), (b, k), (x, gt), (t, t2), (z, polynomial_term hs total)] [e2, e4])) end) end)) e2 end))
                                            end)) end)
  end
end;
