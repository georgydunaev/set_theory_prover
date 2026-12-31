(* program/mktds/mktds_inner_polynomial_sums.ML: in a complete extension: PA proves that a sum of two parts of polynomials for one power, and a multiple of
   such a part, is equal to such a part. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_inner_polynomials.ML.dev.md. *)
use "mktds/mktds_inner_polynomial_laws.ML";
structure MKTDSInnerPolynomialSums =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionAssignments MKTDSInnerPolynomials MKTDSInnerPolynomialLaws
    val v = A.variable
    val [xn, xy, xz, xx] = List.map v [F.n_, F.y_, F.z_, F.x_]
    val names7 = List.take (law_names, 7)
    val [s, t, b, c, w, z, x] = List.map v names7
    val (plus, times, equal, zero) = (A.plus, A.times, A.equal, A.pa_zero)
    fun wrong s = raise MKTDS ("inner polynomial sums: " ^ s)
  in
    val names7 = names7
    (* |- PA proves for all names7: the premises --> l = r. Each premise comes with the factor by which it is multiplied, in the points for names7 *)
    fun law premises_ (l, r) =
      let val c = List.foldr (fn ((_, (l, r)), q) => oimp (equal l r) q) (equal l r) premises_
      in provable_theorem (by_points (code_all_ names7 c) (fn q => walk 7 q (fn hs => fn p => given_premises p (fn es => fn q => case q of
           Node (_, _, [l, r]) => combine hs (ListPair.map (fn ((factor, _), e) => (factor (List.map element hs), e)) (premises_, es)) (l, r) | _ =>
                raise MKTDS "law")))) end
    fun once _ = one_
    val [by_s, by_t, by_b, by_c, by_w, by_z, by_x] = List.tabulate (7, fn i => fn us => List.nth (us, i))
    (* ---- what is known of the parts ---- *)
    fun inner_of hs h = case concl h of
        Node ("isNumeralIn", _, _) => numeral_is_inner hs h
      | Node (_, _, [_, Node (_, _, [_, _, Node ("point_pair", _, _)])]) => andE1 (part_is_inner hs h)
      | _ => power_is_inner hs h
    fun numeral_sides k = case concl k of Node (_, _, [_, Node (_, _, [_, q, m])]) => (q, m) | _ => wrong "numeral_sides"
    fun power_of p = case concl p of Node (_, _, [_, Node (_, _, [_, _, w])]) => w | _ => wrong "power_of"
    fun formed_by i hs us ths = impEs (at_points (List.nth (formed_by_rules, i)) (List.map (point hs) us)) ths
    fun next_power hs p = formed_by 1 hs [power_of p] [p]
    fun first_part hs p k = let val (a, m) = numeral_sides k in formed_by 2 hs [power_of p, a, m] [p, k] end              (* a * w *)
    fun next_part hs p p' k =                                                                                             (* s + b * w *)
      let val (_, s) = part_sides p' val (b, m) = numeral_sides k in formed_by 3 hs [power_of p, s, b, m] [p, p', k] end
    val first_power = formed_by 0 [] [] []
    (* the numeral of the sum or product of the numbers of two numerals: use gets the points of its number and of it, |- it is this, |- the equation *)
    fun numeral_by (f, th) hs k k' use =
      let val ((q, m), (r, n)) = (numeral_sides k, numeral_sides k')
          val hm = point hs (f m n)
      in cut_members (at_points numerals_exist [hm], fn (hc, kc) =>
           use (hc :: hm :: hs, kc, impEs (at_points th [point hs n, point hs m, point hs q, point hs r, hc]) [k, k', kc])) end
    val numeral_sum = numeral_by (sum, sums_are_provable)
    val numeral_product = numeral_by (product, products_are_provable)
    fun part_intro q hs f e = folded_ q (intro_ (body_of q) [point hs (#2 (part_sides f))] (fn q => renamed_to q (andI2 f e)))
    fun with_part hs h use = with_points_ 1 (opened_fresh h) (fn hz => fn th => use (hz @ hs, andE1 th, andE2 th))
    fun smaller hs es s = let val e = hd es val t = (case concl e of Node (_, _, [_, t]) => t | _ => wrong "smaller")
      in (point hs s, move (less s) (sym e) (O.less_by [] (s, t))) end

    (* ---- sums and multiples of parts, for one power w ---- *)
    val laws_for_sums =
      [law [(by_w, (plus b c, x))] (plus (times b w) (times c w), times x w),
       law [(by_w, (plus b c, x))] (plus (times b w) (plus s (times c w)), plus s (times x w)),
       law [(by_w, (plus b c, x))] (plus (plus s (times b w)) (times c w), plus s (times x w)),
       law [(once, (plus s t, z)), (by_w, (plus b c, x))] (plus (plus s (times b w)) (plus t (times c w)), plus z (times x w))]
    (* s, t, b, c, w, z, x; [WHY] a law has all seven names, so a term that it does not need is given as 0 *)
    val zero_term = numeral_is_inner [] zero_is_numeral
    fun apply hs law qs ths =
      let fun at y = case List.find (fn (y', _) => y' = y) qs of SOME (_, h) => (case concl h of Node ("isInnerTermIn", _, _) => h | _ => inner_of hs h)
           | NONE => zero_term
      in by_law hs law (List.map at [s, t, b, c, w, z, x]) ths end
    val sums_of_parts = by_induction [F.y_, F.z_] (oimp (code_part xy xn) (oimp (code_part xy xz) (code_equals_part xy (plus_in in_terms (xn, xz)))))
      (fn (hs, before_) => fn [h1, h2] => (fn goal => by_cases hs goal h1 (fn i => fn hs => fn es => fn facts => fn q =>
         by_cases hs q h2 (fn j => fn hs => fn _ => fn facts' => fn q =>
           let val p = hd facts
               val (k1, k2) = (List.last facts, List.last facts')
           in numeral_sum hs k1 k2 (fn (hs, k, e) => case (i, j) of
                (2, 2) => part_intro q hs (first_part hs p k) (apply hs (List.nth (laws_for_sums, 0)) [(b, k1), (c, k2), (w, p), (x, k)] [e])
              | (2, 3) => let val p' = List.nth (facts', 1) in part_intro q hs (next_part hs p p' k)
                            (apply hs (List.nth (laws_for_sums, 1)) [(s, p'), (b, k1), (c, k2), (w, p), (x, k)] [e]) end
              | (3, 2) => let val p' = List.nth (facts, 1) in part_intro q hs (next_part hs p p' k)
                            (apply hs (List.nth (laws_for_sums, 2)) [(s, p'), (b, k1), (c, k2), (w, p), (x, k)] [e]) end
              | _ => let val (p1, p2) = (List.nth (facts, 1), List.nth (facts', 1))
                         val (w', s1) = part_sides p1
                         val th = impEs (at_points (before_ (smaller hs es s1)) [point hs w', point hs (#2 (part_sides p2))]) [p1, p2]
                     in with_part hs th (fn (hs, f, e') => part_intro q hs (next_part hs p f k)
                          (apply hs (List.nth (laws_for_sums, 3)) [(s, p1), (t, p2), (b, k1), (c, k2), (w, p), (z, f), (x, k)] [e', e])) end) end))) | _ =>
                               wrong "sums_of_parts")
    val laws_for_multiples =
      [law [(by_w, (times b c, x))] (times (times b w) c, times x w),
       law [(once, (times s c, z)), (by_w, (times b c, x))] (times (plus s (times b w)) c, plus z (times x w))]
    val multiples_of_parts = by_induction [F.y_, F.z_, F.x_] (oimp (code_part xy xn) (oimp (code_numeral xz xx)
         (code_equals_part xy (times_in in_terms (xn, xz)))))
      (fn (hs, before_) => fn [h, k2] => (fn goal => by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q =>
         let val p = hd facts val k1 = List.last facts
         in numeral_product hs k1 k2 (fn (hs, k, e) =>
              if i = 2 then part_intro q hs (first_part hs p k) (apply hs (hd laws_for_multiples) [(b, k1), (c, k2), (w, p), (x, k)] [e]) else
              let val p' = List.nth (facts, 1) val (w', s1) = part_sides p' val (r, m) = numeral_sides k2
                  val th = impEs (at_points (before_ (smaller hs es s1)) (List.map (point hs) [w', r, m])) [p', k2]
              in with_part hs th (fn (hs, f, e') => part_intro q hs (next_part hs p f k)
                   (apply hs (List.last laws_for_multiples) [(s, p'), (b, k1), (c, k2), (w, p), (z, f), (x, k)] [e', e])) end) end)) | _ =>
                        wrong "multiples_of_parts")
  end
end;
