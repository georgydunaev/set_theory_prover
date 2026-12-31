(* program/mktds/mktds_invariant_assignments.ML: assignments of a complete extension that give one value to each name, and assignments that agree outside
   one name. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   isFunctionalIn(h, e): e gives exactly one value to each point. agreeOutside(h, e, f, y): e and f give the same to each point other than y.
   sameAssignment(h, e, f): e and f give the same to each point. *)
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_assignments.ML";
structure MKTDSInvariantAssignments =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionNumerals MKTDSExtensionSets MKTDSExtensionAssignments
    val names_ as [e, f, g, e', f', y, z, m, w, v] = List.map V ["e'", "f'", "g'", "e2", "f2", "y'", "y2", "m'", "w'", "v'"]
    val [ve, vf, vg, ve', vf', vy, vz, vm, vw, vv] = List.map Var names_
    val [he, hf, hg, he', hf', hy, hz, hm, hw, hv] = List.map (point_of o Var) names_
    val [xq, xu, xk] = List.map A.variable [F.v4, F.u_, F.v3]
    fun code_same (e, f) = code_iff (code_assigns e xq xu) (code_assigns f xq xu)
  in
    (* [WHY] The reading of a formula f(x, y, ...) of variables is proved once for all environments: made anew at each place where an induction speaks of the
       formula, it takes most of the time. The atom for f must be there. *)
    fun read_once f =
      let
        val old = (case List.find (fn (g, _) => g = f) (!R.atoms) of SOME (_, prove) => prove | NONE => raise MKTDS "read_once")
        val table = ref [] : (expr list * (expr list * thm)) list ref
        fun name_in u = case u of Node ("code_var", _, [x]) => SOME x | _ => NONE
        fun distinct [] = [] | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)
        fun general us =
          case List.find (fn (us', _) => us = us') (!table) of
            SOME (_, found) => found
          | NONE =>
              let
                val xs = distinct (List.mapPartial name_in us)
                val sv = V "s"
                val hs = assume (R.assignment (Var sv))
                val ns = List.map (fn _ => fresh ()) xs
                val values = ListPair.map (fn (x, n) => (x, (assume (eq (MKTDSArithmeticModel.row (Var sv) x) (Var n)), point_of (Var n)))) (xs, ns)
                val th = old {hs = hs, values = values, depth = 0} us
                val th = all_points ns (allI sv (impIs (concl hs :: List.map (fn (_, (e, _)) => concl e) values) th))
              in table := (us, (xs, th)) :: !table; (xs, th) end
        fun new (env : R.environment) us =
          if List.exists (fn u => name_in u = NONE) us then old env us else
            let val (xs, th) = general us
                val found = List.map (R.value_in env) xs
            in impEs (allE (R.assignment_name (#hs env)) (at_points th (List.map #2 found))) (#hs env :: List.map #1 found) end
      in R.atoms := (f, new) :: !R.atoms end

    (* ---- the formulas ----
       They bind v4, u_ and v3, so that no argument may have these. *)
    val () = define_said ("code_functional", "isFunctionalIn", ["e'"],
          A.forall F.v4 (R.exists F.u_ (A.forall F.v3 (code_iff (code_assigns ve xq xk) (A.equal xk xu)))))
    val () = define_said ("code_agree_outside", "agreeOutside", ["e'", "f'", "y'"],
          A.forall F.v4 (A.forall F.u_ (oimp (oneg (A.equal xq vy)) (code_same (ve, vf)))))
    val () = define_said ("code_same_assignment", "sameAssignment", ["e'", "f'"], A.forall F.v4 (A.forall F.u_ (code_same (ve, vf))))
    val () = List.app read_once ["code_functional", "code_agree_outside", "code_same_assignment"]
    fun code_functional e = sy "code_functional" [e]
    fun code_agree_outside (e, f, y) = sy "code_agree_outside" [e, f, y]
    fun code_same_assignment (e, f) = sy "code_same_assignment" [e, f]
    fun functional e = sy "isFunctionalIn" [vh_, e]
    fun agree_outside (e, f, y) = sy "agreeOutside" [vh_, e, f, y]
    fun same_assignment (e, f) = sy "sameAssignment" [vh_, e, f]

    (* ---- the definitions at given points ---- *)
    fun gives (e, y, m) = all_in v points (iff (assigns e y vv) (eq vv m))               (* e gives exactly m to y *)
    fun says_of p hs = let val h = assume p in (h, List.foldl (fn (h, th) => allInE th h) (opened_fresh h) hs) end
    (* |- p, from: |- what p says of the points q and u, for |- q, u in points *)
    fun for_all_pairs p prove =
      let val (hq, hu) = (new_point (), new_point ())
      in folded_ p (allInI (name_of hq) points (allInI (name_of hu) points (prove hq hu))) end
    val functional_gives =                 (* some m is what e gives to y *)
      let val (h, th) = says_of (functional ve) [hy]
          val goal = ex_in m points (gives (ve, vy, vm))
      in all_points [e, y] (impI (concl h) (renamed_to goal th)) end
    val functional_by_values =             (* e is functional if it gives exactly one value to each y *)
      let val h = assume (all_in y points (ex_in m points (gives (ve, vy, vm))))
      in all_points [e] (impI (concl h) (folded_ (functional ve) h)) end
    val agree_outside_at =
      let val (h, th) = says_of (agree_outside (ve, vf, vy)) [hz, hv] in all_points [e, f, y, z, v] (impI (concl h) th) end
    val same_assignment_at =
      let val (h, th) = says_of (same_assignment (ve, vf)) [hy, hv] in all_points [e, f, y, v] (impI (concl h) th) end
    val updates_at =
      let val (h, th) = says_of (updates (vf, ve, vy, vm)) [hz, hv] in all_points [f, e, y, m, z, v] (impI (concl h) th) end

    (* ---- assignments that give one value ---- *)
    val nothing_assigned_is_functional =
      let val th = some_member (ex_in m points (gives (nothing_assigned, vy, vm))) zero_point
                (allInI v points (at_points nothing_assigned_gives_zero [hy, hv]))
      in impE (at_points functional_by_values [point [] nothing_assigned]) (allInI y points th) end
    val u_ = assume (updates (vf, ve, vy, vm))
    val updates_give =                     (* f gives exactly m to y *)
      all_points [f, e, y, m, v] (impI (concl u_)
        (by [impE (at_points updates_at [hf, he, hy, hm, hy, hv]) u_, refl vy] (iff (assigns vf vy vv) (eq vv vm))))
    val updates_keep =                     (* and to each other point what e gives *)
      let val no = assume (neg (eq vz vy))
      in all_points [f, e, y, m, z, v] (impIs [concl u_, concl no]
           (by [impE (at_points updates_at [hf, he, hy, hm, hz, hv]) u_, no] (iff (assigns vf vz vv) (assigns ve vz vv)))) end
    val updates_are_functional =
      let
        val h = assume (functional ve)
        val goal = ex_in w points (gives (vf, vz, vw))
        val at_z = two_cases (eq vz vy)
          (fn e_ => some_member goal hm (allInI v points (move (fn x => iff (assigns vf x vv) (eq vv vm)) (sym e_)
                (impE (at_points updates_give [hf, he, hy, hm, hv]) u_))))
          (fn no => cut_members (impE (at_points functional_gives [he, hz]) h, fn (hk, th) =>
                some_member goal hk (allInI v points (by [allInE th hv, impEs (at_points updates_keep [hf, he, hy, hm, hz, hv]) [u_, no]]
                  (iff (assigns vf vz vv) (eq vv (element hk)))))))
        val th = impE (at_points functional_by_values [hf]) (renamed_to (all_in y points (ex_in m points (gives (vf, vy, vm)))) (allInI z points at_z))
      in all_points [f, e, y, m] (impIs [concl h, concl u_] th) end
    val same_assignment_is_functional =
      let
        val (h, s) = (assume (functional ve), assume (same_assignment (ve, vf)))
        val goal = ex_in m points (gives (vf, vy, vm))
        val at_y = cut_members (impE (at_points functional_gives [he, hy]) h, fn (hk, th) =>
              some_member goal hk (allInI v points (by [allInE th hv, impE (at_points same_assignment_at [he, hf, hy, hv]) s] (iff (assigns vf vy vv) (eq vv (element hk))))))
      in all_points [e, f] (impIs [concl h, concl s] (impE (at_points functional_by_values [hf]) (allInI y points at_y))) end

    (* ---- assignments that agree outside y ---- *)
    val h_agree = assume (agree_outside (ve, vf, vy))
    val h_same = assume (same_assignment (ve, vf))
    fun agree_at (e, f, y) h hq hu = impE (at_points agree_outside_at [e, f, y, hq, hu]) h
    fun update_at (f, e, y, m) h hq hu = impE (at_points updates_at [f, e, y, m, hq, hu]) h
    (* |- p <-> q as the conclusion, from facts *)
    fun outside (e, f, y) facts = for_all_pairs (agree_outside (e, f, y)) (fn hq => fn hu =>
          let val (q, u) = (element hq, element hu) in by (facts hq hu) (imp (neg (eq q y)) (iff (assigns e q u) (assigns f q u))) end)
    fun everywhere (e, f) facts = for_all_pairs (same_assignment (e, f)) (fn hq => fn hu =>
          let val (q, u) = (element hq, element hu) in by (facts hq hu) (iff (assigns e q u) (assigns f q u)) end)
    val agree_symmetric = all_points [e, f, y] (impI (concl h_agree) (outside (vf, ve, vy) (fn hq => fn hu => [agree_at (he, hf, hy) h_agree hq hu])))
    val agree_transitive =
      let val h2 = assume (agree_outside (vf, vg, vy))
      in all_points [e, f, g, y] (impIs [concl h_agree, concl h2]
           (outside (ve, vg, vy) (fn hq => fn hu => [agree_at (he, hf, hy) h_agree hq hu, agree_at (hf, hg, hy) h2 hq hu]))) end
    val updates_agree = all_points [f, e, y, m] (impI (concl u_) (outside (ve, vf, vy) (fn hq => fn hu => [update_at (hf, he, hy, hm) u_ hq hu])))
    val same_assignment_symmetric = all_points [e, f] (impI (concl h_same) (everywhere (vf, ve) (fn hq => fn hu => [impE (at_points same_assignment_at [he, hf, hq, hu]) h_same])))
    val same_assignment_agrees = all_points [e, f, y] (impI (concl h_same) (outside (ve, vf, vy) (fn hq => fn hu => [impE (at_points same_assignment_at [he, hf, hq, hu]) h_same])))
    (* e2, f2: e and f with the value m for z *)
    val (u1, u2) = (assume (updates (ve', ve, vz, vm)), assume (updates (vf', vf, vz, vm)))
    val updates_keep_agreement = all_points [e, f, y, z, m, e', f'] (impIs [concl h_agree, concl u1, concl u2]
          (outside (ve', vf', vy) (fn hq => fn hu => [agree_at (he, hf, hy) h_agree hq hu, update_at (he', he, hz, hm) u1 hq hu, update_at (hf', hf, hz, hm) u2 hq hu])))
    val updates_keep_sameness = all_points [e, f, z, m, e', f'] (impIs [concl h_same, concl u1, concl u2]
          (everywhere (ve', vf') (fn hq => fn hu => [impE (at_points same_assignment_at [he, hf, hq, hu]) h_same, update_at (he', he, hz, hm) u1 hq hu, update_at (hf', hf, hz, hm) u2 hq hu])))
    val updates_at_same_name =             (* z = y: both forget where e and f differ *)
      let val (u1, u2) = (assume (updates (ve', ve, vy, vm)), assume (updates (vf', vf, vy, vm)))
      in all_points [e, f, y, m, e', f'] (impIs [concl h_agree, concl u1, concl u2] (everywhere (ve', vf') (fn hq => fn hu =>
           [agree_at (he, hf, hy) h_agree hq hu, update_at (he', he, hy, hm) u1 hq hu, update_at (hf', hf, hy, hm) u2 hq hu]))) end
    val update_keeps_gives =               (* f gives exactly w to y, and z is not y: so does f2 *)
      let val (h, no) = (assume (gives (vf, vy, vw)), assume (neg (eq vz vy)))
          val no' = notI (eq vy vz) (notE no (sym (assume (eq vy vz))))
          val th = by [allInE h hv, impEs (at_points updates_keep [hf', hf, hz, hm, hy, hv]) [u2, no']] (iff (assigns vf' vy vv) (eq vv vw))
      in all_points [f, y, w, z, m, f'] (impIs [concl h, concl u2, concl no] (allInI v points th)) end
  end
end;
