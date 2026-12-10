(**
  program/types/family_models.ML

  3.40 thm_sigma_model, proved in MKTD1 (and a load-time check of the 3.41 thm_pi_predicate_model witness).

  [WHY] 3.40 thm_sigma_model and 3.41 thm_pi_predicate_model used to be closed bodies emitted by KernelDefinitions.new_general_definition,
  i.e. unchecked postulates (allowlist in newchecker/06_definitions.ML).  They are object-level
  statements, so they are ordinary theorems; since 2026-11-28 they are plain entry formulas and
  their names are no longer in the allowlist:

    3.40 thm_sigma_model  forall B x y. Fam(B) --> ((x in Dom B /\ y in B(x)) <-> (x, y) in Sigma(B)),
          Sigma(B) = {s | exists a b. s = (a, b) /\ a in Dom B /\ b in B(a)}.
          (->) x, y are sets (members), so (x, y) is a set (thm_dunaev_pair_set) and
               comprehension applies with a := x, b := y.
          (<-) comprehension gives a, b with (x, y) = (a, b); Dunaev pair injectivity
               (thm_dunaev_opair_injective) gives x = a, y = b.
    3.41 thm_pi_predicate_model  forall B f. (Fam B /\ Fam f /\ Dom f = Dom B /\ forall u in Dom B. f(u) in B(u))
                      --> forall x in Dom B. f(x) in B(x)
          (the conclusion is the last hypothesis with the bound variable renamed u -> x);
          proved earlier, thm_3_39_pi_predicate_model (universe_definitions.ML, section 14).

  The 3.40 thm_sigma_model statement is taken from the entry formula, so the proved statement and the entry
  formula are the same expression; both are checked again below.
**)

structure FamilyModels =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit

  exception FamilyModelsError of string
  fun err s = raise FamilyModelsError s

  (* phi[w/v] for a variable w *)
  fun substv w v phi =
    case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of
        SOME h => h
      | NONE => err "substv"
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"

  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  val pair_set_l = EqSubst.freshen thm_dunaev_pair_set

  (* ---------------- 3.40 thm_sigma_model ---------------- *)
  val tgt_38 = sigma_model_def_entry_fm ()
  val th_3_38 =
    let
      val (vB', f1) = dest_fora tgt_38
      val (vx', f2) = dest_fora f1
      val (vy', f3) = dest_fora f2
      val (famB, iff) = dest_impl f3
      val (L, R) = dest_iff iff
      val (inX, inY) = dest_and L
      val (pxy, Sig) = dest_in R
      val (x, _) = dest_in inX
      val (y, _) = dest_in inY
      val gl = [famB]
      (* -> *)
      val th_fwd =
        let
          val g1 = L :: gl
          val th_L = hyp g1 L
          val th_x = andE1 th_L
          val th_y = andE2 th_L
          val th_pset = use (allE pair_set_l [x, y]) (andI (in_set th_x) (in_set th_y))
          val th_k = kappa_iff Sig pxy
          val (_, rk) = dest_iff (concl th_k)
          val (_, phi_s) = dest_and rk
          val (va', phi_a) = dest_ex phi_s
          val phi_x = substv vx' va' phi_a
          val (vb', phi_b) = dest_ex phi_x
          val phi_xy = substv vy' vb' phi_b
          val th_body =
            case phi_xy of
                EInject (HP (TpAnd (_, _))) => andI (eqRefl g1 pxy) th_L
              | _ => err "3.40 thm_sigma_model body"
          val _ = if concl th_body = phi_xy then () else err "3.40 thm_sigma_model witness shape"
          val th_ex = exI phi_s x (exI phi_x y th_body)
        in
          impI (bwd th_k (andI th_pset th_ex))
        end
      (* <- *)
      val th_bwd =
        let
          val g2 = R :: gl
          val th_ex = andE2 (fwd (kappa_iff Sig pxy) (hyp g2 R))
          val w1 = DefGen.fresh_var ()
          val w2 = DefGen.fresh_var ()
        in
          impI
            (exE_as w1 th_ex (fn h1 =>
               let
                 val g3 = h1 :: g2
               in
                 exE_as w2 (hyp g3 h1) (fn h2 =>
                   let
                     val g4 = h2 :: g3
                     val th_h = hyp g4 h2
                     val th_eq = andE1 th_h
                     val th_a = andE1 (andE2 th_h)
                     val th_b = andE2 (andE2 th_h)
                     val (_, pab) = dest_eq (concl th_eq)
                     val (ta, tb) = case pab of EInject h__ => (case destCHOPair h__ of SOME (p, q) => (p, q) | NONE => err "3.40 thm_sigma_model pair") | _ => err "3.40 thm_sigma_model pair"
                     val th_inj = use (allE opair_inj_l [x, y, ta, tb]) th_eq
                     val th_xa = andE1 th_inj
                     val th_yb = andE2 th_inj
                     val (_, valBx) = dest_in inY
                     val th_x = rw (eqSym th_xa) inX th_a
                     (* b in B(a)  ~>  y in B(a)  ~>  y in B(x) *)
                     val (_, valBa) = dest_in (concl th_b)
                     val th_y1 = rw (eqSym th_yb) (In y valBa) th_b
                     val th_y = rw (eqSym th_xa) (In y valBx) th_y1
                   in
                     andI th_x th_y
                   end)
               end))
        end
      val th_iff = DefGen.iff_intro th_fwd th_bwd
    in
      allI vB' (allI vx' (allI vy' (impI th_iff)))
    end

in
  val thm_3_38_sigma_model : Thm = th_3_38
  val _ = if DefGen.concl th_3_38 = tgt_38 then () else err "3.40 thm_sigma_model: statement differs from the entry formula"
  val _ = if DefGen.concl thm_3_39_pi_predicate_model = pi_predicate_model_def_entry_fm () then ()
          else err "3.41 thm_pi_predicate_model: thm_3_39_pi_predicate_model differs from the entry formula"
end
end;

val thm_3_38_sigma_model = DefGen.verify "lem_sigma_model" FamilyModels.thm_3_38_sigma_model;
val _ = print "FamilyModels: 3.40 thm_sigma_model verified (checkPipeline + slow_check); 3.41 thm_pi_predicate_model witness matches its entry.\n";
