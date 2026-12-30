(* Co-necessitation: its certificate and its derivations. *)
use "mktd1/library/incompleteness.ML";
use "mktd1/library/unique_members.ML";

(* axm_meta_conecessitation:
   Co-necessitation rule for the non-r.e. theory of the intended model F *)
val def_meta_conecessitation_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_general_definition {
      name = "axm_meta_conecessitation",
      bound_vars = [vGamma, vphi],
      body = fn [gGamma, gphi] =>
        let
          val localctx = EVar gGamma
          val empctx = Ctx_EQuote (XCtx [])
          val inner_stmt =
            EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpFau), localctx, EVar gphi))) (* D1 (PLAN_7): 'phi : Fm' stands bare in a slot *)
            )))
          val ant =
            EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpFau), empctx, Fm_EQuote inner_stmt)))
            )))
          val kon = inner_stmt
        in
          Fora (TyVariable_id (gGamma, TCtx))
            (Fora (TyVariable_id (gphi, TTruth_Expression))
              (EInject (HP (TpImpl (ant, kon)))))
        end
       | _ => raise (excErr "axm_meta_conecessitation: bound_vars mismatch")
    }
  end;

fun conecessitation_def_entry_fm () : Truth.Expression =
  PedestalDefinitions.def_formula def_meta_conecessitation_cert;

fun conecessitation_def_entry_show () = (
  let
    open GlobVar
    val show_types_saved = !show_types
    val _ = (show_types := (!demo_show_types))
    val f : Truth.Expression = conecessitation_def_entry_fm ()
    val _ = Truth.Expression.show f
    val _ = print_endl ""
    val _ = print_endl (
      "If a formula < " ^ s_fau ^ "," ^ s_context_variable ^ s_derives ^ sphi ^ "> is derived in " ^ s_fau ^ " from the empty context, then the formula " ^ sphi ^ " is derived in " ^ s_fau ^ " from the context " ^ s_context_variable ^ "."
    )
    val _ = (show_types := show_types_saved)
  in
    ()
  end
);

structure IncompletenessMKTD1APedestal = IncompletenessMKTD1APedestalFn(
  struct
    type truth_expression = Truth.Expression
    type pedestal_thm = Thm

    fun verify_pedestal_thm (th : Thm) : bool = proved_twice th

    val fm_4_03 = conecessitation_def_entry_fm

    fun build_thm_4_03 () =
      let open GlobVar in
        Thm.PedestalDef def_meta_conecessitation_cert [
          vGamma, vphi
        ]
      end

    (* Multi-step 07_theorems.ML sequent derivations *)
    fun build_sequent_4_03 () =
      let
        val th_top = A13 ectx
        val th_omnis = Omnis th_top
      in
        Credo th_omnis
      end

    fun build_sequent_4_04 () =
      forall_exists_unique_to_at_most_one_thm ()

    fun build_sequent_4_05 () =
      exists_unique_member_def_thm ()

  end
);

val thm_4_03_meta_conecessitation : Thm = IncompletenessMKTD1APedestal.thm_4_03_meta_conecessitation;
val opt_prf_4_03 : Thm option = SOME thm_4_03_meta_conecessitation;

fun conecessitation_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_03;

val _ = mute ();
