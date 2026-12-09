(**
  tests/sml_slices/slice_b_subst.ML
  Standalone polyc Test Entrypoint -- Slice B (00_preamble .. 04_subst)
  Verifies:
    - Free-variable detection (Truth_Expression_isFree, Class_Expression_isFree)
    - Capture-avoiding substitution (Truth_Expression_subst)
    - Type-qualified Fm.IFV, Ctx.IFV, and Fm.FFI printing & AST invariants (Fact 8)
**)

fun assertSliceB (label: string) (ok: bool) : unit =
  if ok then
    print ("[SLICE_B PASS] " ^ label ^ "\n")
  else
    (print ("[SLICE_B FAIL] " ^ label ^ "\n");
     OS.Process.exit OS.Process.failure);

fun stripAnsiSliceB (s: string) : string =
  let
    val cs = String.explode s
    fun skipCSI [] = []
      | skipCSI (c :: rest) =
          if (c >= #"@" andalso c <= #"~") then strip rest
          else skipCSI rest
    and strip [] = []
      | strip (c :: #"[" :: rest) =
          if c = c_esc then skipCSI rest else c :: strip (#"[" :: rest)
      | strip (c :: rest) = c :: strip rest
  in
    String.implode (strip cs)
  end;

fun main () : unit =
  let
    val vx = GlobVar.vx
    val vy = GlobVar.vy
    val vz = GlobVar.vz
    val vphi = GlobVar.vphi
    val vGamma = GlobVar.vGamma

    (* 1. Free vs bound variable detection *)
    val fmFreeX = EInject (HP (TpIn (EVar vx, EVar vy)))
    val fmBoundX =
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (vx, TClass), fmFreeX)))))

    val stateCheckX = isFree_cons [] (TyVariable_id (vx, TClass)) Nat.zero
    val stateCheckY = isFree_cons [] (TyVariable_id (vy, TClass)) Nat.zero
    val stateCheckZ = isFree_cons [] (TyVariable_id (vz, TClass)) Nat.zero

    val _ = assertSliceB "x is free in (x in y)"
              (Truth_Expression_isFree stateCheckX fmFreeX)
    val _ = assertSliceB "z is NOT free in (x in y)"
              (not (Truth_Expression_isFree stateCheckZ fmFreeX))
    val _ = assertSliceB "x is NOT free in forall(x:Class).(x in y)"
              (not (Truth_Expression_isFree stateCheckX fmBoundX))
    val _ = assertSliceB "y remains free in forall(x:Class).(x in y)"
              (Truth_Expression_isFree stateCheckY fmBoundX)

    (* 2. Capture-avoiding substitution *)
    val substValZ = EInject (HLO (VClass (EVar vz)))
    val substValY = EInject (HLO (VClass (EVar vy)))

    (* Substituting z for y in forall(x:Class).(x in y) succeeds *)
    val subOkOpt = Truth_Expression_subst substValZ Nat.zero vy fmBoundX
    val _ = assertSliceB "capture-free substitution [z/y] in forall(x:Class).(x in y) succeeds"
              (Option.isSome subOkOpt)

    (* Substituting y for x in (x in y) succeeds *)
    val subSimpleOpt = Truth_Expression_subst substValY Nat.zero vx fmFreeX
    val expectedYY = EInject (HP (TpIn (EVar vy, EVar vy)))
    val _ = assertSliceB "substitution [y/x] in (x in y) yields (y in y)"
              (subSimpleOpt = SOME expectedYY)

    (* 3. Fact 8: Type-qualified Fm.IFV, Ctx.IFV, and Fm.FFI *)
    val ltePhi = EInject (HLT (VTruth (EVar vphi)))
    val fmIfv = EInject (HP (TpIFV (EVar vx, ltePhi)))
    val strIfv = stripAnsiSliceB (Truth.Expression.dStr dStr_init fmIfv)
    val _ = assertSliceB "TpIFV formats as type-qualified Fm.IFV"
              (String.isSubstring "Fm.IFV" strIfv)

    val loeGamma = EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EVar vGamma))))))
    val ctxIfv = EInject (HP (TpCtxIFV (EVar vx, loeGamma)))
    val strCtxIfv = stripAnsiSliceB (Truth.Expression.dStr dStr_init ctxIfv)
    val _ = assertSliceB "TpCtxIFV formats as Ctx.IFV"
              (String.isSubstring "Ctx.IFV" strCtxIfv)

    val lteClassY = EInject (HLT (VClass (EVar vy)))
    val fmFfi = EInject (HP (TpFFI (ltePhi, lteClassY, EVar vx)))
    val strFfi = stripAnsiSliceB (Truth.Expression.dStr dStr_init fmFfi)
    val _ = assertSliceB "TpFFI with formula 3rd argument formats as Fm.FFI"
              (String.isSubstring "Fm.FFI" strFfi)
  in
    print "[SLICE_B ALL TESTS PASSED]\n"
  end;
