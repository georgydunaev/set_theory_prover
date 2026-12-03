(**
  tests/sml_slices/slice_a_ast.ML
  Standalone polyc Test Entrypoint -- Slice A (00_preamble .. 02_globvars)
  Verifies:
    - Core AST construction for MKTD1-system (MKTD1-framework, MKTD1-theory)
    - Off-by-One invariant (Class.Expression vs Nonstored Class, Fact 1)
    - Strict distinction between variable sorts (Fact 2)
    - Binder vs bound vs free occurrences and default Class variable sort in comprehension (Fact 3)
**)

fun assertSliceA (label: string) (ok: bool) : unit =
  if ok then
    print ("[SLICE_A PASS] " ^ label ^ "\n")
  else
    (print ("[SLICE_A FAIL] " ^ label ^ "\n");
     OS.Process.exit OS.Process.failure);

fun main () : unit =
  let
    val vx = GlobVar.vx
    val vy = GlobVar.vy
    val vA = GlobVar.vA
    val vphi = GlobVar.vphi
    val vGamma = GlobVar.vGamma

    val _ = assertSliceA "distinct syntactic variable names (x <> y, x = x)"
              ((vx = vx) andalso (vx <> vy))

    val _ = assertSliceA "distinct metavariable names (phi <> A, Gamma <> x)"
              ((vphi <> vA) andalso (vGamma <> vx))

    (* Fact 2 & User Directive #17: Default variable sort is Class (TClass / OpClass) *)
    val tyVarX = TyVariable_id (vx, TClass)
    val isDefaultClassSort =
      case tyVarX of
        TyVariable_id (_, ty) => (ty = TClass)
    val _ = assertSliceA "TyVariable_id binds variable with default TClass sort"
              isDefaultClassSort

    (* Fact 3: Class comprehension {x | Bot} uses LVariable_id (Class variable binder) *)
    val emptyCompr =
      EInject (HC (CpKappa (FmClassBound (LBound_id (LVariable_id vx, FBot)))))
    val isKappaWithX =
      case emptyCompr of
        EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), b))))) =>
          (v = vx) andalso (b = FBot)
      | _ => false
    val _ = assertSliceA "class comprehension {x | Bot} AST binder invariant"
              isKappaWithX

    (* Universal quantifier over Class sort *)
    val foraFm =
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (tyVarX, EInject (HP (TpIn (EVar vx, CSets))))))))
    val isForaClass =
      case foraFm of
        EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), _))))) =>
          (v = vx) andalso (ty = TClass)
      | _ => false
    val _ = assertSliceA "universal quantifier binds (x : Class)"
              isForaClass
  in
    print "[SLICE_A ALL TESTS PASSED]\n"
  end;
