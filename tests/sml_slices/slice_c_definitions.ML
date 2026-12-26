(**
  tests/sml_slices/slice_c_definitions.ML
  Standalone polyc Test Entrypoint -- Slice C (00_preamble .. 06_definitions)
  Verifies Fact 10:
    - Opaque `KernelDefinitions :> KERNEL_DEFINITIONS` conservative definition store
    - Registration of well-formed predicate and class definitions
    - Deterministic rejection of ill-formed definitions (duplicate bound variables,
      unbound RHS variables, a symbol without a definition, itself included)
**)

fun assertSliceC (label: string) (ok: bool) : unit =
  if ok then
    print ("[SLICE_C PASS] " ^ label ^ "\n")
  else
    (print ("[SLICE_C FAIL] " ^ label ^ "\n");
     OS.Process.exit OS.Process.failure);

fun main () : unit =
  let
    val lvx = GlobVar.vx
    val lvy = GlobVar.vy
    val lvz = GlobVar.vz

    (* 1. Valid conservative predicate definition *)
    val certOk =
      KernelDefinitions.new_pred_definition {
        name = "TestSliceC_NonEmptyPred",
        params = [lvx],
        extra_bound = [lvy],
        (* [WHY] fresh head: the store rejects redefining an existing head such as TpSet *)
        lhs = (fn [x] => EInject (HP (TpSymbol ("testSliceCNonEmpty", true, [EInject (HLO (VClass x))]))) | _ => FBot),
        rhs = (fn [x] => (fn [y] =>
          Exis (TyVariable_id (y, TClass))
            (EInject (HP (TpIn (x, EVar y)))) | _ => FBot) | _ => fn _ => FBot)
      }
    val _ = assertSliceC "valid predicate definition is registered in KernelDefinitions"
              (KernelDefinitions.is_registered "TestSliceC_NonEmptyPred" andalso
               KernelDefinitions.def_arity certOk = 1 andalso
               KernelDefinitions.def_is_predicate certOk)

    (* 2. Reject duplicate bound parameter variables *)
    val dupRejected =
      (let
         val _ =
           KernelDefinitions.new_pred_definition {
             name = "TestSliceC_DupParam",
             params = [lvx, lvx],
             extra_bound = [],
             lhs = (fn [x, _] => EInject (HP (TpSymbol ("testSliceCDup", false, [EInject (HLO (VClass x))]))) | _ => FBot),
             rhs = (fn [x, _] => (fn _ => EInject (HPSet x)) | _ => fn _ => FBot)
           }
       in
         false
       end) handle KernelDefinitions.KernelDefinitionError m => String.isSubstring "duplicate parameter" m
    val _ = assertSliceC "KernelDefinitions rejects duplicate parameter variables"
              dupRejected

    (* 3. Reject unbound variable on RHS *)
    val unboundRejected =
      (let
         val _ =
           KernelDefinitions.new_pred_definition {
             name = "TestSliceC_UnboundRHS",
             params = [lvx],
             extra_bound = [],
             (* [WHY] a new head: a defined one is refused for its name, before the variables are looked at *)
             lhs = (fn [x] => EInject (HP (TpSymbol ("testSliceCUnbound", false, [EInject (HLO (VClass x))]))) | _ => FBot),
             rhs = (fn [x] => (fn _ => EInject (HP (TpIn (x, EVar GlobVar.vz)))) | _ => fn _ => FBot)
           }
       in
         false
       end) handle KernelDefinitions.KernelDefinitionError m => String.isSubstring "RHS contains free variable" m
    val _ = assertSliceC "KernelDefinitions rejects unbound variable z on RHS"
              unboundRejected

    (* 4. #8565: a definition uses earlier symbols only. P <-> ~Q and Q <-> P together proved False.
       The refusal must name the symbol without a definition; another reason is no success. *)
    fun pred s = EInject (HP (TpSymbol (s, false, []))) : Truth.Expression
    fun cls s = EInject (HC (CpSymbol (s, false, []))) : Class.Expression
    fun neg p = EInject (HP (TpNeg p)) : Truth.Expression
    fun inside phi = EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (lvx, TClass), phi))))) : Class.Expression
    val inX = EInject (HP (TpIn (EVar lvx, EVar lvx))) : Truth.Expression
    fun undefined sym f =
      (ignore (f ()); false)
      handle KernelDefinitions.KernelDefinitionError m => String.isSubstring ("the symbol '" ^ sym ^ "', which has no definition yet") m
    fun newPred s rhs = KernelDefinitions.new_pred_definition
      {name = "def_" ^ s, params = [], extra_bound = [], lhs = fn _ => pred s, rhs = fn _ => fn _ => rhs}
    fun newClass s rhs = KernelDefinitions.new_class_definition
      {name = "def_" ^ s, params = [], extra_bound = [lvx], lhs = fn _ => cls s, rhs = fn _ => fn _ => rhs}
    fun newMembers s rhs = KernelDefinitions.new_membership_class_definition
      {name = "def_" ^ s, params = [], elem_var = lvx, extra_bound = [], lhs_class = fn _ => cls s,
       rhs = fn _ => fn x => fn _ => EInject (HP (TpAnd (EInject (HPSet x), rhs)))}
    fun newBinder s rhs = KernelDefinitions.new_formula_binder_definition
      {name = "def_" ^ s, symbol = s, var = lvx, body_var = GlobVar.vP, aux_bound = [],
       rhs = EInject (HP (TpAnd (Exis (TyVariable_id (lvx, TClass)) (EVar GlobVar.vP), rhs)))}
    fun newClassBinder s rhs = KernelDefinitions.new_class_binder_definition
      {name = "def_" ^ s, symbol = s, var = lvx, body_var = GlobVar.vP, aux_bound = [], rhs = rhs}
    val letTerm = ELet (inX, EInject (HLO (VClass (cls "SliceQ"))), lvx) : Truth.Expression
    val argument = EInject (HP (TpSymbol ("isSet", false, [EInject (HLO (VClass (cls "SliceQ")))]))) : Truth.Expression
    val cases = [
      ("the first of two circular predicates", undefined "SliceQ" (fn () => newPred "SliceP" (neg (pred "SliceQ")))),
      ("a predicate that uses itself", undefined "SliceP" (fn () => newPred "SliceP" (neg (pred "SliceP")))),
      ("a predicate with an undefined class", undefined "SliceQ" (fn () => newPred "SliceP" (EInject (HP (TpIn (cls "SliceQ", cls "SliceQ")))))),
      ("an undefined class in a let", undefined "SliceQ" (fn () => newPred "SliceP" letTerm)),
      ("an undefined class as an argument", undefined "SliceQ" (fn () => newPred "SliceP" argument)),
      ("a class that uses itself", undefined "SliceC" (fn () => newClass "SliceC" (inside (EInject (HP (TpIn (EVar lvx, cls "SliceC"))))))),
      ("a class with an undefined predicate", undefined "SliceQ" (fn () => newClass "SliceC" (inside (neg (pred "SliceQ"))))),
      ("a membership definition that uses itself", undefined "SliceC" (fn () => newMembers "SliceC" (neg (EInject (HP (TpIn (EVar lvx, cls "SliceC"))))))),
      ("a membership definition with an undefined predicate", undefined "SliceQ" (fn () => newMembers "SliceC" (neg (pred "SliceQ")))),
      ("a binder with an undefined predicate", undefined "SliceQ" (fn () => newBinder "SliceB" (neg (pred "SliceQ")))),
      ("a class binder with an undefined predicate", undefined "SliceQ" (fn () => newClassBinder "SliceB"
        (inside (EInject (HP (TpAnd (EVar GlobVar.vP, pred "SliceQ"))))))),
      ("nothing was registered", List.all (not o KernelDefinitions.is_registered) ["def_SliceP", "def_SliceC", "def_SliceB"]),
      ("the same definitions in order are accepted",
        (ignore (newPred "SliceQ" (neg FBot)); ignore (newPred "SliceP" (neg (pred "SliceQ"))); ignore (newBinder "SliceB" (neg (pred "SliceQ"))); true)
        handle KernelDefinitions.KernelDefinitionError m => (print (m ^ "\n"); false))
    ]
    val _ = List.app (fn (label, ok) => assertSliceC ("definition order: " ^ label) ok) cases
  in
    print "[SLICE_C ALL TESTS PASSED]\n"
  end;
