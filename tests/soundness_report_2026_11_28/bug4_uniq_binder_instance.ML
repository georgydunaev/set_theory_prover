local open GlobVar in
val f = uniq_def_fm ()
fun free v = Truth_Expression_isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) f
val _ = print ("@@4.04 z free (kernel isFree): " ^ (if free vz then "yes" else "no") ^ ", x free: " ^ (if free vx then "yes" else "no") ^ "\n")
val body = #2 (SeqKit.dest_fora f)
val phi0 = EInject (HP (TpNeg (EInject (HP (TpEq (EVar vx, EVar vy))))))
val res = Truth_Expression_subst (EInject (HLO (VTruth phi0))) Nat.zero vphi body
val _ = case res of
    SOME b' => print ("@@instance phi := <not x=y>: " ^ (if Truth.Expression.eq b' body then "UNCHANGED (substitution dropped)" else Truth.Expression.dStr dStr_init b') ^ "\n")
  | NONE => print "@@instance phi := <not x=y>: substitution refused (NONE)\n"
end;
