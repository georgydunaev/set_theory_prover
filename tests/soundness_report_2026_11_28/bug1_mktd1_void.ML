local open GlobVar in
val top = EInject (HP TpTop)
val c0 = Ctx_EQuote (XCtx [])
val va = EInject (HLO (VDec (EInject (HC CpEmptySet), hugf UVoid)))
val _ = (print ("@@ExisR Void: " ^ Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression (Thm.ExisR (Fm_EQuote top) va vx (Thm.A13 c0))) ^ "\n"))
        handle e => print ("@@ExisR Void rejected: " ^ exnMessage e ^ "\n")
end;
