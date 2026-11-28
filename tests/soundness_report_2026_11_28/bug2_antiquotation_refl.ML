local open GlobVar in
fun eqf (a, b) = EInject (HP (TpEq (a, b)))
val x = EVar vx
val aqx : Class.Expression = EAnti (EInject (HQuote x))
fun ps th = Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th)
val _ = print ("@@Class.Expression.eq [[<x>]] x = " ^ (if Class.Expression.eq aqx x then "true" else "false") ^ "\n") handle e => print ("@@eq raised " ^ exnMessage e ^ "\n")
val refl = SeqKit.eqRefl [] aqx
val _ = print ("@@refl: " ^ ps refl ^ "\n")
val r1 = (let val t = Thm.ExisR (Fm_EQuote (eqf (x, aqx))) (SeqKit.lo aqx) vx refl in print ("@@ExisR: " ^ ps t ^ "\n") end)
         handle e => print ("@@ExisR rejected: " ^ exnMessage e ^ "\n")
end;
