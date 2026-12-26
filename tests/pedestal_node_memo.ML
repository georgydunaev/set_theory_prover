(* tests/pedestal_node_memo.ML -- #8222: the proof checker visits every distinct proof node once.
   Run from program/ after the pedestal files 00-07, as tests/pedestal_fm_code_splice.ML.
   Expected: five lines @@ok and no @@FAIL. *)
local open ThmWithPrf in
fun report s b = print ((if b then "@@ok " else "@@FAIL ") ^ s ^ "\n")
val p : Truth.Expression = EInject (HP (TpIn (CEVar vx, CEVar vx)))
val q : Truth.Expression = EInject (HP (TpIn (CEVar (zero_name "y"), CEVar (zero_name "y"))))
fun proves f pr = Stmt.Expression.dStr dStr_init (derive pr) = Stmt.Expression.dStr dStr_init (Stmt_Expression f)
(* 1. a proof of depth 12 whose premise is shared at every level: 8191 tree nodes, 13 distinct *)
fun tower (0, th) = th | tower (n, th) = tower (n - 1, AndR th th)
val deep = tower (12, Ident Fau p)
val _ = report "shared premises" (proves deep (prf deep) andalso axioms_used (prf deep) = [])
(* 2. the count is that of the tree as written, not of the distinct nodes *)
val _ = report "tree count" (prf_node_count (prf (tower (12, Ident Fau p))) = 8191)
(* 3. one alias node body, two environments: a slot reads the premises of its own alias *)
fun ident ths = List.hd ths
val ap = alias "same" ident [Ident Fau p]
val aq = alias "same" ident [Ident Fau q]
val _ = report "slots per alias" (proves (Ident Fau p) (prf ap) andalso proves (Ident Fau q) (prf aq))
(* 4. nested aliases *)
val nested = alias "outer" (fn ths => alias "inner" ident [List.nth (ths, 1)]) [Ident Fau p, Ident Fau q]
val _ = report "nested aliases" (proves (Ident Fau q) (prf nested))
(* 5. a slot outside its alias is refused *)
val _ = report "free slot refused" ((derive (Prf_id (PSlot_prf 0)); false) handle _ => true)
end;
