(* tests/pedestal_proof_aliases.ML -- proof aliases (Thm.alias, PAlias_prf, PSlot_prf; #8206).
   Run from program/ after the pedestal files 00-07:
     (echo "val _ = PolyML.use \"shared/libs/node_memo.ML\";"; for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"mktd1/pedestal/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/pedestal_proof_aliases.ML";') | poly -q --maxheap 3300
   Expected: eleven lines @@ok and no @@FAIL. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun refused name (f : unit -> Thm) = (ignore (f ()); fail (name ^ ": accepted")) handle _ => ok (name ^ ": refused")
fun same_set xs ys =
  let fun sub a b = List.all (fn x => List.exists (fn y => y = x) b) a in sub xs ys andalso sub ys xs end
val c0 = Ctx_EQuote (XCtx [])
val thA = A13 c0                        (* |- Top *)
val thB = ImplR (Ident Fau Top)         (* |- Top -> Top *)
val om = Omnis thA                      (* |- Holds (|- Top): not a theorem of T *)
(* the proof of a theorem derives exactly its statement *)
fun faithful th = (derive (prf th) = Stmt_Expression th) handle _ => false
fun footprints p = [axioms_used p, defs_used p, principles_used p, unchecked_assumptions p]

(* 1-2. two premises, and a nested alias whose premises are the slots of the outer one *)
fun pair [a, b] = AndR a b
  | pair _ = raise Fail "pair: two premises"
fun swap_pair [a, b] = AndR (alias "pair" pair [b, a]) a
  | swap_pair _ = raise Fail "swap_pair: two premises"
val nested = alias "swap_pair" swap_pair [om, thB]
val expanded = AndR (AndR thB om) om
val _ = if faithful nested andalso Stmt_Expression nested = Stmt_Expression expanded
        then ok "nested alias derives its statement" else fail "nested alias derives its statement"
val _ = (ignore (check (prf nested)); ok "nested alias checked") handle e => fail ("nested alias: " ^ exnMessage e)
(* 3. footprints of an alias are those of its expansion *)
val _ = if List.all (fn (a, b) => same_set a b) (ListPair.zip (footprints (prf nested), footprints (prf expanded)))
           andalso not (null (axioms_used (prf nested)))
        then ok "footprints of a nested alias" else fail "footprints of a nested alias"
(* 4. InT sees a premise of an alias *)
val _ = refused "InT of an alias with an Omnis premise" (fn () => InT nested)
(* 5. a correct use of InT *)
val _ = (ignore (InT (alias "pair" pair [thA, thB])); ok "InT of an alias of core theorems")
        handle e => fail ("InT of an alias of core theorems: " ^ exnMessage e)
(* 6. InT inside the rule sees only the slot, not the Omnis proof behind it *)
fun int_rule [s] = InT s
  | int_rule _ = raise Fail "int_rule: one premise"
val _ = refused "InT inside an alias with an Omnis premise" (fn () => alias "int" int_rule [om])

(* 7-8. a slot stored outside its alias is a Thm with an empty footprint *)
val leaked : Thm option ref = ref NONE
val _ = ignore (alias "leak" (fn ths => (leaked := SOME (hd ths); hd ths)) [om]) handle _ => ()
fun the_leaked () = case !leaked of SOME th => th | NONE => raise Fail "no slot leaked"
val _ = refused "check of a leaked slot" (fn () => check (prf (the_leaked ())))
val _ = refused "InT of a leaked slot" (fn () => InT (the_leaked ()))
(* 9. name_theorem inside the rule stores PSlot_prf 0 as the proof of a named theorem *)
val _ = ignore (alias "name" (fn ths => name_theorem "test_named_slot" (hd ths)) [om]) handle _ => ()
val _ = (case List.find (fn n => n = "test_named_slot") (named_theorems ()) of
             NONE => ok "name_theorem refuses a slot"
           | SOME nm =>
               if faithful (named_theorem nm)
                  andalso same_set (principles_used (prf (named_theorem nm))) (principles_used (prf om))
               then ok "name_theorem keeps the proof of a slot"
               else fail "name_theorem stores a slot as a proof")
(* 10. a leaked slot used in another alias is read as a premise of that alias *)
fun refused_or_faithful name (f : unit -> Thm) =
  case (SOME (f ()) handle _ => NONE) of
      NONE => ok (name ^ ": refused")
    | SOME th => if faithful th then ok (name ^ ": faithful") else fail (name ^ ": the proof derives another statement")
val _ = refused_or_faithful "slot of another alias" (fn () => alias "other" (fn _ => the_leaked ()) [thB])
(* 11. an inner rule that captures an outer slot instead of taking it as a premise *)
val _ = refused_or_faithful "captured outer slot" (fn () =>
          alias "outer" (fn ths => alias "inner" (fn xs => AndR (hd xs) (hd ths)) [thB]) [thA])
end;
