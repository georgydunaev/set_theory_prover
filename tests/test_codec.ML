(** Codec and UnorderedList: order independence, save and load, rejection of
non-canonical or malformed input. Run by tests/test_codec.py from program/. Prints
CODEC_OK when every check holds. **)
PolyML.use "mktd1/pedestal/00_preamble.ML";
PolyML.use "mktd1/pedestal/typetheory.ML";
PolyML.use "mktd1/pedestal/sexp.ML";
PolyML.use "mktd1/pedestal/unordered_list.ML";
PolyML.use "mktd1/pedestal/codec.ML";
fun var s = IVariable_t (EInject (IName_Expre (HS s)));
fun fv s : Truth_Expre sion = EVar (var s);
val top : Truth_Expre sion = EInject (HP TpTop);
val conj : Truth_Expre sion = EInject (HP (TpConj [fv "b", fv "a"]));
val cmp = Sexp.compareBy Codec.enc_Truth_Expre_sion;
val u1 = UnorderedList.fromList cmp [conj, fv "q", top, fv "p", fv "q"];
val u2 = UnorderedList.fromList cmp [fv "q", fv "p", top, fv "q", conj];
val same_obj = (u1 = u2);
val e1 = UnorderedList.fromListExpre cmp ([fv "p", top], SOME (EVar (var "R")));
val e2 = UnorderedList.normExpre cmp (EInject (HUL (LpCons (top, EInject (HUL (LpCons (fv "p", EVar (var "R"))))))));
val same_expre = (e1 = e2);
val txt = Sexp.toString (Codec.enc_Truth_Expre_erpxE_UnorderedList_Expre_sion e1);
val back = Codec.dec_Truth_Expre_erpxE_UnorderedList_Expre_sion (Sexp.fromString txt);
val roundtrip = (back = e1);
val unsorted = EInject (HUL (LpCons (fv "p", EInject (HUL (LpCons (top, EInject (HUL LpNil)))))));
val rejected = cmp (top, fv "p") = LESS andalso
  ((ignore (Codec.dec_Truth_Expre_erpxE_UnorderedList_Expre_sion (Sexp.fromString (Sexp.toString
     (Codec.enc_Truth_Expre_erpxE_UnorderedList_Expre_sion unsorted)))); false)
   handle Sexp.Codec _ => true);
val weird = Sexp.SAtom ("a\"b\\c" ^ String.str (Char.chr 10) ^ String.str (Char.chr 200));
val weird_rt = (Sexp.fromString (Sexp.toString weird) = weird);
val garbage = (ignore (Sexp.fromString "(EVar \"x\") junk"); false) handle Sexp.Codec _ => true;
val checks = [same_obj, same_expre, roundtrip, rejected, weird_rt, garbage];
val _ = print (if List.all (fn b => b) checks then "CODEC_OK\n" else "CODEC_FAIL\n");
