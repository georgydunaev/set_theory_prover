fun paren s = "("^s^")"

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(*the space bars below are intentional*)
val sIn = "\226\136\136 "
val sBot = "\226\138\165 "
val sTop = "\226\138\164 "
val sNeg = "\194\172"
val sFora = "\226\136\128"
val sExis = "\226\136\131"
val sImpl = "\226\134\146 " (*→*)
val sIff = "\226\159\183  " (*⟷*)
val sAnd = " \226\136\167 "
val sOr = "\226\136\168 "
val sSub1 = "\226\130\129"
val sDefEqv = "\226\137\161 "
val sDefEq = "\226\137\148 "
val sEmptySet = "\226\136\133"
val sDerives = "\226\138\162 "
val sPi = "\226\136\143" (*∏*)
val sMaps = "\226\134\166 " (*↦*)

val sEps = "\201\155" (*small epsilon: https://symbl.cc/en/025B/ *)
val sSub = "\226\138\134 "
val sPow="\240\157\146\171 "; (*https://symbl.cc/en/1D4AB/*)

val sPhi = "\240\157\155\151";



(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 " (*→*)
val sDerives = "\226\138\162 "
val sPi = "\226\136\143" (*∏*)
val sCoPi = "\226\136\144" (*the symbol ∐ has non-standard view, and it is drawn poorly in terminal *)
val sSi = "\226\136\145" (*∑*)
val sSigma = sSi;
val sMaps = "\226\134\166 " (*↦*)
val sLam = "\206\187" (*λ*)


(*226 136 144*)

