fun paren s = "("^s^")";

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(* https://graphicdesign.stackexchange.com/questions/127427/what-are-the-function-of-em-and-en-spaces *)
(*Whitespace:*)

(*https://symbl.cc/en/2004/*)
val sEm = "\226\128\131"; (*1*)
val sEn = "\226\128\130"; (*1/2*)
val sEmQuad = "\226\128\129"; (*1/4*)
val sEnQuad = "\226\128\128"; (*1/8*)

val sStar = "\226\152\133 "; (*★, https://symbl.cc/en/collections/star-symbols/ , https://symbl.cc/en/2605/*)

(* Avoid, because can be confused with a single quote. *)
val sLQuote' = "\194\171"; (*https://symbl.cc/en/00AB/*) (* « *)
val sRQuote' = "\194\187"; (*https://symbl.cc/en/00BB/*) (* » *)

(* Originally: "Use the double brackets for quoting instead."
   NOW: THESE BRACKETS ARE FOR TERM EQUIVALENCE CLASSES, 
   I.E. FOR ANTIQUOTATION. 
   Inference of the judgement (𝛗:Fm) allows to infere (⟦𝛗⟧:Prop).
   Inference of the judgement (t:ClassTerm) allows to infere (⟦t⟧:Class).

   ### Assignment for a type 'a : "a:'a Var -> 'a".
   (Just "assignment" means collection of assgmenents, a mapping depending on a type.
    Assigment is a dependent product of assignment for type.
   )
   ### Interpretation: 
"i:
   (Constructor of ('a Term) out of ('b1 Term), ..., ('bn Term)) 
   -> 
   (Mapping to 'a out of 'b1, ..., 'bn)"
   ### Valuation :  "v(a):'a Term -> 'a" (valuation depends on the assignment)
   ### Valid formula: "Valid" = "true for every assigment".
   ### Soundness property: If 𝛗 is a valid formula, then ⟦𝛗⟧ is an inhabited proposition.
   (E.g. in CIC, it is a term and a type simultaneously, but to avoid confusion:
   term(⟦𝛗⟧) = ‹⟦𝛗⟧›  is equivalent to 𝛗   is a term ("of type Fm"). 
   (SIC! ASSUMING THAT EVERY PROPOSITION HAS REPRESENTITIVE???!!!
   It is done here with a "1 step shift", so it may have sense... hmm...
   )
    ⟦𝛗⟧ is a type ("of sort Prop").Nt
   Is Prop a type? Better if "no". A universe? Certainly "no". 
   Is Class a type? Better if "no". A universe? Also "no", but it has some properties of a universe. (Which exactly?)
   Both "Prop" and "Class" (and "Set" and "SmallTypes"(or is these the same?)) are sorts of types.
   A subsorts of a sort "Type".(Large one)
   So ⟦-⟧ is not "a function from Fm to Prop", but rather a "constructor of a sort Prop".
   
   The virtual meaning of  ⟦-⟧  is a VALUATION UNDER THE CURRENT (unnamed) ASSIGNMENT.
     ⟦-⟧_a is a valuation under the assignment a.
   Therefore, the definition of antiquotation is
    "Antiquotation is a valuation under the current unnamed assignment.".
   
   
*)
val sLAntiquote = "\226\159\166";  (*https://symbl.cc/en/27E6/  *) (* ⟦ *)
val sRAntiquote = "\226\159\167";  (*https://symbl.cc/en/27E6/  *) (* ⟧ *)

(* Originally: Single quote for meta, antiquoting, just like tags in HTML.
   NOW THE OPPOSITE: THE QUOTE SYMBOL IS FOR QUOTING
*)
(*
   NO! ⟦𝛗⟧ is a term ("of type Prop").
   NO! type(⟦𝛗⟧) is a type.
   Better the opposite:

*)
val sLQuote = "\226\128\185"; (*https://symbl.cc/en/2039/*) (*‹*)
val sRQuote = "\226\128\186"; (*https://symbl.cc/en/203A/*) (*›*)

fun UNICODEString_Quote     (s:string) : string =     sLQuote ^ s ^ sRQuote    ;
fun UNICODEString_Antiquote (s:string) : string = sLAntiquote ^ s ^ sRAntiquote;

fun ASCIIString_Quote     (s:string) : string =  "<" ^ s ^ ">" ;
fun ASCIIString_Antiquote (s:string) : string = "[|" ^ s ^ "|]";

val String_Quote     = UNICODEString_Quote    ;
val String_Antiquote = UNICODEString_Antiquote;

val sLSquiggle = "\226\135\156"; (*https://symbl.cc/en/21DC/*) (*⇜*)
val sRSquiggle = "\226\135\157"; (*https://symbl.cc/en/21DD/*) (*⇝*)

val sCode ="\225\182\156\225\181\146\225\181\136\225\181\137";

(*the space bars below are intentional*)
val sIn = "\226\136\136 ";
val sBot = "\226\138\165 ";
val sTop = "\226\138\164 ";
val sNeg = "\194\172";
val sFora = "\226\136\128";(*^sEnQuad*)
val sExis = "\226\136\131";(*^sEnQuad*)
val sImpl = "\226\134\146 "; (*→*)
val sIff = "\226\159\183  "; (*⟷*)
val sAnd = " \226\136\167 ";
val sOr = "\226\136\168 ";
val sSub1 = "\226\130\129";
val sDefEqv = "\226\137\161 ";
val sDefEq = "\226\137\148 ";
val sEmptySet = "\226\136\133";
val sDerives = "\226\138\162 ";
val sPi = "\226\136\143"; (*∏*)
val sMaps = "\226\134\166 "; (*↦*)

val sEps = "\201\155"; (*small epsilon: https://symbl.cc/en/025B/ *)
val sSub = "\226\138\134 ";
val sPow="\240\157\146\171 "; (*https://symbl.cc/en/1D4AB/*)

val sPhi = "\240\157\155\151";(*todo*)

(** Better Greek math alphabeth symbols: **)
val sphi = "\240\157\155\151"; (* Mathematical Bold Small Phi *)
val spsi = "\240\157\155\147";
val schi = "\240\157\155\146";


(* italic, phi is too similar to emptyset
val sphi = "\240\157\156\153";(*https://symbl.cc/en/1D719/*) 
val spsi = "\240\157\156\147";(*https://symbl.cc/en/1D713/*)
val schi = "\240\157\156\146";(*https://symbl.cc/en/1D712/*)
*)

val soe = "\195\182"; (*ö*)

val sGoedel = "G"^soe^"del";
val sLoeb = "L"^soe^"b";
(*
val sTau = "\240\157\155\181";
val sFau = "\240\157\155\181";
*)


val TheoryColor = IPurple;

val sFau = TheoryColor^"\240\157\152\141"^Color_Off; (*^sEnQuad*)
val sQau = TheoryColor^"\240\157\152\152"^Color_Off;
val sTau = TheoryColor^"\240\157\152\155"^Color_Off;

(*fun parenf s flag = if flag then paren s else s*)
val sImpl = "\226\134\146 "; (*→*)
val sDerives = "\226\138\162 ";
val sPi = "\226\136\143"; (*∏*)
val sCoPi = "\226\136\144"; (*the symbol ∐ has non-standard view, and it is drawn poorly in terminal *)
val sSi = "\226\136\145"; (*∑*)
val sSigma = sSi;
val sMaps = "\226\134\166 "; (*↦*)
val sLam = "\206\187"; (*λ*)


(*226 136 144*)

(*
https://en.wikipedia.org/wiki/Unicode_subscripts_and_superscripts
https://symbl.cc/en/2080/
*)

val sSub0 = "\226\130\128";
val sSub1 = "\226\130\129";
val sSub2 = "\226\130\130";
val sSub3 = "\226\130\131";
val sSub4 = "\226\130\132";
val sSub5 = "\226\130\133";
val sSub6 = "\226\130\134";
val sSub7 = "\226\130\135";
val sSub8 = "\226\130\136";
val sSub9 = "\226\130\137";


fun substituteDigits subs n =
  let
    val str = Int.toString n
    fun substChar #"0" = List.nth(subs, 0)
      | substChar #"1" = List.nth(subs, 1)
      | substChar #"2" = List.nth(subs, 2)
      | substChar #"3" = List.nth(subs, 3)
      | substChar #"4" = List.nth(subs, 4)
      | substChar #"5" = List.nth(subs, 5)
      | substChar #"6" = List.nth(subs, 6)
      | substChar #"7" = List.nth(subs, 7)
      | substChar #"8" = List.nth(subs, 8)
      | substChar #"9" = List.nth(subs, 9)
      | substChar c = Char.toString c  (* handle non-digit characters like '-' *)
  in
    String.concat (map substChar (String.explode str))
  end;

val subs = [sSub0, sSub1, sSub2, sSub3, sSub4, sSub5, sSub6, sSub7, sSub8, sSub9];


(** Test: OK

val q = substituteDigits subs 1209;

val _ = (print_endl q);

**) 


  (* forall A: forall B: ((A = B) <-> ((A ⊆ B)/\(A ⊆ B)) ) *)


