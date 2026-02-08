(**
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
**)
(**
https://www.rapidtables.com/convert/number/octal-to-decimal.html
\027 is \033, but in octal format
**)
(*
datatype ColorCode =
  CoCo  of string
;
*)
type ColorCode = string;
type ColorCodeRef = string ref;

(*# Reset *)
val Color_Off="\027[0m"       (*# Text Reset*)

(*# Regular Colors*)
val Black="\027[0;30m"        (*# Black*)
val Red="\027[0;31m"          (*# Red*)
val Green="\027[0;32m"        (*# Green*)
val Yellow="\027[0;33m"       (*# Yellow*)
val Blue="\027[0;34m"         (*# Blue*)
val Purple="\027[0;35m"       (*# Purple*)
val Cyan="\027[0;36m"         (*# Cyan*)
val White="\027[0;37m"        (*# White*)

(*# Bold*)
val BBlack="\027[1;30m"       (*# Black*)
val BRed="\027[1;31m"         (*# Red*)
val BGreen="\027[1;32m"       (*# Green*)
val BYellow="\027[1;33m"      (*# Yellow*)
val BBlue="\027[1;34m"        (*# Blue*)
val BPurple="\027[1;35m"      (*# Purple*)
val BCyan="\027[1;36m"        (*# Cyan*)
val BWhite="\027[1;37m"       (*# White*)

(*# Underline*)
val UBlack="\027[4;30m"       (*# Black*)
val URed="\027[4;31m"         (*# Red*)
val UGreen="\027[4;32m"       (*# Green*)
val UYellow="\027[4;33m"      (*# Yellow*)
val UBlue="\027[4;34m"        (*# Blue*)
val UPurple="\027[4;35m"      (*# Purple*)
val UCyan="\027[4;36m"        (*# Cyan*)
val UWhite="\027[4;37m"       (*# White*)

(*# Background*)
val On_Black="\027[40m"       (*# Black*)
val On_Red="\027[41m"         (*# Red*)
val On_Green="\027[42m"       (*# Green*)
val On_Yellow="\027[43m"      (*# Yellow*)
val On_Blue="\027[44m"        (*# Blue*)
val On_Purple="\027[45m"      (*# Purple*)
val On_Cyan="\027[46m"        (*# Cyan*)
val On_White="\027[47m"       (*# White*)

(*# High Intensity*)
val IBlack="\027[0;90m"       (*# Black*)
val IRed="\027[0;91m"         (*# Red*)
val IGreen="\027[0;92m"       (*# Green*)
val IYellow="\027[0;93m"      (*# Yellow*)
val IBlue="\027[0;94m"        (*# Blue*)
val IPurple="\027[0;95m"      (*# Purple*)
val ICyan="\027[0;96m"        (*# Cyan*)
val IWhite="\027[0;97m"       (*# White*)

(*# Bold High Intensity*)
val BIBlack="\027[1;90m"      (*# Black*)
val BIRed="\027[1;91m"        (*# Red*)
val BIGreen="\027[1;92m"      (*# Green*)
val BIYellow="\027[1;93m"     (*# Yellow*)
val BIBlue="\027[1;94m"       (*# Blue*)
val BIPurple="\027[1;95m"     (*# Purple*)
val BICyan="\027[1;96m"       (*# Cyan*)
val BIWhite="\027[1;97m"      (*# White*)

(*# High Intensity backgrounds*)
val On_IBlack="\027[0;100m"   (*# Black*)
val On_IRed="\027[0;101m"     (*# Red*)
val On_IGreen="\027[0;102m"   (*# Green*)
val On_IYellow="\027[0;103m"  (*# Yellow*)
val On_IBlue="\027[0;104m"    (*# Blue*)
val On_IPurple="\027[0;105m"  (*# Purple*)
val On_ICyan="\027[0;106m"    (*# Cyan*)
val On_IWhite="\027[0;107m"   (*# White*)

(*

fun makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
 (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool)
: string =
(
"\027["
(* write code instead of this comment... *)
^"m"
)
;
*)


fun makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
              : string =
  let
    fun opt b code = if b then [code] else []

    val textbase = if textintense then 90 else 30
    val bgbase   = if bgintense then 100 else 40
(*
    val textcode = if on then [] else [Int.toString (textbase + textcol)]
    val bgcode   = if on then [Int.toString (bgbase + bgcol)] else []
*)
    val textcode = [Int.toString (textbase + textcol)]
    val bgcode   = [Int.toString (bgbase + bgcol)]


    val stylecodes = List.concat [
      opt bold "1",
      opt italic "3",
      opt underline "4",
      opt crossed "9",
      opt on "5"
    ]

    val codes = String.concatWith ";" (stylecodes @ textcode @ (if has_bg then bgcode else []))
  in
    (Color_Off^"\027[" ^ codes ^ "m")
  end
;

(* Color Numbers*)
val BLACK=0;
val RED=1;
val GREEN=2;
val YELLOW=3;
val BLUE=4;
val PURPLE=5;
val CYAN=6;
val WHITE=7;

(*TEST OK
val textcol:int = CYAN;
val bgcol:int = BLUE;
val textintense:bool = true;
val bgintense:bool = true;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;

(*val redText = makecolor 1 0 false false true false false false false*)
val text = makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool);

val _ = print (text ^ "This is a test text." ^ Color_Off ^ "\n")
*)
val sectioncolor =
let
val textcol:int = BLACK(*RED*)(*CYAN*);
val bgcol:int = WHITE(*BLUE*);
val textintense:bool = true(*true*);
val bgintense:bool = true;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;
val has_bg:bool = true;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;

val subsectioncolor =
let
val textcol:int = CYAN;
val bgcol:int = PURPLE;
val textintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;
val has_bg:bool = false;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;

val namecol =
let
val textcol:int = WHITE;
val bgcol:int = PURPLE;
val textintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = false;
val on:bool = false;
val has_bg:bool = false;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;


fun sectypecolor_f w =
let
val textcol:int = w (*YELLOW*);
val bgcol:int =  (BLUE);
val textintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;
val has_bg:bool = true;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;
(*
val sectypecolor1 = sectypecolor_f BLUE;
val sectypecolor2 = sectypecolor_f RED;
val sectypecolor3 = sectypecolor_f GREEN;
*)

val sectypecolor1 = sectypecolor_f YELLOW;
val sectypecolor2 = sectypecolor_f PURPLE;
val sectypecolor3 = sectypecolor_f WHITE (*CYAN*);


val funccolor =
let
val textcol:int = YELLOW;
val bgcol:int = BLACK;
val textintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = false;
val crossed:bool = false;
val underline:bool = false;
val on:bool = false;
val has_bg:bool = false;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;


val predcolor =
let
val textcol:int = BLUE(*YELLOW*);
val bgcol:int = BLACK;
val textintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = false;
val crossed:bool = false;
val underline:bool = false;
val on:bool = false;
val has_bg:bool = false;
in
makecolor (textcol:int) (bgcol:int) (textintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;


val         USUAL_COLOR = ref Color_Off;
val BOUND_OBJ_VAR_COLOR = ref "";
val  FREE_OBJ_VAR_COLOR = ref "";
val  BOUND_FM_VAR_COLOR = ref "";
val   FREE_FM_VAR_COLOR = ref "";

val        FM_VAR_COLOR = ref ""; (*?*)

val    SMALL_TYPE_COLOR = ref "";
val    LARGE_TYPE_COLOR = ref "";
val     HUGE_TYPE_COLOR = ref "";

val          TYPE_COLOR = ref "";

val                ENDL = ref "\n";

val    PRED_SYMB_COLOR = ref "";
val    FUNC_SYMB_COLOR = ref "";
val    PRED_CONST_COLOR = ref "";
val    FUNC_CONST_COLOR = ref "";

fun use_color () =
  USUAL_COLOR:=Color_Off(*NORMAL*);

  BOUND_OBJ_VAR_COLOR:=IYellow(*YELLOW*);
  FREE_OBJ_VAR_COLOR:=IRed(*RED*);

  BOUND_FM_VAR_COLOR:=IBlue(*BLUE*);
  FREE_FM_VAR_COLOR:=IPurple(*LBLUE*);

  SMALL_TYPE_COLOR :=  IGreen ;
  LARGE_TYPE_COLOR :=  BGreen ;
   HUGE_TYPE_COLOR := BIGreen ;

        TYPE_COLOR := BICyan;
        
  FM_VAR_COLOR:=Cyan(*LBLUE*);
  
  PRED_SYMB_COLOR:=predcolor;
  FUNC_SYMB_COLOR:=funccolor;
  PRED_CONST_COLOR:=(!PRED_SYMB_COLOR);
  FUNC_CONST_COLOR:=(!FUNC_SYMB_COLOR);
  ();

use_color ();


fun Colorise (COLORREF:string ref) (s:string) : string =
  "" ^ (!COLORREF) ^ "" ^ (s) ^ "" ^ (!USUAL_COLOR) ^ ""


    fun sco s = Colorise SMALL_TYPE_COLOR s
    fun lco s = Colorise LARGE_TYPE_COLOR s
    fun hco s = Colorise  HUGE_TYPE_COLOR s

