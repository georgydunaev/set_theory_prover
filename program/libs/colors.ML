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
type ColorCode    = string;
type ColorCodeRef = string ref;

(*# Reset *)
val Color_Off = (gEsc ^ "[0m")       (*# Text Reset*)

(*# Regular Colors*)
val Black  = (gEsc ^ "[0;30m")
val Red    = (gEsc ^ "[0;31m")
val Green  = (gEsc ^ "[0;32m")
val Yellow = (gEsc ^ "[0;33m")
val Blue   = (gEsc ^ "[0;34m")
val Purple = (gEsc ^ "[0;35m")
val Cyan   = (gEsc ^ "[0;36m")
val White  = (gEsc ^ "[0;37m")

(*# Bold*)
val BBlack  = (gEsc ^ "[1;30m")
val BRed    = (gEsc ^ "[1;31m")
val BGreen  = (gEsc ^ "[1;32m")
val BYellow = (gEsc ^ "[1;33m")
val BBlue   = (gEsc ^ "[1;34m")
val BPurple = (gEsc ^ "[1;35m")
val BCyan   = (gEsc ^ "[1;36m")
val BWhite  = (gEsc ^ "[1;37m")

(*# Underline*)
val UBlack  = (gEsc ^ "[4;30m")
val URed    = (gEsc ^ "[4;31m")
val UGreen  = (gEsc ^ "[4;32m")
val UYellow = (gEsc ^ "[4;33m")
val UBlue   = (gEsc ^ "[4;34m")
val UPurple = (gEsc ^ "[4;35m")
val UCyan   = (gEsc ^ "[4;36m")
val UWhite  = (gEsc ^ "[4;37m")

(*# Background*)
val On_Black  = (gEsc ^ "[40m")
val On_Red    = (gEsc ^ "[41m")
val On_Green  = (gEsc ^ "[42m")
val On_Yellow = (gEsc ^ "[43m")
val On_Blue   = (gEsc ^ "[44m")
val On_Purple = (gEsc ^ "[45m")
val On_Cyan   = (gEsc ^ "[46m")
val On_White  = (gEsc ^ "[47m")

(*# High Intensity*)
val IBlack  = (gEsc ^ "[0;90m")
val IRed    = (gEsc ^ "[0;91m")
val IGreen  = (gEsc ^ "[0;92m")
val IYellow = (gEsc ^ "[0;93m")
val IBlue   = (gEsc ^ "[0;94m")
val IPurple = (gEsc ^ "[0;95m")
val ICyan   = (gEsc ^ "[0;96m")
val IWhite  = (gEsc ^ "[0;97m")

(*# Bold High Intensity*)
val BIBlack  = (gEsc ^ "[1;90m")
val BIRed    = (gEsc ^ "[1;91m")
val BIGreen  = (gEsc ^ "[1;92m")
val BIYellow = (gEsc ^ "[1;93m")
val BIBlue   = (gEsc ^ "[1;94m")
val BIPurple = (gEsc ^ "[1;95m")
val BICyan   = (gEsc ^ "[1;96m")
val BIWhite  = (gEsc ^ "[1;97m")

(*# High Intensity backgrounds*)
val On_IBlack  = (gEsc ^ "[0;100m")
val On_IRed    = (gEsc ^ "[0;101m")
val On_IGreen  = (gEsc ^ "[0;102m")
val On_IYellow = (gEsc ^ "[0;103m")
val On_IBlue   = (gEsc ^ "[0;104m")
val On_IPurple = (gEsc ^ "[0;105m")
val On_ICyan   = (gEsc ^ "[0;106m")
val On_IWhite  = (gEsc ^ "[0;107m")

(** a guess 
val On_BIBlack  = "\027[1;100m"
val On_BIRed    = "\027[1;reverse101m"
val On_BIGreen  = "\027[1;102m"
val On_BIYellow = "\027[1;103m"
val On_BIBlue   = "\027[1;104m"
val On_BIPurple = "\027[1;105m"
val On_BICyan   = "\027[1;106m"
val On_BIWhite  = "\027[1;107m"

print_endl ("ttt \027[1m  ttt \027[3m ttt \027[5m  ttt \027[0m");
**)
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

datatype COLO =
  COLOBLACK 
| COLORED
| COLOGREEN
| COLOYELLOW
| COLOBLUE
| COLOPURPLE
| COLOCYAN
| COLOWHITE
;

fun COLOtoNat (c:COLO) : int = (
  case c of
    COLOBLACK  => 0
  | COLORED    => 1
  | COLOGREEN  => 2
  | COLOYELLOW => 3
  | COLOBLUE   => 4
  | COLOPURPLE => 5
  | COLOCYAN   => 6
  | COLOWHITE  => 7
);

(**
type 'a DEFAULTCOLOR = 'a option

type visualpalette =
{
  fgCo : COLO DEFAULTCOLOR,
  bgCo : COLO DEFAULTCOLOR,

  bold : bool,
  ital : bool,
  cros : bool,
  unde : bool,
  ison : bool
};

type visualchange =
{
  fgCo : COLO option,
  bgCo : COLO option,

  bold : bool option,
  ital : bool option,
  cros : bool option,
  unde : bool option,
  ison : bool option
};
**)

(** fgcol === textcol **)

fun makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
              : string =
  let
    fun opt b code = if b then [code] else []

    val fgbase = if fgintense then  90 else 30
    val bgbase = if bgintense then 100 else 40
(*
    val fgcode = if on then [] else [Int.toString (fgbase + fgcol)]
    val bgcode   = if on then [Int.toString (bgbase + bgcol)] else []
*)
    val fgcode = [Int.toString (fgbase + fgcol)]
    val bgcode = [Int.toString (bgbase + bgcol)]


    val stylecodes = List.concat [
      opt bold      "1",
      opt italic    "3",
      opt underline "4",
      opt crossed   "9",
      opt on        "5"
    ]

    val codes = String.concatWith ";" (stylecodes @ fgcode @ (if has_bg then bgcode else []))
  in
    (Color_Off ^ (gEsc ^ "[") ^ codes ^ "m")
  end
;

(* Color Numbers*)
val BLACK  = 0;
val RED    = 1;
val GREEN  = 2;
val YELLOW = 3;
val BLUE   = 4;
val PURPLE = 5;
val CYAN   = 6;
val WHITE  = 7;

(*TEST OK
val fgcol:int = CYAN;
val bgcol:int = BLUE;
val fgintense:bool = true;
val bgintense:bool = true;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;

(*val redText = makecolor 1 0 false false true false false false false*)
val text = makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool);

val _ = print (text ^ "This is a test text." ^ Color_Off ^ "\n")
*)
val sectioncolor =
let
val fgcol    :int  = BLUE(*BLACK*)(*RED*)(*CYAN*);
val bgcol    :int  = WHITE(*BLUE*);
val fgintense:bool = false(*true*)(*true*);
val bgintense:bool = false(*true*);
val bold     :bool = true;
val italic   :bool = false(*true*);
val crossed  :bool = false;
val underline:bool = true;
val on       :bool = false;
val has_bg   :bool = true;
in
makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;

val subsectioncolor =
let
val fgcol:int = CYAN;
val bgcol:int = PURPLE;
val fgintense:bool = true;
val bgintense:bool = false;
val bold:bool = true;
val italic:bool = true;
val crossed:bool = false;
val underline:bool = true;
val on:bool = false;
val has_bg:bool = false;
in
makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;




val namecol = (
let
  val fgcol    :int  = WHITE;
  val bgcol    :int  = BLUE;
  val fgintense:bool = true;
  val bgintense:bool = false;

  val bold     :bool = true;
  val italic   :bool = true;
  val crossed  :bool = false;
  val underline:bool = false;

  val on       :bool = false;
  val has_bg   :bool = true;
in
  makecolor 
  (fgcol:int) 
  (bgcol:int) 
  (fgintense:bool) 
  (bgintense:bool)
  (bold:bool)
  (italic:bool)
  (crossed:bool)
  (underline:bool)
  (on:bool)
  (has_bg:bool)
end);


fun sectypecolor_f w =
let
  val fgcol    :int = w (*YELLOW*);
  val bgcol    :int = (BLUE);
  val fgintense:bool = true;
  val bgintense:bool = false;
  val bold     :bool = true;
  val italic   :bool = true;
  val crossed  :bool = false;
  val underline:bool = true;
  val on       :bool = false;
  val has_bg   :bool = true;
in
  makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end;
(*
val sectypecolor1 = sectypecolor_f BLUE;
val sectypecolor2 = sectypecolor_f RED;
val sectypecolor3 = sectypecolor_f GREEN;
*)

val sectypecolor1 = sectypecolor_f YELLOW;
val sectypecolor2 = sectypecolor_f PURPLE;
val sectypecolor3 = sectypecolor_f GREEN (*CYAN*);


val funccolor = (
let
  val fgcol    :int  = YELLOW;
  val bgcol    :int  = BLACK;
  val fgintense:bool = true;
  val bgintense:bool = false;
  val bold     :bool = true;
  val italic   :bool = false;
  val crossed  :bool = false;
  val underline:bool = false;
  val on       :bool = false;
  val has_bg   :bool = false;
in
  makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
              (bold:bool) (italic:bool) (crossed:bool) (underline:bool) (on:bool) (has_bg:bool)
end
);


val predcolor =
let
  val fgcol:int = BLUE(*YELLOW*);
  val bgcol:int = BLACK;
  val fgintense:bool = true;
  val bgintense:bool = false;
  val bold:bool = true;
  val italic:bool = false;
  val crossed:bool = false;
  val underline:bool = false;
  val on:bool = false;
  val has_bg:bool = false;
in
  makecolor (fgcol:int) (bgcol:int) (fgintense:bool) (bgintense:bool)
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

  SMALL_TYPE_COLOR :=  IGreen;
  LARGE_TYPE_COLOR :=  BGreen;
   HUGE_TYPE_COLOR := BIGreen;

        TYPE_COLOR := BICyan;
        
  FM_VAR_COLOR:=Cyan(*LBLUE*);
  
  PRED_SYMB_COLOR:=predcolor;
  FUNC_SYMB_COLOR:=funccolor;
  PRED_CONST_COLOR:=(!PRED_SYMB_COLOR);
  FUNC_CONST_COLOR:=(!FUNC_SYMB_COLOR);
  ();

use_color ();


fun Colorise (COLORREF:string ref) (s:string) : string =
(
  "" ^ (!COLORREF) ^ "" ^ (s) ^ "" ^ (!USUAL_COLOR) ^ ""
);

fun sco s = Colorise SMALL_TYPE_COLOR s;
fun lco s = Colorise LARGE_TYPE_COLOR s;
fun hco s = Colorise  HUGE_TYPE_COLOR s;

