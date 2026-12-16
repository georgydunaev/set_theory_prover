(**
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
**)
(**
https://www.rapidtables.com/convert/number/octal-to-decimal.html
\027 is \033, but in octal format
**)
type ColorCode    = string;
type ColorCodeRef = string ref;

(*# Reset *)
val Color_Off = (g_esc ^ "[0m")       (*# Text Reset*)

(*# Regular Colors*)
val Black  = (g_esc ^ "[0;30m")
val Red    = (g_esc ^ "[0;31m")
val Green  = (g_esc ^ "[0;32m")
val Yellow = (g_esc ^ "[0;33m")
val Blue   = (g_esc ^ "[0;34m")
val Purple = (g_esc ^ "[0;35m")
val Cyan   = (g_esc ^ "[0;36m")
val White  = (g_esc ^ "[0;37m")

(*# Bold*)
val BBlack  = (g_esc ^ "[1;30m")
val BRed    = (g_esc ^ "[1;31m")
val BGreen  = (g_esc ^ "[1;32m")
val BYellow = (g_esc ^ "[1;33m")
val BBlue   = (g_esc ^ "[1;34m")
val BPurple = (g_esc ^ "[1;35m")
val BCyan   = (g_esc ^ "[1;36m")
val BWhite  = (g_esc ^ "[1;37m")

(*# Underline*)
val UBlack  = (g_esc ^ "[4;30m")
val URed    = (g_esc ^ "[4;31m")
val UGreen  = (g_esc ^ "[4;32m")
val UYellow = (g_esc ^ "[4;33m")
val UBlue   = (g_esc ^ "[4;34m")
val UPurple = (g_esc ^ "[4;35m")
val UCyan   = (g_esc ^ "[4;36m")
val UWhite  = (g_esc ^ "[4;37m")

(*# Background*)
val On_Black  = (g_esc ^ "[40m")
val On_Red    = (g_esc ^ "[41m")
val On_Green  = (g_esc ^ "[42m")
val On_Yellow = (g_esc ^ "[43m")
val On_Blue   = (g_esc ^ "[44m")
val On_Purple = (g_esc ^ "[45m")
val On_Cyan   = (g_esc ^ "[46m")
val On_White  = (g_esc ^ "[47m")

(*# High Intensity*)
val IBlack  = (g_esc ^ "[0;90m")
val IRed    = (g_esc ^ "[0;91m")
val IGreen  = (g_esc ^ "[0;92m")
val IYellow = (g_esc ^ "[0;93m")
val IBlue   = (g_esc ^ "[0;94m")
val IPurple = (g_esc ^ "[0;95m")
val ICyan   = (g_esc ^ "[0;96m")
val IWhite  = (g_esc ^ "[0;97m")

(*# Bold High Intensity*)
val BIBlack  = (g_esc ^ "[1;90m")
val BIRed    = (g_esc ^ "[1;91m")
val BIGreen  = (g_esc ^ "[1;92m")
val BIYellow = (g_esc ^ "[1;93m")
val BIBlue   = (g_esc ^ "[1;94m")
val BIPurple = (g_esc ^ "[1;95m")
val BICyan   = (g_esc ^ "[1;96m")
val BIWhite  = (g_esc ^ "[1;97m")

(*# High Intensity backgrounds*)
val On_IBlack  = (g_esc ^ "[0;100m")
val On_IRed    = (g_esc ^ "[0;101m")
val On_IGreen  = (g_esc ^ "[0;102m")
val On_IYellow = (g_esc ^ "[0;103m")
val On_IBlue   = (g_esc ^ "[0;104m")
val On_IPurple = (g_esc ^ "[0;105m")
val On_ICyan   = (g_esc ^ "[0;106m")
val On_IWhite  = (g_esc ^ "[0;107m")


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
    (Color_Off ^ (g_esc ^ "[") ^ codes ^ "m")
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

val sectioncolor =
let
val fgcol    :int  = BLUE;
val bgcol    :int  = WHITE;
val fgintense:bool = false;
val bgintense:bool = false;
val bold     :bool = true;
val italic   :bool = false;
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
  val fgcol    :int = w ;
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

val sectypecolor1 = sectypecolor_f YELLOW;
val sectypecolor2 = sectypecolor_f PURPLE;
val sectypecolor3 = sectypecolor_f GREEN ;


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
  val fgcol:int = BLUE;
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
  USUAL_COLOR:=Color_Off;

  BOUND_OBJ_VAR_COLOR:=IYellow;
   FREE_OBJ_VAR_COLOR:=IRed;

  BOUND_FM_VAR_COLOR:=IBlue;
   FREE_FM_VAR_COLOR:=IPurple;

  SMALL_TYPE_COLOR :=  IGreen;
  LARGE_TYPE_COLOR :=  BGreen;
   HUGE_TYPE_COLOR := BIGreen;

        TYPE_COLOR := BICyan;
        
  FM_VAR_COLOR:=Cyan;
  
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

