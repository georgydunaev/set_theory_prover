(* PolyML.print_depth 1000; *)

fun print_endl s = print (s^"\n")

exception excErr of string

fun ERROR s = (raise (excErr s));

fun runSafely f x = (
   SOME (f x)
   handle e =>
     (
       print ("Exception Name = " ^ General.exnName e ^ "\n");
       print ("Exception: " ^ General.exnMessage e ^ "\n");
       NONE
     )
);


(*-----------------------------*)
(*-----------------------------*)


val test_number : int ref = ref 0;
fun inc_ret () : int = (
let
  val n = (!test_number + 1)
in
  test_number := n;
  n
end
);

fun testfun (s:string) (e:unit->'a) : 'a =
let
val _ = print_endl  "=========";
val _ = print_endl (" TEST #"^(Int.toString (inc_ret ())));
val _ = print_endl  "=========";
val _ = print " INPUT"
val _ = print_endl ((*"'"^*)" "^"\""^s^"\""^" "(*^"'"*));
val _ = print ("OUTPUT"^" "^"\"");
val ou = e ();
val _ = print_endl ("\"");
val _ = print_endl "=========";
in
 ou
end;

(* <tests> *)


fun meta_test (s:string) : unit =  (
  let
     val text : string  = "\
\ val _ = (\
\   testfun (         \""^s^"\" )\
\           (fn () => ("^s^") )\
\ );";

        (* [WHY] a name of its own: the gate and the exporters load this file at the same time, and with one
           name for all a process read the file while another wrote it. *)
        val path = OS.FileSys.tmpName ()
        val out_stream = TextIO.openOut path
        val _ = TextIO.output (out_stream, text)
        val _ = TextIO.closeOut out_stream
        fun remove () = OS.FileSys.remove path handle OS.SysErr _ => ()
  in
    (use path handle e => (remove (); raise e));
    remove ()
  end
)
