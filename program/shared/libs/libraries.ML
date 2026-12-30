(* program/shared/libs/libraries.ML: libraries that name at their beginning the libraries that they need:
     use "mktds/mktds_deduction.ML";
   Rules (operator, 2026-12-29): a library is loaded once, also when several libraries use it; it never uses itself, not even through others.
   `use` has this meaning after the declaration  val use = Libraries.load;  which the file that loads the libraries of a system makes first.
   tools/libraries.py checks the libraries of a system by it, only those that a change can affect. *)
structure Libraries =
struct
  exception Circular of string
  val loaded : string list ref = ref []
  val open_now : string list ref = ref []                (* the libraries that are being loaded, the innermost first *)
  val after : (string -> unit) ref = ref (fn _ => ())    (* called with each library as soon as it is loaded *)

  (* loads a library that is no Standard ML; mktd1_reader.ML sets it for .mktd1 files *)
  val read : (string -> unit) ref = ref (fn file => raise Fail ("no reader is loaded for the library " ^ file))

  fun member (x : string) xs = List.exists (fn y => y = x) xs

  fun load file =
    if member file (!loaded) then ()
    else if member file (!open_now) then
      raise Circular (String.concatWith " uses " (List.rev (file :: !open_now)))
    else
      let val outer = !open_now
      in open_now := file :: outer;
         (if String.isSuffix ".ML" file then PolyML.use file else !read file) handle e => (open_now := outer; raise e);
         open_now := outer;
         loaded := file :: !loaded;
         !after file
      end
end;
