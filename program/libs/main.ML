structure LibsMain = struct
  fun main() = (
    print_endl "main_begin";
    (let
    in
      ()
    end) handle
      excErr msg => print ("Caught exception: " ^ msg ^ "\n");
    print_endl "main_end";
    ()
  );
end;

fun libs_main () = LibsMain.main ();
