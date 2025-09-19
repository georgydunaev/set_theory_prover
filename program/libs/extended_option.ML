
fun curry f x y = f (x, y);


structure Option =
struct
  
fun (*Option_*)map_pair
  (f:('a*'b)->'c)
  ((ao,bo):('a option)*('b option)) : 'c option =
  case (ao,bo) of
    (SOME a, SOME b) => SOME (f (a,b))
  |                _ => NONE
;


fun (*Option_*)mymap2 (f:'a->'b->'c) (ao:'a option) (bo:'b option) : 'c option =
  case (ao,bo) of
    (SOME a, SOME b) => SOME (f a b)
  | _ => NONE
;

fun (*Option_*)mymap3 (f:'a->'b->'c->'d) (ao:'a option) (bo:'b option) (co:'c option) : 'd option =
  case (ao,bo,co) of
    (SOME a, SOME b, SOME c) => SOME (f a b c)
  | _ => NONE
;

fun sequenceOptions (l : 'a option list) : 'a list option =
  case l of
    []           => SOME []
  | (NONE :: _ ) => NONE
  | (SOME x :: xs) =>
      case sequenceOptions xs of
        NONE    => NONE
      | SOME ys => SOME (x :: ys)
;

fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  let
    val q = ((*Option_*)mymap2 f a b)
  in
    (isSome q) andalso (valOf q)
  end;

  open Option;
end;
