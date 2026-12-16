(** common abstract functions **)
fun fst (x,_) = x;
fun snd (_,y) = y;
fun times (f:'a->'b) (g:'x->'y) : ('a * 'x) -> ('b * 'y) = (fn (a,x) => (f(a),g(x)));
fun delta x = (x,x);
fun swap ((a,b),(c,d)) = ((a,c),(b,d));

fun curry f x y = f (x,y);
fun uncurry f (x,y) = f x y;

