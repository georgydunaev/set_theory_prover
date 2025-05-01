
open Universal

val x1 : int tag = tag ();
val x2 : int tag = tag ();
val u : universal = tagInject x1 3;
val r = tagProject x1 u;

