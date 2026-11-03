(* 
Georgy Dunaev
PUBLIC DOMAIN
https://okmij.org/ftp/tagless-final/course/lecture.pdf
*)
val default_depth = 1000;

fun   mute () = (); (* PolyML.print_depth 1; *)
fun unmute () = (); (* PolyML.print_depth default_depth; *)
val _ = unmute ();

signature BASE = 
sig
  type repr
end 
 
signature AddExp =
sig
  (*type repr*)
  include BASE
  val lit  : (int -> repr)
  val neg  : (repr -> repr)
  val plus : (repr * repr -> repr)
end;

signature MulExp =
sig
  include BASE
  val times : (repr * repr -> repr)
end;


signature FinalExp =
sig
  include BASE
  structure AddExp:AddExp where type repr=repr
  structure MulExp:MulExp where type repr=repr
end

structure AddString : AddExp =
struct
  type repr = string;
  fun lit (n:int) = (Int.toString n);
  fun neg (r:repr) = "(-" ^ r ^ ")";
  fun plus ((r1:repr),(r2:repr)) =
    ("(" ^ r1 ^ "+" ^ r2 ^ ")");
end

structure MulString : MulExp =
struct
  type repr = string;
  fun times ((r1:repr),(r2:repr)) =
    ("(" ^ r1 ^ "*" ^ r2 ^ ")");
end

structure FinalString : FinalExp =
struct
  type repr = string;
  structure AddExp = AddString
  structure MulExp = MulString
  (*open AddExp*)
end

(****
Int
****)
structure AddInt : AddExp =
struct
  type repr = int;
  fun lit (n:int) = n;
  fun neg (r:repr) = (0-r);
  fun plus ((r1:repr),(r2:repr)) = (r1 + r2);
end

structure MulInt : MulExp =
struct
  type repr = int;
  fun times ((r1:repr),(r2:repr)) = (r1 * r2);
end

structure FinalInt : FinalExp =
struct
  type repr = int;
  structure AddExp = AddInt
  structure MulExp = MulInt
end


structure AddADT : AddExp =
struct
  datatype repr =
    lit  of int
  | neg  of repr
  | plus of repr*repr
(*| con 'a*)
  ;
end
structure MulADT : MulExp =
struct
  datatype (*'a*)repr =
    times  of repr*repr
(*| con 'a*)
  ;
end

structure FinalADT_t =
struct
  datatype repr =
    lit  of int
  | neg  of repr
  | plus of repr*repr
  | times  of repr*repr
  ;
end

structure FinalADT : FinalExp =
struct
  open FinalADT_t
  structure AddExp = FinalADT_t (*sharing type repr = repr*) 
  structure MulExp = FinalADT_t (*sharing type repr = repr*)
end

(****
Tree
****)
  datatype Tree =
    Leaf  of string
  | Node  of string * (Tree list)
  ;

structure AddTree : AddExp =
struct
  type repr = Tree;
  fun lit (n:int) = Node ("lit",[Leaf (Int.toString n)]);
  fun neg (r:repr) = Node ("neg",[r]);
  fun plus ((r1:repr),(r2:repr)) = Node ("plus",[r1, r2]);
end

structure MulTree : MulExp =
struct
  type repr = Tree;
  fun times ((r1:repr),(r2:repr)) = Node ("times",[r1, r2]);
end


structure FinalTree : FinalExp =
struct
  type repr = Tree;
  structure AddExp = AddTree
  structure MulExp = MulTree
end


functor example1 (W:FinalExp)(*(W:AddExp)*) = 
struct
  open W.AddExp
  fun add r1 r2 = plus (r1,r2)
  val content = add (lit 8) (neg (add (lit 1) (lit 2)))

  open W.MulExp
  fun mul r1 r2 = times (r1,r2)
  val content = mul (lit 3) content
end


structure example1_String = example1(FinalString);
structure example1_Int    = example1(FinalInt   );
structure example1_ADT    = example1(FinalADT   );
structure example1_Tree   = example1(FinalTree  );

example1_String.content;
example1_Int.content;
example1_ADT.content;
example1_Tree.content;
