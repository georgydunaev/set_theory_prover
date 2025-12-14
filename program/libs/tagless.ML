(*https://okmij.org/ftp/tagless-final/course/lecture.pdf*)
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
  val mul : (repr * repr -> repr)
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
  fun mul ((r1:repr),(r2:repr)) =
    ("(" ^ r1 ^ "*" ^ r2 ^ ")");
end

structure FinalString : FinalExp =
struct
  type repr = string;
  structure AddExp = AddString
  structure MulExp = MulString
  (*open AddExp*)
end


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
  fun mul ((r1:repr),(r2:repr)) = (r1 * r2);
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
    mul  of repr*repr
(*| con 'a*)
  ;
end

structure FinalADT_t =
struct
  datatype repr =
    lit  of int
  | neg  of repr
  | plus of repr*repr
  | mul  of repr*repr
  ;
end

structure FinalADT : FinalExp =
struct
  open FinalADT_t
  structure AddExp = FinalADT_t (*sharing type repr = repr*) 
  structure MulExp = FinalADT_t (*sharing type repr = repr*)
end

functor example1 (W:AddExp) = 
struct
  open W
  fun add r1 r2 = plus (r1,r2)
  val content = add (lit 8) (neg (add (lit 1) (lit 2)))
end


structure example1_String = example1(AddString);
structure example1_Int    = example1(AddInt   );
structure example1_ADT    = example1(AddADT   );

example1_String.content;
example1_Int.content;
example1_ADT.content;

