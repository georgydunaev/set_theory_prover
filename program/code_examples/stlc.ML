datatype stlc = 
datatype Type = 
    mcst of string (* Type constants; not visible from the outside *)
  | mvar of string (* Type variables: 'a, 'b, 'c, ... *)
  | mimp of Type * Type
(*
  | prop (*temporary, for clarity*)
  | form (*temporary, for clarity*)
  | term (*temporary, for clarity*)
*)
and Obj =
    ocst of (Type Name)         (* Object constants; not visible from the outside *)
  | ovar of (Type Name)         (* Object variables: x, y, z, ...*)
  | olam of ((Type Name) * Obj) (* Lambda-abstraction of object *)
  | oapp of (Obj * Obj)  
