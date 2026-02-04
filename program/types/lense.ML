type 'a dStr_lens = (dStr.state, 'a) lens;

val typLens : Large.Col.Expression dStr_lens = {
  field_get = fn p => #field_stored_typ p,
  field_set = fn new_typ => fn p => {
    field_stored_typ     = new_typ,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = #field_innerflag p,
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}


val aqLens : bool dStr_lens = {
  field_get = fn p => #field_already_quoted p,
  field_set = fn new_already_quoted => fn p => {
    (*
    field_cur   = #field_cur   p,
    field_bound = #field_bound p,
    field_cnt   = new_cnt
    *)
    field_stored_typ     = #field_stored_typ p,
    field_already_quoted   = new_already_quoted,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = #field_innerflag p,    
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}
(*
val avLens : bool dStr_lens = {
  field_get = fn p => #field_already_variable p,
  field_set = fn new_already_variable => fn p => {
    field_stored_typ     = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    field_already_variable = new_already_variable,
    field_flag             = #field_flag p,
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}
*)
val flagLens : bool dStr_lens = {
  field_get = fn p => #field_flag p,
  field_set = fn new_flag => fn p => {
    field_stored_typ       = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = new_flag,
    field_innerflag        = #field_innerflag p,
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}

val innerflagLens : bool dStr_lens = {
  field_get = fn p => #field_innerflag p,
  field_set = fn new_innerflag => fn p => {
    field_stored_typ       = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = new_innerflag,
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}

val boundLens : TyVarList dStr_lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {
    field_stored_typ     = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = #field_innerflag p,
    field_bound            = new_bound,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}

val isBinderLens : bool dStr_lens = {
  field_get = fn p => #field_isBinder p,
  field_set = fn new_isBinder => fn p => {
    field_stored_typ     = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = #field_innerflag p,
    field_bound            = #field_bound p,
    field_isBinder         = new_isBinder,
    field_suppress_typ_once= #field_suppress_typ_once p
  }
}

val suppress_typ_onceLens : bool dStr_lens = {
  field_get = fn p => #field_suppress_typ_once p,
  field_set = fn new_suppress_typ_once => fn p => {
    field_stored_typ     = #field_stored_typ p,
    field_already_quoted   = #field_already_quoted p,
    (*field_already_variable = #field_already_variable p,*)
    field_flag             = #field_flag p,
    field_innerflag        = #field_innerflag p,
    field_bound            = #field_bound p,
    field_isBinder         = #field_isBinder p,
    field_suppress_typ_once= new_suppress_typ_once
  }
}


fun set_stored_typ sto_ty dsz = (#field_set typLens) (sto_ty) dsz;

fun alqu    dsz = (#field_set aqLens) (true ) dsz;
fun aqreset dsz = (#field_set aqLens) (false) dsz;(*change name*)

(**
fun alva    dsz = (#field_set avLens) (true ) dsz;
fun nova    dsz = (#field_set avLens) (false) dsz;
**)

fun flagon   dsz = (#field_set flagLens) (true ) dsz;
fun flagoff  dsz = (#field_set flagLens) (false) dsz;

fun innerflagon   dsz = (#field_set innerflagLens) (true ) dsz;
fun innerflagoff  dsz = (#field_set innerflagLens) (false) dsz;


fun mkbound dsz = (#field_set isBinderLens) (true ) dsz;
fun mkfree  dsz = (#field_set isBinderLens) (false) dsz;

fun mksupp    dsz = (#field_set suppress_typ_onceLens) (true ) dsz;
fun mkunsupp  dsz = (#field_set suppress_typ_onceLens) (false) dsz;
