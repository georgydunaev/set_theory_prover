structure proverTheory :> proverTheory =
struct
  
  val _ = if !Globals.print_thy_loads
    then TextIO.print "Loading proverTheory ... "
    else ()
  
  open Type Term Thm
  local open lprefix_lubTheory miscTheory in end;
  
  structure TDB = struct
    val thydata = 
      TheoryReader.load_thydata "prover"
        (holpathdb.subst_pathvars "/mirror/prover/HOL_prover/proverTheory.dat")
    fun find s = Redblackmap.find (thydata,s)
  end
  
  
  
val _ = if !Globals.print_thy_loads then TextIO.print "done\n" else ()
val _ = Theory.load_complete "prover"

val prover_grammars = valOf (Parse.grammarDB {thyname = "prover"})
end
