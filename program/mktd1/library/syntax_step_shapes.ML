(* How the closed formulas about NotFreeCodes(x) and SubstitutionPairs(x,s) are written, GitLab #8557 (plan 10, step 4.7).

   notFreeRule, substitutionRule, scopeRule     one rule of the two classes, by the kinds of the parts of a code,
   notFreeFormula, substitutionFormula, ...     the closed formula of a rule.
   [WHY] A rule with "y = x or ..." gives one closed formula for each case: T derives one of the cases, and which one depends on the code.
   [WHY] For the substitution under a binder the cases are three formulas about ScopeSubstitution, not three formulas for each binder.
   [WHY] The formulas are written once, for codes (syntax_relation_codes.ML) and for the formulas themselves (syntax_premise_proofs.ML): the
   proofs that the codes in the premises are the codes of theorems of T use the second reading. *)
use "mktd1/library/syntax_code_inequality.ML";
structure SyntaxStepShapeKit =
struct
local
  open SyntaxCodeKit
in
  (* the kinds of the parts of a code; a tree is a term, a formula or a list of terms *)
  datatype part = NamePart | VarPart | TreePart
  fun partOf Name = NamePart | partOf Var = VarPart | partOf _ = TreePart
  (* how the formulas are written: 'c for class terms, 'f for formulas *)
  type ('c,'f) writing =
    {var : string -> 'c, member : 'c * 'c -> 'f, unequal : 'c * 'c -> 'f, pair : 'c * 'c -> 'c, tag : int -> 'c, empty : 'c, names : 'c,
     notFree : 'c -> 'c, substitution : 'c * 'c -> 'c, scope : 'c list -> 'f,
     bound : 'c -> 'c,                                            (* the variable with this name, as a part of a code *)
     implies : 'f * 'f -> 'f, all : string * 'f -> 'f,
     related : 'c * 'c * 'c * 'c * 'f -> 'f,                      (* related (r,a,p,q,f): if p in a, q in a and (p,q) in r, then f *)
     isFree : 'c * 'c * 'c * 'f -> 'f}                            (* isFree (r,a,p,f): if p in a and p in r, then f *)
  datatype ('c,'f) premise = One of 'f | Related of 'c * 'c * 'c * 'c | Free of 'c * 'c * 'c
  type ('c,'f) rule = {letters : string list, premises : ('c,'f) premise list, result : 'f}
  (* own: the bound variable is x itself *)
  datatype case_ = Own | Other
  fun binds parts j = List.exists (fn p => p = VarPart) parts andalso j = length parts - 1
  fun codeOf (w : ('c,'f) writing) tag parts ts =
    let
      val args = ListPair.map (fn (VarPart,t) => #bound w t | (_,t) => t) (parts,ts)
      fun list [] = #empty w | list [t] = t | list (t :: ts) = #pair w (t,list ts)
    in case tag of SOME k => #pair w (k,list args) | NONE => list args end
  (* the class of each part, for the classes of the trees *)
  fun classesOf (w : ('c,'f) writing) parts trees =
    let fun go (TreePart :: ps,c :: cs) = c :: go (ps,cs)
          | go (_ :: ps,cs) = #names w :: go (ps,cs)
          | go ([],_) = []
    in go (parts,trees) end
  fun indexed xs = ListPair.zip (List.tabulate (length xs,fn i => i),xs)
  val isVariable = fn parts => parts = [NamePart]

  (* x is not free in the code with these parts *)
  fun notFreeRule (w : ('c,'f) writing) which tag parts trees (x,ts) =
    let
      fun part (j,(kind,(t,c))) =
        if kind = TreePart andalso not (which = Own andalso binds parts j) then Free (#notFree w x,c,t) else One (#member w (t,c))
    in {premises = map part (indexed (ListPair.zip (parts,ListPair.zip (ts,classesOf w parts trees))))
                   @ (if isVariable parts then [One (#unequal w (hd ts,x))] else []),
        result = #member w (codeOf w tag parts ts,#notFree w x)} end
  (* putting s for x takes the code with the parts ts to the code with the parts us *)
  fun substitutionRule (w : ('c,'f) writing) tag parts trees (x,s,ts,us) =
    let
      val r = #substitution w (x,s)
      val y = ListPair.foldl (fn (VarPart,t,_) => SOME t | (_,_,found) => found) NONE (parts,ts)
      fun part (j,(kind,((t,u),c))) = case kind of
          NamePart => [One (#member w (t,c))]
        | VarPart => []
        | TreePart => if binds parts j then [One (#scope w [x,s,valOf y,c,t,u,r])] else [Related (r,c,t,u)]
    in {premises = List.concat (map part (indexed (ListPair.zip (parts,ListPair.zip (ListPair.zip (ts,us),classesOf w parts trees)))))
                   @ (if isVariable parts then [One (#unequal w (hd ts,x))] else []),
        result = #member w (#pair w (codeOf w tag parts ts,codeOf w tag parts us),r)} end
  (* the variable x itself becomes s *)
  fun ownVariableRule (w : ('c,'f) writing) tag class (x,s) =
    {premises = [One (#member w (x,#names w)),One (#member w (s,class))],
     result = #member w (#pair w (#pair w (tag,x),s),#substitution w (x,s))}
  (* what makes ScopeSubstitution(x,s,y,A,p,q,SubstitutionPairs(x,s)) true: y = x and q = p, or x is not free in p, or y is not free in s *)
  datatype scopeCase = Bound | NotFreeInPart | NotFreeInValue
  fun scopeRule (w : ('c,'f) writing) which (x,s,y,a,p,q) =
    let val r = #substitution w (x,s)
    in case which of
         Bound => {premises = [One (#member w (x,#names w)),One (#member w (p,a))],result = #scope w [x,s,x,a,p,p,r]}
       | _ => {premises = [One (#member w (y,#names w)),Related (r,a,p,q),One (#unequal w (y,x)),
                           One (if which = NotFreeInPart then #member w (p,#notFree w x) else #member w (s,#notFree w y))],
               result = #scope w [x,s,y,a,p,q,r]} end

  (* ---- the closed formulas ---- *)
  fun closed (w : ('c,'f) writing) letters {premises,result} =
    List.foldr (fn (v,f) => #all w (v,f))
      (List.foldr (fn (One p,f) => #implies w (p,f) | (Related (r,a,p,q),f) => #related w (r,a,p,q,f)
                    | (Free (r,a,p),f) => #isFree w (r,a,p,f)) result premises) letters
  (* the letters of the parts, and of their images. [WHY] A code with a name as a part has one tree, so u is free for the name; each letter has
     a constant of its own below, so the letters are few. *)
  val treeLetters = [("p","q"),("u","v"),("a","b")]
  fun partLetters parts =
    let fun go (NamePart :: ps,ls) = ("u","u") :: go (ps,ls)
          | go (VarPart :: ps,ls) = ("y","y") :: go (ps,ls)
          | go (TreePart :: ps,l :: ls) = l :: go (ps,ls)
          | go _ = []
    in go (parts,treeLetters) end
  fun notFreeLetters which parts =
    "x" :: List.mapPartial (fn (VarPart,(l,_)) => if which = Own then NONE else SOME l | (_,(l,_)) => SOME l) (ListPair.zip (parts,partLetters parts))
  fun substitutionLetters parts = "x" :: "s" :: List.concat (map (fn (l,l') => if l = l' then [l] else [l,l']) (partLetters parts))
  fun notFreeFormula w which tag parts trees =
    let val ts = ListPair.map (fn (VarPart,(l,_)) => #var w (if which = Own then "x" else l) | (_,(l,_)) => #var w l) (parts,partLetters parts)
    in closed w (notFreeLetters which parts) (notFreeRule w which tag parts trees (#var w "x",ts)) end
  fun substitutionFormula w tag parts trees =
    let val ls = partLetters parts
    in closed w (substitutionLetters parts)
         (substitutionRule w tag parts trees (#var w "x",#var w "s",map (#var w o #1) ls,map (#var w o #2) ls)) end
  fun ownVariableFormula w tag class = closed w ["x","s"] (ownVariableRule w tag class (#var w "x",#var w "s"))
  fun scopeLetters Bound = ["x","s","a","p"] | scopeLetters _ = ["x","s","y","a","p","q"]
  fun scopeFormula w which =
    let val v = #var w in closed w (scopeLetters which) (scopeRule w which (v "x",v "s",v "y",v "a",v "p",v "q")) end
end
end;
