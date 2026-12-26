(** Operations on UnorderedList (datatypes in mktd1/pedestal/typetheory.ML).

Every function takes the element order cmp; use the global syntactic order
Sexp.compareBy Codec.enc_T for the element type T, so that the canonical form is the
same in every run, on every machine and after save and load.

[WHY a stable merge sort] It is total and stable, so the result depends only on the
multiset of elements: elements that compare EQUAL are syntactically identical (Codec is
injective), so their relative order is invisible.

[WHY re-normalise after a map] A substitution or any map can change the order of the
elements, so map rebuilds through the sorting constructor; code that rewrites the
elements of an Expre-level list calls normExpre afterwards.
**)
structure UnorderedList = struct

fun merge cmp ([], ys) = ys
  | merge cmp (xs, []) = xs
  | merge cmp (x :: xs, y :: ys) =
      if cmp (y, x) = LESS then y :: merge cmp (x :: xs, ys)
      else x :: merge cmp (xs, y :: ys) ;

fun sort cmp [] = []
  | sort cmp [x] = [x]
  | sort cmp l =
      let val k = List.length l div 2 in
        merge cmp (sort cmp (List.take (l, k)), sort cmp (List.drop (l, k)))
      end ;

fun isSorted cmp (x :: (rest as y :: _)) = cmp (x, y) <> GREATER andalso isSorted cmp rest
  | isSorted _ _ = true ;

(** Object level: 'a UnorderedList_t. **)
fun fromList cmp (l : 'a list) : 'a UnorderedList_t = UnorderedList_id (sort cmp l) ;
fun toList (UnorderedList_id l) = l ;
fun foldl f z u = List.foldl f z (toList u) ;
fun map cmp f u = fromList cmp (List.map f (toList u)) ;
fun union cmp (a, b) = UnorderedList_id (merge cmp (toList a, toList b)) ;
fun check cmp (u as UnorderedList_id l) =
  if isSorted cmp l then u else raise Sexp.Codec "UnorderedList_t: not sorted" ;

(** Expre level: 'a erpxE_UnorderedList_Expre sion. spine reads the elements along the
injected chain and the tail (NONE for the empty end, SOME e for a non-injected e). **)
fun spine (EInject (HUL LpNil)) = ([], NONE)
  | spine (EInject (HUL (LpCons (h, t)))) =
      let val (hs, r) = spine t in (h :: hs, r) end
  | spine e = ([], SOME e) ;

fun build ([], NONE) = EInject (HUL LpNil)
  | build ([], SOME e) = e
  | build (h :: hs, r) = EInject (HUL (LpCons (h, build (hs, r)))) ;

fun fromListExpre cmp (l, tail) = build (sort cmp l, tail) ;
fun normExpre cmp e = let val (l, r) = spine e in build (sort cmp l, r) end ;

(** Used by the Codec decoders on each cell: the head is not above the next element.
Checking every cell checks the whole chain. **)
fun checkExpre cmp (c as HUL (LpCons (h, EInject (HUL (LpCons (h2, _)))))) =
      if cmp (h, h2) = GREATER then raise Sexp.Codec "UnorderedList_Expre: not sorted" else c
  | checkExpre _ c = c ;

end ;
