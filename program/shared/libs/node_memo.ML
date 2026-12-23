(**
  program/shared/libs/node_memo.ML

  Tables over the nodes of an immutable shared structure (proof terms), keyed by identity.

  [WHY] #8222: a proof term is a tree whose subproofs are shared in memory.  A proof checker that walks
  the tree visits a subproof once per use, and the uses multiply at every level: one library
  theorem with 60 thousand distinct nodes kept the detached site run busy for half an hour.  With
  a table every distinct node is visited once.

  Soundness: `same` may answer true only for equal nodes.  PolyML.pointerEq does: two references to
  one immutable object are equal.  An answer false for equal nodes only repeats work, so on an
  SML system without pointer equality `fun same _ = false` is correct (and slow).  This is the
  only file of the proof checker that uses it.  The hash only selects a bucket; a poor one costs time.

  [WHY] 2026-12-17: a key whose hash is NONE is not stored; its value is computed at every lookup.
  The hash of a proof node describes the shape of its subproof, and most nodes of a proof are the
  roots of small subproofs of a few shapes: one library proof had 31 thousand identity leaves in
  one bucket, and walking it compared a thousand million pairs.  A subproof below a fixed size is
  computed again faster than it is found, and its size bounds the repeated work.
**)
structure NodeMemo :> sig
  type ('k, 'v) table
  (* new hash: hash k = NONE for a key cheap enough to compute at every lookup *)
  val new : ('k -> int option) -> ('k, 'v) table
  (* lookup t k compute: the value stored for k, or compute (), stored under k if k has a hash *)
  val lookup : ('k, 'v) table -> 'k -> (unit -> 'v) -> 'v
end =
struct
  fun same (a, b) = PolyML.pointerEq (a, b)

  type ('k, 'v) table = {hash : 'k -> int option, count : int ref,
                         buckets : (int * 'k * 'v) list Array.array ref}

  fun new hash = {hash = hash, count = ref 0, buckets = ref (Array.array (64, []))}

  fun insert buckets (entry as (h, _, _)) =
    let val i = h mod Array.length buckets
    in Array.update (buckets, i, entry :: Array.sub (buckets, i)) end

  fun grow buckets =
    let val bigger = Array.array (4 * Array.length (!buckets), [])
    in Array.app (List.app (insert bigger)) (!buckets); buckets := bigger end

  fun lookup ({hash, count, buckets} : ('k, 'v) table) k compute =
    case hash k of
        NONE => compute ()
      | SOME h =>
          (case List.find (fn (h', k', _) => h' = h andalso same (k, k'))
                          (Array.sub (!buckets, h mod Array.length (!buckets))) of
               SOME (_, _, v) => v
             | NONE =>
                 let val v = compute ()
                 in if !count > 2 * Array.length (!buckets) then grow buckets else ();
                    insert (!buckets) (h, k, v);
                    count := !count + 1;
                    v
                 end)
end;
