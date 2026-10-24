signature CONTAINER =
sig
    type elem
    type collection
end

signature ITERABLE =
sig
    include CONTAINER
    val next : collection -> (elem * collection) option
end

signature FOLD =
sig
    include CONTAINER
    val fold : (elem * 'b -> 'b) -> 'b -> collection -> 'b
end

functor FoldFunctor(Iter : ITERABLE) :> FOLD =
struct
    type elem = Iter.elem
    type collection = Iter.collection

    fun fold f e xs =
        case Iter.next xs of
            NONE => e
          | SOME (x, xs') => fold f (f (x, e)) xs'
end

