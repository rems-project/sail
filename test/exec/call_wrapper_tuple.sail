default Order dec
$include <prelude.sail>

// Functions whose pattern names are not their arguments. These look like
// call wrappers, but are not.

// One pattern binds both arguments as a tuple.
val both : (int, int) -> (int, int)

function both(t) = t

// A tuple pattern matches one tuple argument.
val first : ((bits(8), bits(8))) -> bits(8)

function first((a, _)) = a

val first_unsigned : ((bits(8), bits(8))) -> int

function first_unsigned((a, _)) = unsigned(a)

val main : unit -> unit

function main() = {
    let (p, q) = both(5, 6);
    print_int("p = ", p);
    print_int("q = ", q);
    let t = (0x12, 0x34);
    print_bits("first = ", first(t));
    print_int("first_unsigned = ", first_unsigned(t))
}
