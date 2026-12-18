default Order dec
$include <prelude.sail>

// truncate and extend to a length of type int, narrowed by flow typing. The
// length is still stored as an arbitrary-precision integer.

val narrowed : (bits(64), int) -> unit

function narrowed(v, n) = {
    if 1 <= n & n <= 64 then {
        print_bits("truncate = ", truncate(v, n));
        let b : bits(8) = 0x90;
        print_bits("zero_extend = ", sail_zero_extend(b, if n < 8 then 8 else n));
        print_bits("sign_extend = ", sail_sign_extend(b, if n < 8 then 8 else n))
    }
}

val main : unit -> unit

function main() = {
    let a : bits(64) = 0x0123456789ABCDEF;
    narrowed(a, 4);
    narrowed(a, 12);
    narrowed(a, 64)
}
