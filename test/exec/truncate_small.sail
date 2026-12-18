default Order dec
$include <prelude.sail>

// truncate of bitvectors of at most 64 bits, to a constant length and to a
// run-time length.

val trunc_var : forall 'n 'm, 0 < 'm <= 'n <= 64. (bits('n), int('m)) -> unit

function trunc_var(v, m) = print_bits("truncate = ", truncate(v, m))

val trunc_fixed : forall 'n, 8 <= 'n <= 64. bits('n) -> unit

function trunc_fixed(v) = {
    let t : bits(8) = truncate(v, 8);
    print_bits("truncate 8 = ", t)
}

val trunc_var64 : forall 'm, 0 < 'm <= 64. int('m) -> unit

function trunc_var64(m) = {
    let v : bits(64) = 0x0123456789ABCDEF;
    print_bits("truncate64 = ", truncate(v, m))
}

// A length of type int, narrowed by flow typing, is still stored as an
// arbitrary-precision integer.
val narrowed : (bits(64), int) -> unit

function narrowed(v, n) = {
    if 0 <= n & n <= 64 then {
        print_bits("truncate narrowed = ", truncate(v, n));
        let b : bits(8) = 0x90;
        print_bits("zero_extend narrowed = ", sail_zero_extend(b, if n < 8 then 8 else n));
        print_bits("sign_extend narrowed = ", sail_sign_extend(b, if n < 8 then 8 else n))
    }
}

val main : unit -> unit

function main() = {
    // Run-time length, fbits and sbits input.
    let a : bits(64) = 0xFEDCBA9876543210;
    trunc_var(a, 1);
    trunc_var(a, 12);
    trunc_var(a, 63);
    trunc_var(a, 64);
    trunc_var(0xABC, 4);
    trunc_var(0b101, 3);
    // Constant length.
    let b : bits(16) = truncate(a, 16);
    print_bits("b = ", b);
    let c : bits(64) = truncate(a, 64);
    print_bits("c = ", c);
    trunc_fixed(a);
    trunc_fixed(0x1234);
    trunc_fixed(0xFF);
    trunc_var64(4);
    trunc_var64(64);
    narrowed(a, 0);
    narrowed(a, 12);
    narrowed(a, 64)
}
