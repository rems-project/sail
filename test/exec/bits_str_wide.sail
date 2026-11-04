default Order dec
$include <prelude.sail>

// Convert bitvectors wider than 32 bits to strings.

val main : unit -> unit

function main() = {
    let a : bits(64) = 0x123456789ABCDEF0;
    let b : bits(33) = 0b100000000000000000000000000000001;
    let c : bits(64) = 0x0000000000000001;
    let d : bits(128) = 0xFFEEDDCCBBAA99887766554433221100;
    let e : bits(5) = 0b00101;
    print_endline(bits_str(a));
    print_endline(bits_str(b));
    print_endline(bits_str(c));
    print_endline(bits_str(d));
    print_endline(bits_str(e))
}
