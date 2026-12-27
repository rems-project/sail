default Order dec
$include <prelude.sail>

// Print bitvectors wider than 32 bits, where the width is not a
// constant, up to the maximum width that the SystemVerilog backend
// uses for such bitvectors by default.

val print_var : forall 'n, 0 < 'n <= 128. bits('n) -> unit

function print_var(x) = print_bits("var ", x)

val main : unit -> unit

function main() = {
    print_var(0b1);
    print_var(0x0F);
    print_var(0xFFFFFFFF);
    print_var(0b100000000000000000000000000000001);
    print_var(0x123456789ABCDEF0);
    print_var(0x0000000000000000);
    print_var(0b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001);
    print_var(0x00112233445566778899AABBCCDDEEFF);
    print_var(0xFFEEDDCCBBAA99887766554433221100)
}
