default Order dec
$include <prelude.sail>

// A negative shift amount or start shifts the other way.

register A : int = 0

val shifts : forall 'n, 'n >= 1. bits('n) -> unit

function shifts(x) = {
    print_bits("shiftl ", sail_shiftleft(x, A));
    print_bits("shiftr ", sail_shiftright(x, A));
    print_bits("arith_shiftr ", sail_arith_shiftright(x, A))
}

val slices : int -> unit

function slices(n) = {
    print_bits("get_slice_int 8 ", get_slice_int(8, n, A));
    print_bits("get_slice_int 72 ", get_slice_int(72, n, A));
    print_int("set_slice_int 8 ", set_slice_int(8, n, A, 0xA5));
    print_int("set_slice_int 72 ", set_slice_int(72, n, A, 0xC3_0000_0000_0000_00A5))
}

val main : unit -> unit

function main() = {
    foreach (i from 0 to 5) {
        A = if i == 0 then 3 else if i == 1 then -2 else if i == 2 then -8 else if i == 3 then -9 else if i == 4 then -72 else -200;
        print_int("amount ", A);
        shifts(0x98);
        shifts(0x8000_0000_0000_0000_01);
        slices(4660);
        slices(-4660);
        slices(1375488932539311398658885)
    }
}
