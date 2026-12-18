default Order dec
$include <prelude.sail>

// A remainder with a range result, so that -O --c-int128 uses tmod_int128_int.
val rem_s = pure {coq: "Z.rem", lean: "Int.tmod", _: "tmod_int"} : forall 'n 'm, - (2 ^ 127) <= 'n <= 2 ^ 127 - 1.
  (int('n), int('m)) -> {'r, - (2 ^ 127) <= 'r <= 2 ^ 127 - 1. int('r)}

val main : unit -> unit

function main() = {
    let x : bits(128) = 0x80000000000000000000000000000000;
    let i = signed(x);
    print_int("i = ", i);
    let d : int = -1;
    print_int("i rem -1 = ", rem_s(i, d))
}
