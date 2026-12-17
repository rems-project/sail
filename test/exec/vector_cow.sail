default Order dec

$include <prelude.sail>
$include <generic_equality.sail>
$include <string.sail>

overload operator ^ = {concat_str}

// Vector copies share their data in the C backend. An update must not
// change the other copies.

register R : vector(4, bits(8))

val print_ints : (string, vector(3, int)) -> unit

function print_ints(name, v) = {
    print_int(name ^ "[0] = ", v[0]);
    print_int(name ^ "[1] = ", v[1]);
    print_int(name ^ "[2] = ", v[2])
}

val set_first : vector(3, int) -> vector(3, int)

function set_first(v) = {
    var w = v;
    w[0] = 99;
    w
}

val main : unit -> unit

function main() = {
    R = [0x04, 0x03, 0x02, 0x01];
    let a = R;
    R[0] = 0xAB;
    print_bits("R[0] = ", R[0]);
    print_bits("a[0] = ", a[0]);

    var v : vector(3, int) = [3, 2, 1];
    let w = v;
    v[1] = 20;
    print_ints("v", v);
    print_ints("w", w);
    print_ints("set_first(w)", set_first(w));
    print_ints("w", w);
    let c = w;
    print_endline(if c == w then "c == w" else "c != w");
    print_endline(if v == w then "v == w" else "v != w");

    var s : vector(2, string) = ["b", "a"];
    let t = s;
    s[0] = "x";
    print_endline("s = " ^ s[1] ^ s[0] ^ ", t = " ^ t[1] ^ t[0]);

    var m : vector(2, vector(2, int)) = [[4, 3], [2, 1]];
    let n = m;
    m[0] = [m[0] with 1 = 30];
    print_int("m[0][1] = ", m[0][1]);
    print_int("n[0][1] = ", n[0][1]);

    let e : vector(0, int) = [];
    let f = e;
    print_int("length(f) = ", length(f))
}
