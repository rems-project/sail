default Order dec

$include <prelude.sail>

union opt('a: Type) = {
  Val: 'a,
  Nothing: unit,
}

register R : opt(bits(32)) = Nothing()

register V : vector(2, opt(bits(8))) = [Nothing(), Nothing()]

val show : forall 'n. opt(bits('n)) -> unit

function show(Val(v)) = print_bits("val ", v)
and show(Nothing()) = print_endline("nothing")

val lshow : forall 'n. list(opt(bits('n))) -> unit

function lshow(l) = match l {
  [||] => (),
  x :: xs => {
    show(x);
    lshow(xs)
  },
}

val first : forall ('a : Type). (list(opt('a)), 'a) -> 'a

function first(l, d) = match l {
  Val(x) :: _ => x,
  _ => d,
}

val bshow : forall 'n. list(opt(vector(2, bits('n)))) -> unit

function bshow(l) = match l {
  [||] => (),
  Val(v) :: xs => {
    print_bits("bytes ", v[0]);
    bshow(xs)
  },
  Nothing() :: xs => {
    print_endline("nothing");
    bshow(xs)
  },
}

val rshow : forall 'n. register(opt(bits('n))) -> unit

function rshow(r) = show(*r)

val rset : forall 'n, 'n > 0. (register(opt(bits('n))), bits('n)) -> unit

function rset(r, x) = {
  (*r) = Val(x)
}

val cons : opt(bits(8)) -> list(opt(bits(8)))

function cons(x) = x :: [|Nothing()|]

function main() -> unit = {
  let a : list(opt(bits(32))) = [|Val(0xdeadbeef), Nothing()|];
  lshow(a);
  print_bits("first ", first(a, 0x00000000));
  let b : list(opt(bits(8))) = cons(Val(0xab));
  lshow(b);
  match b {
    Val(v) :: _ => print_bits("hd ", v),
    _ => print_endline("other"),
  };
  let c : list(opt(vector(2, bits(8)))) = [|Val([0x12, 0x34]), Nothing()|];
  bshow(c);
  rshow(ref R);
  rset(ref R, 0xcafef00d);
  rshow(ref R);
  match R {
    Val(v) => print_bits("R ", v),
    Nothing() => print_endline("nothing"),
  };
  V[1] = Val(0x56);
  match V[1] {
    Val(v) => print_bits("V ", v),
    Nothing() => print_endline("nothing"),
  }
}
