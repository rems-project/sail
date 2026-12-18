default Order dec

$include <prelude.sail>
$include <generic_equality.sail>

enum E = {A, B, C, D, F}

register R : bool = true
register N : int = 3

val supported : E -> bool

function supported(e) = match e {
  A => true,
  B => R,
  C if N > 2 => false,
  C => true,
  x => x == D,
}

val level : E -> int

function level(e) = match e {
  B => 10,
  _ => if supported(e) then 1 else 0,
}

val show : (string, bool) -> unit

function show(s, b) = print_endline(concat_str(s, if b then " true" else " false"))

// A loop in an arm that the specialized copy cannot reach.
val loops : E -> int

function loops(e) = match e {
  A => 1,
  B => {
    var s : int = 0;
    foreach (i from 0 to 3) {
      s = s + i
    };
    s
  },
  _ => {
    var n : int = N;
    while n > 0 do {
      n = n - 1
    };
    n
  },
}

val main : unit -> unit

function main() = {
  show("A", supported(A));
  show("B", supported(B));
  show("C", supported(C));
  N = 1;
  show("C", supported(C));
  show("D", supported(D));
  show("F", supported(F));
  R = false;
  show("B", supported(B));
  print_int("level(A) = ", level(A));
  print_int("level(B) = ", level(B));
  print_int("level(F) = ", level(F));
  let e : E = if N > 0 then D else A;
  show("e", supported(e));
  print_int("level(e) = ", level(e));
  print_int("loops(A) = ", loops(A));
  print_int("loops(B) = ", loops(B));
  print_int("loops(C) = ", loops(C))
}
