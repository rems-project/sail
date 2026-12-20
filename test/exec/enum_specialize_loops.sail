default Order dec

$include <prelude.sail>
$include <generic_equality.sail>

enum E = {A, B, C}

register N : int = 3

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
  print_int("loops(A) = ", loops(A));
  print_int("loops(B) = ", loops(B));
  print_int("loops(C) = ", loops(C))
}
