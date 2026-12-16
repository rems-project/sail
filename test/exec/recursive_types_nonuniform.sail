default Order dec

$include <prelude.sail>

// A mutually recursive group where the recursive occurrences of the
// types are not uniform in their parameters, requiring polymorphic
// recursion to traverse. Many theorem prover targets do not support
// this.

struct Foo('a : Int) = {
  len : int('a),
  next : Bar(unit),
}

and union Bar('a : Type) = {
  Done : 'a,
  More : Foo(32),
}

val bar_depth : forall ('a : Type). Bar('a) -> int

function bar_depth(b) = match b {
  Done(_) => 0,
  More(foo) => 1 + bar_depth(foo.next),
}

val main : unit -> unit

function main() = {
  let b : Bar(unit) = More(struct { len = 32, next = More(struct { len = 32, next = Done() }) });
  print_int("bar = ", bar_depth(b));
}
