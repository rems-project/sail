default Order dec

$include <prelude.sail>

// Every type in a recursive group must have the same parameters
struct Foo('a : Int) = {
  len : int('a),
  next : Bar(unit),
}

and union Bar('a : Type) = {
  Done : 'a,
  More : Foo(32),
}
