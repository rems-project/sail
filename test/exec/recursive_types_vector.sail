default Order dec

$include <prelude.sail>
$include <vector.sail>

// A recursive type that occurs within a vector

union Expr = {
  Lit : bits(32),
  Add : (Expr, Expr),
  Args : vector(2, Expr),
}

val eval : Expr -> bits(32)

function eval(e) = match e {
  Lit(n) => n,
  Add(x, y) => eval(x) + eval(y),
  Args(v) => eval(v[0]) + eval(v[1]),
}

val main : unit -> unit

function main() = {
  let e : Expr = Add(Lit(0x0000_0001), Args([Lit(0x0000_0002), Add(Lit(0x0000_0003), Lit(0x0000_0004))]));
  print_bits("e = ", eval(e));
}
