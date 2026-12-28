default Order dec
$include <prelude.sail>

// The type checker generates the type variables for `orig` and `idx`, and
// freshens them for the recursive call, which should still pass `orig`.
val first_match : (nat, nat, list(int)) -> nat
function first_match(orig, idx, xs) = match xs {
  [||] => orig,
  x :: rest => if x == idx then idx else first_match(orig, idx + 1, rest),
}
