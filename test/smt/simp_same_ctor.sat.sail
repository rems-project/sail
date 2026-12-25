default Order dec

$include <prelude.sail>

union U = {
  A : bits(8),
  B : bits(8),
}

$counterexample
function prop(u: U) -> bool = {
  let r : bits(8) = match u {
    A(x) => x,
    B(_) => 0x00,
  };
  match u {
    A(_) => r == 0x00,
    B(_) => true,
  }
}
