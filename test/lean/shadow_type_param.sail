default Order dec

$include <prelude.sail>

struct my_type = {
  x : int,
}

// TODO: the parameter named `my_type` shadows the struct type `my_type` in
// Lean, so the return type and SailME annotation should qualify `Out.my_type`
// instead of emitting bare `my_type`.
val f : (bool, my_type) -> (bool, my_type)
function f(b, my_type) = {
  (b, my_type)
}

val g : (bool, my_type) -> (bool, my_type)
function g(b, my_type) = {
  if b then return (true, my_type);
  (false, my_type)
}

val main : unit -> unit
function main() = {
  let (_, _) = f(true, struct { x = 1 });
  let (_, _) = g(true, struct { x = 2 });
  ()
}
