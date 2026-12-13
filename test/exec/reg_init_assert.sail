default Order dec
$include <prelude.sail>

function f(b : bool) -> int = {
  assert(b);
  10
}

register R : int = f(true)

let v : int = {
  let x : int = f(true);
  assert(x == 10);
  x + 1
}

val main : unit -> unit

function main() = {
  assert(R == 10);
  assert(v == 11);
  print_endline("ok")
}
