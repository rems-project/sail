default Order dec
$include <prelude.sail>

function f(x : int, b : bool) -> int = match (x, b) {
  (y, true) if y > 0 => 1,
  (0, true) => 2,
  _ => 3,
}

function main() -> unit = print_int("f(-1, true) = ", f(-1, true))
