default Order dec

$include <prelude.sail>

val g : (unit, bool) -> bool
function g(u, b) = {
  u;
  b
}

function main() -> unit = {
  if g(assert(true, "message"), true) then {
    print_endline("ok")
  }
}
