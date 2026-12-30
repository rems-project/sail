default Order dec

$include <prelude.sail>

function f() -> string = {
  print_endline("f called");
  "message"
}

function main() -> unit = {
  assert(true, f());
  print_endline("ok")
}
