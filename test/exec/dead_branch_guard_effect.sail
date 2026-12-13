default Order dec

$include <prelude.sail>

val main : unit -> unit

function main() = {
  let x = 0b0;
  match x {
    0b0 if { print_endline("Evaluated"); false } => print_endline("fail"),
    0b1 => print_endline("fail"),
    0b0 => print_endline("ok"),
  }
}
