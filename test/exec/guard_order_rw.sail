default Order dec

$include <prelude.sail>

val main : unit -> unit

function main() = {
  let x = 0b0;
  match x {
    0b1 if { print_endline("Unevaluated"); true } => print_endline("fail"),
    0b1 => print_endline("fail"),
    0b0 => print_endline("ok"),
  }
}
