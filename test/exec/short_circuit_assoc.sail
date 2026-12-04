default Order dec

$include <prelude.sail>

register R : int

val effect_true : unit -> bool

function effect_true() = {
  R = R + 1;
  true
}

val effect_false : unit -> bool

function effect_false() = {
  R = R + 1;
  false
}

val or_then_and : bool -> bool

function or_then_and(a) = (a | effect_true()) & effect_false()

val and_then_or : bool -> bool

function and_then_or(a) = effect_false() | (a & effect_true())

val main : unit -> unit

function main() = {
  R = 0;
  if or_then_and(true) then print_endline("fail 1") else print_endline("ok 1");
  if or_then_and(false) then print_endline("fail 2") else print_endline("ok 2");
  if and_then_or(true) then print_endline("ok 3") else print_endline("fail 3");
  if and_then_or(false) then print_endline("fail 4") else print_endline("ok 4");
  print_int("R = ", R)
}
