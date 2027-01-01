default Order dec
$include <prelude.sail>

union exception = { E : unit }

val g : bits(8) -> bits(8)
function g(x) = { if x == 0x05 then throw(E()); x + 0x01 }

// A local variable: 0x05 if g throws, because the assignment does not take place
val local : bits(8) -> bits(8)
function local(x) = {
  var y : bits(8) = x;
  try { y = g(x) } catch { E() => () };
  y
}

// The same with a register
register R : bits(8)

val reg : bits(8) -> bits(8)
function reg(x) = {
  R = x;
  try { R = g(x) } catch { E() => () };
  R
}

val main : unit -> unit
function main() = {
  print_bits("local(0x04) = ", local(0x04));
  print_bits("local(0x05) = ", local(0x05));
  print_bits("reg(0x04) = ", reg(0x04));
  print_bits("reg(0x05) = ", reg(0x05))
}
