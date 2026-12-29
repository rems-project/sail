default Order dec

$include <prelude.sail>

// A polymorphic union whose field holds a register reference to its type
// parameter.

union opt('a: Type) = {
  Val: 'a,
  Nothing: unit,
}

union R('a: Type) = {
  Rc: register('a),
  Rn: unit,
}

register RO : opt(bits(8)) = Val(0x12)

val main : unit -> unit

function main() = {
  let r : R(opt(bits(8))) = Rc(ref RO);
  match r {
    Rc(reg) => match *reg {
      Val(x) => print_bits("register = ", x),
      _ => (),
    },
    _ => (),
  }
}
