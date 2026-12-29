default Order dec

$include <prelude.sail>

// Polymorphic unions whose fields hold the type parameter in a list or a
// polymorphic struct.

union opt('a: Type) = {
  Val: 'a,
  Nothing: unit,
}

struct P('a: Type) = {
  f: 'a,
}

union L('a: Type) = {
  Lc: list('a),
  Ln: unit,
}

union LO('a: Type) = {
  LOc: list(opt('a)),
  LOn: unit,
}

union S('a: Type) = {
  Sc: P('a),
  Sn: unit,
}

val main : unit -> unit

function main() = {
  let l : L(bits(8)) = Lc([|0x01, 0x02|]);
  match l {
    Lc(x :: _) => print_bits("list = ", x),
    _ => (),
  };
  let lo : LO(bits(16)) = LOc([|Val(0x0304)|]);
  match lo {
    LOc(Val(x) :: _) => print_bits("list opt = ", x),
    _ => (),
  };
  let s : S(bits(8)) = Sc(struct { f = 0x56 });
  match s {
    Sc(p) => print_bits("struct = ", p.f),
    _ => (),
  }
}
