default Order dec

$include <prelude.sail>

// The parameters of every type in a recursive group must have the same names
union List('a) = {
  Nil : unit,
  Cons : Cell('a),
}

and struct Cell('b) = {
  hd : 'b,
  tl : List('b),
}
