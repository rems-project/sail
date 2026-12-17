default Order dec

$include <prelude.sail>

// Polymorphic recursion is not allowed in mutually recursive types
union List('a) = {
  Nil : unit,
  Cons : Cell('a),
}

and struct Cell('a) = {
  hd : 'a,
  tl : List(int),
}
