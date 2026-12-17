default Order dec

$include <prelude.sail>

// Polymorphic recursion is not allowed in recursive types
union Nested('a) = {
  NNil : unit,
  NCons : ('a, Nested(('a, 'a))),
}
