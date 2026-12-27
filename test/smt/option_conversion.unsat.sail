default Order dec

$include <prelude.sail>
$include <option.sail>

val inner : forall 'n, 'n >= 1. (bool, bits('n)) -> option(bits('n))
function inner(e, y) = if e then None() else Some(y)

val outer : forall 'n, 'n >= 1. (bool, bits('n)) -> option(bits('n))
function outer(e, y) = inner(e, y)

val q : forall 'n, 'n >= 1. (bool, bits('n)) -> bool
function q(e, y) = { let r : option(bits('n)) = outer(e, y); true }

$property
function prop(e : bool, y : bits(8)) -> bool = q(e, y)
