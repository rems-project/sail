default Order dec
$include <prelude.sail>

// The types of x in f and g are printed with 'm in place of 'n, so 'm has to
// be kept even though the other arguments don't need it.
val f : forall 'm 'n, 'm >= 0 & 'n == 'm. (range(0, 'm), bits('n)) -> bits('n)
function f(_, x) = x

val g : forall 'm 'n, 'm >= 0 & 'n == 'm. (list(range(0, 'm)), bits('n)) -> bits('n)
function g(_, x) = x

// Here 'n is the argument n, and 'm isn't needed.
val h : forall 'm 'n, 'm >= 0 & 'n == 'm. (int('n), range(0, 'm)) -> bits('n)
function h(n, _) = sail_zeros(n)

val use_all : (range(0, 8), list(range(0, 8))) -> bits(8)
function use_all(i, is) = f(i, g(is, h(8, i)))
