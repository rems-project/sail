default Order dec

$include <prelude.sail>

val EXTZ : forall 'n 'm, 'm >= 'n. (implicit('m), bits('n)) -> bits('m)
function EXTZ(m, v) = sail_zero_extend(v, m)

val foo : bits(8) -> bits(16)
function foo x = {
  EXTZ(x)
}

val slice_mask2 : forall 'n, 'n >= 0. (implicit('n), bits('n), bits('n), bool) -> bits('n)
function slice_mask2(n,i,l,b) =
  if b then {
    i
  } else {
    let one : bits('n) = EXTZ(n, l) in
    one + one
  }

val lanes : forall 'vl, 'vl in {128, 256}. implicit('vl) -> int
function lanes(vl) = vl + 1

function use_it() -> int = lanes(256)

val offset : forall 'd. (implicit('d), int) -> int
function offset(delta, x) = x + delta

function use_offset() -> int = offset(-3, 1)

val under_bound : forall 'n, 'n >= 0. implicit('n) -> range(0, 'n)
function under_bound(bound) = bound
