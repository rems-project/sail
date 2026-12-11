default Order dec
$include <prelude.sail>

register R : bits(64)
register asz : bool

val get_asz : unit -> {32, 64}
function get_asz() = if asz then 32 else 64

val read_r : forall 'os, 'os in {32, 64}. implicit('os) -> bits('os)
function read_r(os) = R['os - 1 .. 0]

val f : unit -> bool
function f() = {
  let r = read_r(get_asz());
  r == sail_zeros(length(r))
}
