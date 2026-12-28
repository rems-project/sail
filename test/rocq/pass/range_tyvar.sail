default Order dec
$include <prelude.sail>

// 'm only appears in a range, so it isn't present in the Rocq type.
val set_bits : forall 'n 'm, 0 <= 'm < 'n. (implicit('n), list(range(0, 'm))) -> bits('n)
function set_bits(n, idxs) = match idxs {
  [||] => sail_zeros(n),
  i :: rest => [set_bits(n, rest) with i = bitone],
}

val use_set_bits : list(range(0, 7)) -> bits(8)
function use_set_bits(idxs) = set_bits(idxs)
