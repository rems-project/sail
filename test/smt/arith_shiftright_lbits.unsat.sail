default Order dec
$include <prelude.sail>

$[property]
val prop : unit -> bool

function prop() = {
  let b : {'n, 'n >= 32. bits('n)}= 0x7fffffff;
  sail_arith_shiftright(b, 2) == sail_zero_extend(0x1fffffff, length(b))
}
