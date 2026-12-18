default Order dec

$include <prelude.sail>

// TODO: Nexp_if is emitted without parentheses inside arithmetic operators
// (`*`, `+`), so `cap_bits` expands to `BitVec (8 * (if ( 32 = 32  : Bool) then 4 else 8 * 2))`
// which parses as `8 * (if ... then 4 else (8 * 2))` = `BitVec 32` instead of
// `BitVec 64`, and `sum_bits` parses as `if ... then 4 else (8 + 4)` = `BitVec 4`
// instead of `BitVec 8`.
type xlen : Int = 32
type xlen_bytes : Int = if xlen == 32 then 4 else 8
type cap_size : Int = xlen_bytes * 2
type cap_bits = bits(8 * cap_size)
type sum_bits = bits((if xlen == 32 then 4 else 8) + 4)

val check_cap_bits : cap_bits -> bits(64)
function check_cap_bits(x) = x

val check_sum_bits : sum_bits -> bits(8)
function check_sum_bits(x) = x
