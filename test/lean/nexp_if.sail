default Order dec

$include <prelude.sail>

type xlen : Int = 32
type xlen_bytes : Int = if xlen == 32 then 4 else 8
type cap_size : Int = xlen_bytes * 2
type cap_bits = bits(8 * cap_size)
type sum_bits = bits((if xlen == 32 then 4 else 8) + 4)

val check_cap_bits : cap_bits -> bits(64)
function check_cap_bits(x) = x

val check_sum_bits : sum_bits -> bits(8)
function check_sum_bits(x) = x
