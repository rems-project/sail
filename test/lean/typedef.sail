default Order dec
$include <prelude.sail>

type xlen       : Int = 64
type xlen_bytes : Int = 8
type xlenbits         = bits(xlen)

type physaddrbits_len : Int = if xlen == 32 then 34 else 64
type physaddrbits = bits(physaddrbits_len)
type tagbits = bits(if xlen == 64 then 16 else 9)
type addr_width('n : Int) -> Int = if 'n == 32 then 34 else 64

let xlen = 64

type booltype : Bool = xlen == 64

type my_bits('n) = bitvector('n)

val EXTZ : forall 'n 'm, 'm >= 'n. (implicit('m), bits('n)) -> bits('m)
function EXTZ(m, v) = sail_zero_extend(v, m)

val EXTS : forall 'n 'm, 'm >= 'n. (implicit('m), bits('n)) -> bits('m)
function EXTS(m, v) = sail_sign_extend(v, m)

function uses_xlen_term() -> int = xlen

function addr_plus_one(a : physaddrbits) -> physaddrbits = a + 0x0000000000000001
