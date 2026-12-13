[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtView

val signed_of : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val sext_K : Big_int_Z.big_int -> exp -> exp -> exp

type shift_kind =
| Shl
| Lshr
| Ashr

val shift_kind_rect : 'a1 -> 'a1 -> 'a1 -> shift_kind -> 'a1

val shift_kind_rec : 'a1 -> 'a1 -> 'a1 -> shift_kind -> 'a1

val kind_spec :
  shift_kind -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
  -> Big_int_Z.big_int

val shl_part : Big_int_Z.big_int -> exp -> exp -> exp -> exp

val pos_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val neg_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val sh_body :
  shift_kind -> Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp
  -> exp

val gen_shift_int : shift_kind -> generator

val gen_shiftl : generator

val gen_shiftr : generator

val gen_arith_shiftr : generator

val uint_of : Big_int_Z.big_int -> exp -> exp

val gen_shift_bits : shift_kind -> generator

val gen_shift_bits_left : generator

val gen_shift_bits_right : generator
