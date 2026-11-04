[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtShift
open SmtView

val gen_unsigned : generator

val gen_signed : generator

val count_spec :
  bool -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val count_body : bool -> Big_int_Z.big_int -> exp -> exp -> exp

val gen_count : bool -> generator

val gen_count_leading_zeros : generator

val gen_count_trailing_zeros : generator

val gs_body :
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp
  -> exp

val gen_get_slice_int : generator

val set_body :
  Big_int_Z.big_int -> exp -> exp -> exp -> exp -> Big_int_Z.big_int -> exp
  -> exp

val gen_set_slice : generator

val ssi :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val clamp_hi : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val ssi_body :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp

val gen_set_slice_int : generator
