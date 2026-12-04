[@@@warning "-a"]
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize

val bits_max : config -> ctyp -> Big_int_Z.big_int option

val rt_max : config -> ctyp -> Big_int_Z.big_int

val view : config -> ctyp -> Big_int_Z.big_int -> exp -> exp gen

val project : config -> Big_int_Z.big_int -> ctyp -> exp -> exp gen

val ucast_int : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val mask : Big_int_Z.big_int -> exp -> exp

val len_from_int : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val len_le : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp
