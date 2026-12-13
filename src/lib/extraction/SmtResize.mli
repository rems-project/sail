[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open Definitions

val may_overflow : ctyp -> bool

val int_width : config -> ctyp -> Big_int_Z.big_int option

val var_width : config -> ctyp -> Big_int_Z.big_int option

val lit : Big_int_Z.big_int -> Big_int_Z.big_int -> exp

val overflow_if : bool -> exp -> unit gen

val resize_int_const :
  ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp gen

val resize_int_var :
  ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_int : config -> ctyp -> ctyp -> exp -> exp gen

val resize_fbits_var :
  ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_var_fbits :
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_var_var :
  ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_bits : config -> ctyp -> ctyp -> exp -> exp gen

val resize : config -> ctyp -> ctyp -> exp -> exp gen
