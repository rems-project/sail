[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open Definitions

val may_overflow : bool -> ctyp -> bool

val int_width : ctyp -> Big_int_Z.big_int option

val var_width : ctyp -> Big_int_Z.big_int option

val lit : Big_int_Z.big_int -> Big_int_Z.big_int -> exp

val overflow_if : bool -> exp -> unit gen

val resize_int_const :
  bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp gen

val resize_int_var :
  bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_int : bool -> ctyp -> ctyp -> exp -> exp gen

val resize_fbits_var :
  bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_var_fbits :
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_var_var :
  bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen

val resize_bits : bool -> ctyp -> ctyp -> exp -> exp gen

val resize : bool -> ctyp -> ctyp -> exp -> exp gen

val ret_const : bool -> ctyp -> Big_int_Z.big_int -> exp gen
