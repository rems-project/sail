[@@@warning "-a"]
open BinInt
open BinNat
open PrimBits
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize
open SmtView
open Definitions

val int_len_result :
  config -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp ->
  exp gen

val rt_max : config -> ctyp -> Big_int_Z.big_int

val gen_ext :
  (Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp) ->
  (Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp) -> generator

val ze_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val ze_body : Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp

val gen_zero_extend : generator

val truncate_body :
  Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp

val gen_truncate : generator

val se_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val se_top : Big_int_Z.big_int -> exp -> exp

val se_body : Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp

val gen_sign_extend : generator

val tlsb_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val tlsb_body : Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp

val gen_truncateLSB : generator

val fill_body : bool -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val gen_fill : bool -> generator

val fill_spec : bool -> Big_int_Z.big_int -> bvn

val gen_zeros : generator

val gen_ones : generator

val append_body : Big_int_Z.big_int -> exp -> exp -> exp

val gen_append : generator
