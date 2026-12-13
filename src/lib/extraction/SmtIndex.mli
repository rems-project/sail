[@@@warning "-a"]
open BinInt
open BinNat
open Nat0
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtShift
open SmtView

type lin =
| LLen
| LArg1
| LArg2
| LConst of Big_int_Z.big_int
| LAdd of lin * lin
| LSub of lin * lin

val lin_rect :
  'a1 -> 'a1 -> 'a1 -> (Big_int_Z.big_int -> 'a1) -> (lin -> 'a1 -> lin ->
  'a1 -> 'a1) -> (lin -> 'a1 -> lin -> 'a1 -> 'a1) -> lin -> 'a1

val lin_rec :
  'a1 -> 'a1 -> 'a1 -> (Big_int_Z.big_int -> 'a1) -> (lin -> 'a1 -> lin ->
  'a1 -> 'a1) -> (lin -> 'a1 -> lin -> 'a1 -> 'a1) -> lin -> 'a1

val lin_eval :
  lin -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val lin_exp :
  lin -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int
  -> exp -> Big_int_Z.big_int -> exp -> exp

val nonneg_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val extract_contents :
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp

val leaves : lin -> Big_int_Z.big_int

val small_consts : lin -> bool

val idx_width :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val gen_extract2 : lin -> lin -> generator

val gen_vector_subrange : generator

val gen_vector_subrange_inc : generator

val gen_slice : generator

val gen_slice_inc : generator

val gen_access : lin -> generator

val gen_vector_access : generator

val gen_vector_access_inc : generator

val upd_body :
  Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp
  -> exp

val update_core :
  lin -> config -> ctyp -> ctyp -> ctyp -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp gen

val gen_update_subrange_gen : lin -> generator

val gen_update_bit_gen : lin -> generator

val low_inc : lin -> lin

val gen_vector_update_subrange : generator

val gen_vector_update_subrange_inc : generator

val gen_vector_update : generator

val gen_vector_update_inc : generator

val rep_val :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val rep_loop : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp

val rep_width : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val gen_replicate_bits : generator
