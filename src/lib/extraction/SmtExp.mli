[@@@warning "-a"]
open BinInt
open BinNat
open Bool
open Datatypes
open List0
open OptionUtil
open Base
open Decidable
open Definitions
open Numbers

type unop =
| Bvnot
| Bvneg
| Bvclz
| Bvctz

val unop_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> unop -> 'a1

val unop_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> unop -> 'a1

type binop =
| Bvadd
| Bvsub
| Bvmul
| Bvand
| Bvor
| Bvxor
| Bvshl
| Bvlshr
| Bvashr
| Bvudiv
| Bvurem
| Bvsdiv
| Bvsrem

val binop_rect :
  'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1
  -> 'a1 -> 'a1 -> binop -> 'a1

val binop_rec :
  'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1
  -> 'a1 -> 'a1 -> binop -> 'a1

type cmpop =
| Bvult
| Bvule
| Bvslt
| Bvsle

val cmpop_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> cmpop -> 'a1

val cmpop_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> cmpop -> 'a1

type exp =
| Bool_lit of bool
| Bitvec_lit of Big_int_Z.big_int * bv
| Var of Big_int_Z.big_int
| Not of exp
| And of exp * exp
| Or of exp * exp
| Eq of exp * exp
| Ite of exp * exp * exp
| Unop of unop * exp
| Binop of binop * exp * exp
| Cmp of cmpop * exp * exp
| Concat of exp * exp
| Extract of Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int * exp
| ZeroExtend of Big_int_Z.big_int * Big_int_Z.big_int * exp
| SignExtend of Big_int_Z.big_int * Big_int_Z.big_int * exp
| Sbv_mk of exp * exp
| Sbv_len of exp
| Sbv_contents of exp

val exp_rect :
  (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int ->
  'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (unop -> exp -> 'a1 -> 'a1) ->
  (binop -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (cmpop -> exp -> 'a1 -> exp
  -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (Big_int_Z.big_int
  -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) ->
  exp -> 'a1

val exp_rec :
  (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int ->
  'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (unop -> exp -> 'a1 -> 'a1) ->
  (binop -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (cmpop -> exp -> 'a1 -> exp
  -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (Big_int_Z.big_int
  -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) -> (exp ->
  'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) ->
  exp -> 'a1

val required_width : Big_int_Z.big_int -> Big_int_Z.big_int

type sval =
| Bool of bool
| Bv of Big_int_Z.big_int * bv
| Sbv of Big_int_Z.big_int * bv * bv

val sval_rect :
  (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int ->
  bv -> bv -> 'a1) -> sval -> 'a1

val sval_rec :
  (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int ->
  bv -> bv -> 'a1) -> sval -> 'a1

type sort =
| SBool
| SBitVec of Big_int_Z.big_int
| SSbv of Big_int_Z.big_int

val sort_rect :
  'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> sort ->
  'a1

val sort_rec :
  'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> sort ->
  'a1

val sort_eq_dec : (sort, sort) coq_RelDecision

val sort_of : sval -> sort

type env = sval list

val as_bool : sval -> bool option

val as_bv : Big_int_Z.big_int -> sval -> bv option

val bv_clz : Big_int_Z.big_int -> bv -> Big_int_Z.big_int

val bv_ctz : Big_int_Z.big_int -> bv -> Big_int_Z.big_int

val smt_udiv : Big_int_Z.big_int -> bv -> bv -> bv

val smt_sdiv : Big_int_Z.big_int -> bv -> bv -> bv

val eval_unop : unop -> Big_int_Z.big_int -> bv -> bv

val eval_binop : binop -> Big_int_Z.big_int -> bv -> bv -> bv

val eval_cmpop : cmpop -> Big_int_Z.big_int -> bv -> bv -> bool

val eval_eq : sval -> sval -> bool option

val eval : env -> exp -> sval option
