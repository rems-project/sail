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

(** val unop_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> unop -> 'a1 **)

let unop_rect f f0 f1 f2 = function
| Bvnot -> f
| Bvneg -> f0
| Bvclz -> f1
| Bvctz -> f2

(** val unop_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> unop -> 'a1 **)

let unop_rec f f0 f1 f2 = function
| Bvnot -> f
| Bvneg -> f0
| Bvclz -> f1
| Bvctz -> f2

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

(** val binop_rect :
    'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1
    -> 'a1 -> 'a1 -> binop -> 'a1 **)

let binop_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = function
| Bvadd -> f
| Bvsub -> f0
| Bvmul -> f1
| Bvand -> f2
| Bvor -> f3
| Bvxor -> f4
| Bvshl -> f5
| Bvlshr -> f6
| Bvashr -> f7
| Bvudiv -> f8
| Bvurem -> f9
| Bvsdiv -> f10
| Bvsrem -> f11

(** val binop_rec :
    'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1 -> 'a1
    -> 'a1 -> 'a1 -> binop -> 'a1 **)

let binop_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = function
| Bvadd -> f
| Bvsub -> f0
| Bvmul -> f1
| Bvand -> f2
| Bvor -> f3
| Bvxor -> f4
| Bvshl -> f5
| Bvlshr -> f6
| Bvashr -> f7
| Bvudiv -> f8
| Bvurem -> f9
| Bvsdiv -> f10
| Bvsrem -> f11

type cmpop =
| Bvult
| Bvule
| Bvslt
| Bvsle

(** val cmpop_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> cmpop -> 'a1 **)

let cmpop_rect f f0 f1 f2 = function
| Bvult -> f
| Bvule -> f0
| Bvslt -> f1
| Bvsle -> f2

(** val cmpop_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> cmpop -> 'a1 **)

let cmpop_rec f f0 f1 f2 = function
| Bvult -> f
| Bvule -> f0
| Bvslt -> f1
| Bvsle -> f2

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

(** val exp_rect :
    (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int
    -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (unop -> exp -> 'a1 ->
    'a1) -> (binop -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (cmpop -> exp ->
    'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp ->
    'a1 -> 'a1) -> (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 ->
    'a1) -> (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1
    -> 'a1) -> exp -> 'a1 **)

let rec exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 = function
| Bool_lit b -> f b
| Bitvec_lit (n, b) -> f0 n b
| Var x -> f1 x
| Not e0 ->
  f2 e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| And (e1, e2) ->
  f3 e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Or (e1, e2) ->
  f4 e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Eq (e1, e2) ->
  f5 e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Ite (c, t, e0) ->
  f6 c
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 c)
    t
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 t)
    e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Unop (op, e0) ->
  f7 op e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Binop (op, e1, e2) ->
  f8 op e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Cmp (op, e1, e2) ->
  f9 op e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Concat (e1, e2) ->
  f10 e1
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Extract (hi, lo, w, e0) ->
  f11 hi lo w e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| ZeroExtend (w, k, e0) ->
  f12 w k e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| SignExtend (w, k, e0) ->
  f13 w k e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Sbv_mk (len, contents) ->
  f14 len
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 len)
    contents
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
      contents)
| Sbv_len e0 ->
  f15 e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Sbv_contents e0 ->
  f16 e0
    (exp_rect f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)

(** val exp_rec :
    (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int
    -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (unop -> exp -> 'a1 ->
    'a1) -> (binop -> exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (cmpop -> exp ->
    'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> exp -> 'a1 -> 'a1) ->
    (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp ->
    'a1 -> 'a1) -> (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 ->
    'a1) -> (Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> 'a1 -> 'a1) ->
    (exp -> 'a1 -> exp -> 'a1 -> 'a1) -> (exp -> 'a1 -> 'a1) -> (exp -> 'a1
    -> 'a1) -> exp -> 'a1 **)

let rec exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 = function
| Bool_lit b -> f b
| Bitvec_lit (n, b) -> f0 n b
| Var x -> f1 x
| Not e0 ->
  f2 e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| And (e1, e2) ->
  f3 e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Or (e1, e2) ->
  f4 e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Eq (e1, e2) ->
  f5 e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Ite (c, t, e0) ->
  f6 c
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 c) t
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 t)
    e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Unop (op, e0) ->
  f7 op e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Binop (op, e1, e2) ->
  f8 op e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Cmp (op, e1, e2) ->
  f9 op e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Concat (e1, e2) ->
  f10 e1
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e1)
    e2
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e2)
| Extract (hi, lo, w, e0) ->
  f11 hi lo w e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| ZeroExtend (w, k, e0) ->
  f12 w k e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| SignExtend (w, k, e0) ->
  f13 w k e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Sbv_mk (len, contents) ->
  f14 len
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 len)
    contents
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
      contents)
| Sbv_len e0 ->
  f15 e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)
| Sbv_contents e0 ->
  f16 e0
    (exp_rec f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 e0)

(** val required_width : Big_int_Z.big_int -> Big_int_Z.big_int **)

let required_width n =
  BinNat.N.add (BinNat.N.size n) Big_int_Z.unit_big_int

type sval =
| Bool of bool
| Bv of Big_int_Z.big_int * bv
| Sbv of Big_int_Z.big_int * bv * bv

(** val sval_rect :
    (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int
    -> bv -> bv -> 'a1) -> sval -> 'a1 **)

let sval_rect f f0 f1 = function
| Bool b -> f b
| Bv (n, b) -> f0 n b
| Sbv (n, w, b) -> f1 n w b

(** val sval_rec :
    (bool -> 'a1) -> (Big_int_Z.big_int -> bv -> 'a1) -> (Big_int_Z.big_int
    -> bv -> bv -> 'a1) -> sval -> 'a1 **)

let sval_rec f f0 f1 = function
| Bool b -> f b
| Bv (n, b) -> f0 n b
| Sbv (n, w, b) -> f1 n w b

type sort =
| SBool
| SBitVec of Big_int_Z.big_int
| SSbv of Big_int_Z.big_int

(** val sort_rect :
    'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> sort
    -> 'a1 **)

let sort_rect f f0 f1 = function
| SBool -> f
| SBitVec n -> f0 n
| SSbv n -> f1 n

(** val sort_rec :
    'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> sort
    -> 'a1 **)

let sort_rec f f0 f1 = function
| SBool -> f
| SBitVec n -> f0 n
| SSbv n -> f1 n

(** val sort_eq_dec : (sort, sort) coq_RelDecision **)

let sort_eq_dec x y =
  match x with
  | SBool -> (match y with
              | SBool -> true
              | _ -> false)
  | SBitVec n ->
    (match y with
     | SBitVec n0 -> decide_rel N.eq_dec n n0
     | _ -> false)
  | SSbv n -> (match y with
               | SSbv n0 -> decide_rel N.eq_dec n n0
               | _ -> false)

(** val sort_of : sval -> sort **)

let sort_of = function
| Bool _ -> SBool
| Bv (n, _) -> SBitVec n
| Sbv (n, _, _) -> SSbv n

type env = sval list

(** val as_bool : sval -> bool option **)

let as_bool = function
| Bool b -> Some b
| _ -> None

(** val as_bv : Big_int_Z.big_int -> sval -> bv option **)

let as_bv n = function
| Bv (n0, b) -> bvn_to_bv n { bvn_n = n0; bvn_val = b }
| _ -> None

(** val bv_clz : Big_int_Z.big_int -> bv -> Big_int_Z.big_int **)

let bv_clz n x =
  let v = x.bv_unsigned in
  if BinInt.Z.eqb v Big_int_Z.zero_big_int
  then BinInt.Z.of_N n
  else BinInt.Z.sub (BinInt.Z.of_N n)
         (BinInt.Z.add (BinInt.Z.log2 v) Big_int_Z.unit_big_int)

(** val bv_ctz : Big_int_Z.big_int -> bv -> Big_int_Z.big_int **)

let bv_ctz n x =
  let v = x.bv_unsigned in
  if BinInt.Z.eqb v Big_int_Z.zero_big_int
  then BinInt.Z.of_N n
  else BinInt.Z.log2 (BinInt.Z.coq_land v (BinInt.Z.opp v))

(** val smt_udiv : Big_int_Z.big_int -> bv -> bv -> bv **)

let smt_udiv n x y =
  if BinInt.Z.eqb y.bv_unsigned Big_int_Z.zero_big_int
  then coq_Z_to_bv n (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)
  else bv_divu n x y

(** val smt_sdiv : Big_int_Z.big_int -> bv -> bv -> bv **)

let smt_sdiv n x y =
  if BinInt.Z.eqb y.bv_unsigned Big_int_Z.zero_big_int
  then coq_Z_to_bv n
         (if BinInt.Z.ltb (bv_signed n x) Big_int_Z.zero_big_int
          then Big_int_Z.unit_big_int
          else Big_int_Z.minus_big_int Big_int_Z.unit_big_int)
  else bv_quots n x y

(** val eval_unop : unop -> Big_int_Z.big_int -> bv -> bv **)

let eval_unop op n x =
  match op with
  | Bvnot -> bv_not n x
  | Bvneg -> bv_opp n x
  | Bvclz -> coq_Z_to_bv n (bv_clz n x)
  | Bvctz -> coq_Z_to_bv n (bv_ctz n x)

(** val eval_binop : binop -> Big_int_Z.big_int -> bv -> bv -> bv **)

let eval_binop op n x y =
  match op with
  | Bvadd -> bv_add n x y
  | Bvsub -> bv_sub n x y
  | Bvmul -> bv_mul n x y
  | Bvand -> bv_and n x y
  | Bvor -> bv_or n x y
  | Bvxor -> bv_xor n x y
  | Bvshl -> bv_shiftl n x y
  | Bvlshr -> bv_shiftr n x y
  | Bvashr -> bv_ashiftr n x y
  | Bvudiv -> smt_udiv n x y
  | Bvurem -> bv_modu n x y
  | Bvsdiv -> smt_sdiv n x y
  | Bvsrem -> bv_rems n x y

(** val eval_cmpop : cmpop -> Big_int_Z.big_int -> bv -> bv -> bool **)

let eval_cmpop op n x y =
  match op with
  | Bvult -> BinInt.Z.ltb x.bv_unsigned y.bv_unsigned
  | Bvule -> BinInt.Z.leb x.bv_unsigned y.bv_unsigned
  | Bvslt -> BinInt.Z.ltb (bv_signed n x) (bv_signed n y)
  | Bvsle -> BinInt.Z.leb (bv_signed n x) (bv_signed n y)

(** val eval_eq : sval -> sval -> bool option **)

let eval_eq v1 v2 =
  match v1 with
  | Bool b1 -> (match v2 with
                | Bool b2 -> Some (eqb b1 b2)
                | _ -> None)
  | Bv (n1, x1) ->
    (match v2 with
     | Bv (n2, x2) ->
       if decide (decide_rel N.eq_dec n1 n2)
       then Some
              (bool_decide
                (decide_rel Z.eq_dec x1.bv_unsigned x2.bv_unsigned))
       else None
     | _ -> None)
  | Sbv (n1, l1, x1) ->
    (match v2 with
     | Sbv (n2, l2, x2) ->
       if decide (decide_rel N.eq_dec n1 n2)
       then Some
              ((&&)
                (bool_decide
                  (decide_rel Z.eq_dec l1.bv_unsigned l2.bv_unsigned))
                (bool_decide
                  (decide_rel Z.eq_dec x1.bv_unsigned x2.bv_unsigned)))
       else None
     | _ -> None)

(** val eval : env -> exp -> sval option **)

let rec eval _UU03c1_ = function
| Bool_lit b -> Some (Bool b)
| Bitvec_lit (n, b) -> Some (Bv (n, b))
| Var x -> nth_error _UU03c1_ x
| Not e0 ->
  option_bind (option_bind (eval _UU03c1_ e0) as_bool) (fun b -> Some (Bool
    (negb b)))
| And (e1, e2) ->
  option_bind (option_bind (eval _UU03c1_ e1) as_bool) (fun b1 ->
    option_bind (option_bind (eval _UU03c1_ e2) as_bool) (fun b2 -> Some
      (Bool ((&&) b1 b2))))
| Or (e1, e2) ->
  option_bind (option_bind (eval _UU03c1_ e1) as_bool) (fun b1 ->
    option_bind (option_bind (eval _UU03c1_ e2) as_bool) (fun b2 -> Some
      (Bool ((||) b1 b2))))
| Eq (e1, e2) ->
  option_bind (eval _UU03c1_ e1) (fun v1 ->
    option_bind (eval _UU03c1_ e2) (fun v2 ->
      option_bind (eval_eq v1 v2) (fun b -> Some (Bool b))))
| Ite (c, t, e0) ->
  option_bind (option_bind (eval _UU03c1_ c) as_bool) (fun b ->
    option_bind (eval _UU03c1_ t) (fun v1 ->
      option_bind (eval _UU03c1_ e0) (fun v2 ->
        if decide (decide_rel sort_eq_dec (sort_of v1) (sort_of v2))
        then Some (if b then v1 else v2)
        else None)))
| Unop (op, e0) ->
  (match eval _UU03c1_ e0 with
   | Some s ->
     (match s with
      | Bv (n, x) -> Some (Bv (n, (eval_unop op n x)))
      | _ -> None)
   | None -> None)
| Binop (op, e1, e2) ->
  (match eval _UU03c1_ e1 with
   | Some s ->
     (match s with
      | Bv (n, x) ->
        option_bind (option_bind (eval _UU03c1_ e2) (as_bv n)) (fun y -> Some
          (Bv (n, (eval_binop op n x y))))
      | _ -> None)
   | None -> None)
| Cmp (op, e1, e2) ->
  (match eval _UU03c1_ e1 with
   | Some s ->
     (match s with
      | Bv (n, x) ->
        option_bind (option_bind (eval _UU03c1_ e2) (as_bv n)) (fun y -> Some
          (Bool (eval_cmpop op n x y)))
      | _ -> None)
   | None -> None)
| Concat (e1, e2) ->
  (match eval _UU03c1_ e1 with
   | Some s ->
     (match s with
      | Bv (n1, x) ->
        (match eval _UU03c1_ e2 with
         | Some s0 ->
           (match s0 with
            | Bv (n2, y) ->
              Some (Bv ((BinNat.N.add n1 n2),
                (bv_concat (BinNat.N.add n1 n2) n1 n2 x y)))
            | _ -> None)
         | None -> None)
      | _ -> None)
   | None -> None)
| Extract (hi, lo, w, e0) ->
  option_bind (option_bind (eval _UU03c1_ e0) (as_bv w)) (fun x ->
    if decide (and_dec (decide_rel N.le_dec lo hi) (decide_rel N.lt_dec hi w))
    then Some (Bv
           ((BinNat.N.add (BinNat.N.sub hi lo) Big_int_Z.unit_big_int),
           (bv_extract w lo
             (BinNat.N.add (BinNat.N.sub hi lo) Big_int_Z.unit_big_int) x)))
    else None)
| ZeroExtend (w, k, e0) ->
  option_bind (option_bind (eval _UU03c1_ e0) (as_bv (BinNat.N.sub w k)))
    (fun x ->
    if decide (decide_rel N.le_dec k w)
    then Some (Bv (w, (bv_zero_extend (BinNat.N.sub w k) w x)))
    else None)
| SignExtend (w, k, e0) ->
  option_bind (option_bind (eval _UU03c1_ e0) (as_bv (BinNat.N.sub w k)))
    (fun x ->
    if decide (decide_rel N.le_dec k w)
    then Some (Bv (w, (bv_sign_extend (BinNat.N.sub w k) w x)))
    else None)
| Sbv_mk (len, contents) ->
  (match eval _UU03c1_ contents with
   | Some s ->
     (match s with
      | Bv (n, x) ->
        option_bind
          (option_bind (eval _UU03c1_ len) (as_bv (required_width n)))
          (fun l -> Some (Sbv (n, l, x)))
      | _ -> None)
   | None -> None)
| Sbv_len e0 ->
  (match eval _UU03c1_ e0 with
   | Some s ->
     (match s with
      | Sbv (n, l, _) -> Some (Bv ((required_width n), l))
      | _ -> None)
   | None -> None)
| Sbv_contents e0 ->
  (match eval _UU03c1_ e0 with
   | Some s -> (match s with
                | Sbv (n, _, x) -> Some (Bv (n, x))
                | _ -> None)
   | None -> None)
