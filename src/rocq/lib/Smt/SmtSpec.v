(* ************************************************************************ *)
(*  Sail and the Sail architecture models here, comprising all files and    *)
(*  directories except the ASL-derived Sail code in the aarch64 directory,  *)
(*  are subject to the BSD two-clause licence below.                        *)
(*                                                                          *)
(*  The ASL derived parts of the ARMv8.3 specification in                   *)
(*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               *)
(*                                                                          *)
(*  Copyright (c) 2013-2026                                                 *)
(*    Kathyrn Gray                                                          *)
(*    Shaked Flur                                                           *)
(*    Stephen Kell                                                          *)
(*    Gabriel Kerneis                                                       *)
(*    Robert Norton-Wright                                                  *)
(*    Christopher Pulte                                                     *)
(*    Peter Sewell                                                          *)
(*    Alasdair Armstrong                                                    *)
(*    Brian Campbell                                                        *)
(*    Thomas Bauereiss                                                      *)
(*    Anthony Fox                                                           *)
(*    Jon French                                                            *)
(*    Dominic Mulligan                                                      *)
(*    Stephen Kell                                                          *)
(*    Mark Wassell                                                          *)
(*    Alastair Reid (Arm Ltd)                                               *)
(*                                                                          *)
(*  All rights reserved.                                                    *)
(*                                                                          *)
(*  This work was partially supported by EPSRC grant EP/K008528/1 REMS:     *)
(*  Rigorous Engineering for Mainstream Systems, an ARM iCASE award, EPSRC  *)
(*  IAA KTF funding, and donations from Arm. This project has received      *)
(*  funding from the European Research Council (ERC) under the European     *)
(*  Union's Horizon 2020 research and innovation programme (grant agreement *)
(*  No 789108, ELVER).                                                      *)
(*                                                                          *)
(*  This software was developed by SRI International and the University of  *)
(*  Cambridge Computer Laboratory (Department of Computer Science and       *)
(*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        *)
(*  and FA8750-10-C-0237 ("CTSRD").                                         *)
(*                                                                          *)
(*  SPDX-License-Identifier: BSD-2-Clause                                   *)
(* ************************************************************************ *)

(** * Specifications of the Sail primitives

One [prim] for each pure primitive that the SMT backend can generate.
Each specification has:

- [prim_name]: the name the SMT backend sees. [jib_smt.ml] compiles
  with [for_target:"c"], so this is the [c] binding of the extern in
  [src/lib/externs.json] if there is one, and otherwise the [_]
  binding. Several Sail externs can share a name.

- [prim_args] and [prim_ret]: the Sail types, as [styp]s.

- [prim_sem]: the semantics, using the functions from [PrimInt] and
  [PrimBits] that [sail_lib.ml] also uses. It returns [None] when the
  arguments violate the constraints of the Sail type. When several
  externs share a name, the precondition is the weakest of their
  constraints, so the generator must handle every use.

These definitions are the trusted base of the verified SMT generators:
the generators are proved correct with respect to them, so they should
be checked against the Sail library by hand. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require PrimInt.
From Sail Require PrimBits.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.

Open Scope string_scope.
Open Scope Z_scope.

(** [when b v] is [v] if [b] holds, and undefined otherwise. *)
Definition when (b : bool) (v : value) : option value :=
  if b then Some v else None.

Local Notation width := PrimBits.width.

Definition mk_prim name args ret sem : prim :=
  {| prim_name := name; prim_args := args; prim_ret := ret; prim_sem := sem |}.

(** ** Integers *)

Definition int1 name (pre : Z → bool) (f : Z → Z) : prim :=
  mk_prim name [ST_int] ST_int (λ vs,
    match vs with
    | [V_int x] => when (pre x) (V_int (f x))
    | _ => None
    end).

Definition int2 name (pre : Z → Z → bool) (f : Z → Z → Z) : prim :=
  mk_prim name [ST_int; ST_int] ST_int (λ vs,
    match vs with
    | [V_int x; V_int y] => when (pre x y) (V_int (f x y))
    | _ => None
    end).

Definition int_cmp name (f : Z → Z → bool) : prim :=
  mk_prim name [ST_int; ST_int] ST_bool (λ vs,
    match vs with
    | [V_int x; V_int y] => Some (V_bool (f x y))
    | _ => None
    end).

Definition always1 (_ : Z) := true.
Definition always2 (_ _ : Z) := true.

(** add_int : (int, int) -> int *)
Definition add_int_prim := int2 "add_int" always2 PrimInt.add_int.
(** sub_int : (int, int) -> int *)
Definition sub_int_prim := int2 "sub_int" always2 PrimInt.sub_int.
(** sub_nat : (nat, nat) -> nat *)
Definition sub_nat_prim := int2 "sub_nat" (λ x y, (0 <=? x) && (0 <=? y)) PrimInt.sub_nat.
(** negate_int : int -> int *)
Definition neg_int_prim := int1 "neg_int" always1 PrimInt.negate.
(** mult_int : (int, int) -> int *)
Definition mult_int_prim := int2 "mult_int" always2 PrimInt.mult.
(** abs_int_plain : int -> int *)
Definition abs_int_prim := int1 "abs_int" always1 PrimInt.abs_int.
(** max_int : (int('x), int('y)) -> ... *)
Definition max_int_prim := int2 "max_int" always2 PrimInt.max_int.
(** min_int : (int('x), int('y)) -> ... *)
Definition min_int_prim := int2 "min_int" always2 PrimInt.min_int.
(** tdiv_int : (int, int) -> int *)
Definition tdiv_int_prim := int2 "tdiv_int" always2 PrimInt.tdiv_int.
(** _tmod_int : (int, int) -> int, and two more constrained externs *)
Definition tmod_int_prim := int2 "tmod_int" always2 PrimInt.tmod_int.
(** ediv_int : (int('n), int('m)) -> int(div('n, 'm)) *)
Definition ediv_int_prim := int2 "ediv_int" always2 PrimInt.ediv_int.
(** emod_int : (int('n), int('m)) -> int(mod('n, 'm)) *)
Definition emod_int_prim := int2 "emod_int" always2 PrimInt.emod_int.
(** pow2 : forall 'n. int('n) -> int(2 ^ 'n), and two externs with 'n >= 0.
    For negative 'n the result is 0, as [Z.pow] is 0 for negative exponents. *)
Definition pow2_prim := int1 "pow2" always1 PrimInt.pow2.
(** _shl_int : forall 'n, 0 <= 'n. (int, int('n)) -> int *)
Definition shl_int_prim := int2 "shl_int" (λ _ n, 0 <=? n) PrimInt.shl_int.
(** _shr_int : forall 'n, 0 <= 'n. (int, int('n)) -> int *)
Definition shr_int_prim := int2 "shr_int" (λ _ n, 0 <=? n) PrimInt.shr_int.
(** _shl8, _shl32, _shl1, the shift amount is at most 3. We use the
    weaker precondition of [shl_int], which is a stronger theorem. *)
Definition shl_mach_int_prim := int2 "shl_mach_int" (λ _ n, 0 <=? n) PrimInt.shl_int.
(** _shr32 : forall 'n, 0 <= 'n <= 31. (int('n), int(1)) -> ... As for
    [shl_mach_int], we use the weaker precondition of [shr_int]. *)
Definition shr_mach_int_prim := int2 "shr_mach_int" (λ _ n, 0 <=? n) PrimInt.shr_int.

Definition eq_int_prim := int_cmp "eq_int" PrimInt.eq_int.
Definition lt_prim := int_cmp "lt" PrimInt.lt.
Definition lteq_prim := int_cmp "lteq" PrimInt.lteq.
Definition gt_prim := int_cmp "gt" PrimInt.gt.
Definition gteq_prim := int_cmp "gteq" PrimInt.gteq.

(** ** Booleans *)

Definition bool2 name (f : bool → bool → bool) : prim :=
  mk_prim name [ST_bool; ST_bool] ST_bool (λ vs,
    match vs with
    | [V_bool x; V_bool y] => Some (V_bool (f x y))
    | _ => None
    end).

(** not_bool : bool('p) -> bool(not('p)) *)
Definition not_prim := mk_prim "not" [ST_bool] ST_bool (λ vs,
  match vs with
  | [V_bool x] => Some (V_bool (negb x))
  | _ => None
  end).
Definition and_bool_prim := bool2 "and_bool" PrimBits.and_bool.
Definition or_bool_prim := bool2 "or_bool" PrimBits.or_bool.
Definition eq_bool_prim := bool2 "eq_bool" PrimBits.eq_bool.

(** ** Bitvectors *)

Definition bits1 name (pre : bvn → bool) (f : bvn → bvn) : prim :=
  mk_prim name [ST_bits] ST_bits (λ vs,
    match vs with
    | [V_bitvector x] => when (pre x) (V_bitvector (f x))
    | _ => None
    end).

(** Operations on two bitvectors of the same width. The [PrimBits]
    functions return [None] when the widths differ. *)
Definition bits2_same name (f : bvn → bvn → option bvn) : prim :=
  mk_prim name [ST_bits; ST_bits] ST_bits (λ vs,
    match vs with
    | [V_bitvector x; V_bitvector y] => V_bitvector <$> f x y
    | _ => None
    end).

(** Operations on a bitvector and an integer. *)
Definition bits_int name (pre : bvn → Z → bool) (f : bvn → Z → bvn) : prim :=
  mk_prim name [ST_bits; ST_int] ST_bits (λ vs,
    match vs with
    | [V_bitvector x; V_int n] => when (pre x n) (V_bitvector (f x n))
    | _ => None
    end).

Definition bits_cmp name (f : bvn → bvn → bool) : prim :=
  mk_prim name [ST_bits; ST_bits] ST_bool (λ vs,
    match vs with
    | [V_bitvector x; V_bitvector y] =>
        when (N.eqb x.(bvn_n) y.(bvn_n)) (V_bool (f x y))
    | _ => None
    end).

Definition always_bits (_ : bvn) := true.
Definition always_bits_int (_ : bvn) (_ : Z) := true.

(** eq_bits : (bits('n), bits('n)) -> bool, and eq_bit : (bit, bit) -> bool.
    [bit] is lowered to [CT_fbits 1], which is a [subtyp] of [ST_bits]. *)
Definition eq_bits_prim := bits_cmp "eq_bits" PrimBits.eq_bits.
(** neq_bits : (bits('n), bits('n)) -> bool *)
Definition neq_bits_prim := bits_cmp "neq_bits" (λ x y, negb (PrimBits.eq_bits x y)).

(** bitvector_length : bits('n) -> int('n) *)
Definition length_prim := mk_prim "length" [ST_bits] ST_int (λ vs,
  match vs with
  | [V_bitvector x] => Some (V_int (width x))
  | _ => None
  end).

Definition not_bits_prim := bits1 "not_bits" always_bits PrimBits.not_bits.
Definition and_bits_prim := bits2_same "and_bits" PrimBits.and_bits.
Definition or_bits_prim := bits2_same "or_bits" PrimBits.or_bits.
Definition xor_bits_prim := bits2_same "xor_bits" PrimBits.xor_bits.
Definition add_bits_prim := bits2_same "add_bits" PrimBits.add_bits.
Definition sub_bits_prim := bits2_same "sub_bits" PrimBits.sub_bits.

(** add_bits_int : (bits('n), int) -> bits('n) *)
Definition add_bits_int_prim := bits_int "add_bits_int" always_bits_int PrimBits.add_bits_int.
(** sub_bits_int : (bits('n), int) -> bits('n) *)
Definition sub_bits_int_prim := bits_int "sub_bits_int" always_bits_int PrimBits.sub_bits_int.

(** sail_zero_extend : forall 'n 'm, 'm >= 'n. (bits('n), int('m)) -> bits('m) *)
Definition zero_extend_prim :=
  bits_int "zero_extend" (λ x m, width x <=? m) PrimBits.zero_extend.
(** sail_sign_extend : forall 'n 'm, 'm >= 'n. (bits('n), int('m)) -> bits('m) *)
Definition sign_extend_prim :=
  bits_int "sign_extend" (λ x m, width x <=? m) PrimBits.sign_extend.
(** truncate : forall 'm 'n, 'm >= 0 & 'm <= 'n. (bits('n), int('m)) -> bits('m) *)
Definition truncate_prim :=
  bits_int "sail_truncate" (λ x m, (0 <=? m) && (m <=? width x)) PrimBits.vector_truncate.
(** truncateLSB : forall 'm 'n, 'm >= 0 & 'm <= 'n. (bits('n), int('m)) -> bits('m) *)
Definition truncateLSB_prim :=
  bits_int "sail_truncateLSB" (λ x m, (0 <=? m) && (m <=? width x)) PrimBits.vector_truncateLSB.
(** replicate_bits : forall 'n 'm, 'm >= 0. (bits('n), int('m)) -> bits('n * 'm) *)
Definition replicate_bits_prim :=
  bits_int "replicate_bits" (λ _ m, 0 <=? m) PrimBits.replicate_bits.

(** Shifts by any integer. A negative amount shifts the other way, as
    [Z.shiftl] and [Z.shiftr] do. *)
Definition shiftl_prim := bits_int "shiftl" always_bits_int PrimBits.shiftl.
Definition shiftr_prim := bits_int "shiftr" always_bits_int PrimBits.shiftr.
Definition arith_shiftr_prim := bits_int "arith_shiftr" always_bits_int PrimBits.arith_shiftr.

(** Shifts by the unsigned value of a bitvector, of any width. These have
    no extern in [externs.json] but are handled by [Smt_gen.builtin]. *)
Definition shift_bits_left_prim := mk_prim "shift_bits_left" [ST_bits; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_bitvector y] => Some (V_bitvector (PrimBits.shift_bits_left x y))
  | _ => None
  end).
Definition shift_bits_right_prim := mk_prim "shift_bits_right" [ST_bits; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_bitvector y] => Some (V_bitvector (PrimBits.shift_bits_right x y))
  | _ => None
  end).

(** bitvector_concat : forall 'n 'm. (bits('n), bits('m)) -> bits('n + 'm) *)
Definition append_prim := mk_prim "append" [ST_bits; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_bitvector y] => Some (V_bitvector (PrimBits.append x y))
  | _ => None
  end).
(** append_64 : forall 'n. (bits('n), bits(64)) -> bits('n + 64) *)
Definition append_64_prim := mk_prim "append_64" [ST_bits; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_bitvector y] => when (width y =? 64) (V_bitvector (PrimBits.append x y))
  | _ => None
  end).

(** sail_zeros : forall 'n, 'n >= 0. int('n) -> bits('n) *)
Definition zeros_prim := mk_prim "zeros" [ST_int] ST_bits (λ vs,
  match vs with
  | [V_int n] => when (0 <=? n) (V_bitvector (PrimBits.zeros n))
  | _ => None
  end).
(** [ones] has no SMT binding in [externs.json], but [Smt_gen.builtin]
    handles it. *)
Definition ones_prim := mk_prim "ones" [ST_int] ST_bits (λ vs,
  match vs with
  | [V_int n] => when (0 <=? n) (V_bitvector (PrimBits.ones n))
  | _ => None
  end).

(** ** Indexing and updates *)

(** bitvector_access : forall 'n 'm, 0 <= 'm < 'n. (bits('n), int('m)) -> bit *)
Definition vector_access_prim := mk_prim "vector_access" [ST_bits; ST_int] ST_bit (λ vs,
  match vs with
  | [V_bitvector x; V_int i] => when ((0 <=? i) && (i <? width x)) (V_bitvector (PrimBits.access x i))
  | _ => None
  end).
Definition vector_access_inc_prim := mk_prim "vector_access_inc" [ST_bits; ST_int] ST_bit (λ vs,
  match vs with
  | [V_bitvector x; V_int i] => when ((0 <=? i) && (i <? width x)) (V_bitvector (PrimBits.access_inc x i))
  | _ => None
  end).

(** subrange_bits : forall 'n 'm 'o, 0 <= 'o <= 'm < 'n.
                      (bits('n), int('m), int('o)) -> bits('m - 'o + 1) *)
Definition vector_subrange_prim := mk_prim "vector_subrange" [ST_bits; ST_int; ST_int] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int hi; V_int lo] =>
      when ((0 <=? lo) && (lo <=? hi) && (hi <? width x)) (V_bitvector (PrimBits.subrange x hi lo))
  | _ => None
  end).
(** subrange_bits : forall 'n 'm 'o, 0 <= 'm <= 'o < 'n.
                      (bits('n), int('m), int('o)) -> bits('o - 'm + 1) *)
Definition vector_subrange_inc_prim := mk_prim "vector_subrange_inc" [ST_bits; ST_int; ST_int] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int lo; V_int hi] =>
      when ((0 <=? lo) && (lo <=? hi) && (hi <? width x)) (V_bitvector (PrimBits.subrange_inc x lo hi))
  | _ => None
  end).

(** slice : forall 'n 'm 'o, 0 <= 'm & 0 <= 'n. (bits('m), int('o), int('n)) -> bits('n).
    The start ['o] is unconstrained. [PrimBits.slice] treats a negative
    start as 0, and bits past the end of the input as zero. *)
Definition slice_prim := mk_prim "slice" [ST_bits; ST_int; ST_int] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int start; V_int len] =>
      when (0 <=? len) (V_bitvector (PrimBits.slice x start len))
  | _ => None
  end).
(** slice : forall 'n 'm 'o, 0 <= 'o < 'm & 'o + 'n <= 'm. (bits('m), int('o), int('n)) -> bits('n).
    We also require [0 <= 'n], which holds for any value of type [bits('n)]. *)
Definition slice_inc_prim := mk_prim "slice_inc" [ST_bits; ST_int; ST_int] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int start; V_int len] =>
      when ((0 <=? start) && (start <? width x) && (start + len <=? width x) && (0 <=? len))
        (V_bitvector (PrimBits.slice_inc x start len))
  | _ => None
  end).

(** bitvector_update : forall 'n 'm, 0 <= 'm < 'n. (bits('n), int('m), bit) -> bits('n).
    As in [sail_lib.ml], this is [set_slice] with the 1-bit value. *)
Definition vector_update_prim := mk_prim "vector_update" [ST_bits; ST_int; ST_bit] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int i; V_bitvector b] =>
      when ((0 <=? i) && (i <? width x)) (V_bitvector (PrimBits.set_slice x i b))
  | _ => None
  end).
Definition vector_update_inc_prim := mk_prim "vector_update_inc" [ST_bits; ST_int; ST_bit] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int i; V_bitvector b] =>
      when ((0 <=? i) && (i <? width x)) (V_bitvector (PrimBits.update_inc x i b))
  | _ => None
  end).

(** update_subrange_bits : forall 'n 'm 'o, 0 <= 'o <= 'm < 'n.
      (bits('n), int('m), int('o), bits('m - ('o - 1))) -> bits('n) *)
Definition vector_update_subrange_prim :=
  mk_prim "vector_update_subrange" [ST_bits; ST_int; ST_int; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int hi; V_int lo; V_bitvector y] =>
      when ((0 <=? lo) && (lo <=? hi) && (hi <? width x) && (width y =? hi - lo + 1))
        (V_bitvector (PrimBits.update_subrange x hi lo y))
  | _ => None
  end).
(** update_subrange_bits : forall 'n 'm 'o, 0 <= 'm <= 'o < 'n.
      (bits('n), int('m), int('o), bits('o - ('m - 1))) -> bits('n) *)
Definition vector_update_subrange_inc_prim :=
  mk_prim "vector_update_subrange_inc" [ST_bits; ST_int; ST_int; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_bitvector x; V_int lo; V_int hi; V_bitvector y] =>
      when ((0 <=? lo) && (lo <=? hi) && (hi <? width x) && (width y =? hi - lo + 1))
        (V_bitvector (PrimBits.update_subrange_inc x lo hi y))
  | _ => None
  end).

(** ** Conversions *)

(** unsigned : forall 'n. bits('n) -> range(0, 2 ^ 'n - 1) *)
Definition unsigned_prim := mk_prim "sail_unsigned" [ST_bits] ST_int (λ vs,
  match vs with
  | [V_bitvector x] => Some (V_int (PrimBits.uint x))
  | _ => None
  end).
(** signed : forall 'n, 'n > 0. bits('n) -> range(- (2 ^ ('n - 1)), 2 ^ ('n - 1) - 1) *)
Definition signed_prim := mk_prim "sail_signed" [ST_bits] ST_int (λ vs,
  match vs with
  | [V_bitvector x] => when (0 <? width x) (V_int (PrimBits.sint x))
  | _ => None
  end).

(** count_leading_zeros : forall 'N, 'N >= 1. bits('N) -> {'n, 0 <= 'n <= 'N. atom('n)} *)
Definition count_leading_zeros_prim := mk_prim "count_leading_zeros" [ST_bits] ST_int (λ vs,
  match vs with
  | [V_bitvector x] => when (1 <=? width x) (V_int (PrimBits.count_leading_zeros x))
  | _ => None
  end).
Definition count_trailing_zeros_prim := mk_prim "count_trailing_zeros" [ST_bits] ST_int (λ vs,
  match vs with
  | [V_bitvector x] => when (1 <=? width x) (V_int (PrimBits.count_trailing_zeros x))
  | _ => None
  end).

(** get_slice_int : forall 'w. (int('w), int, int) -> bits('w).
    We require [0 <= 'w], which holds for any value of type [bits('w)]. *)
Definition get_slice_int_prim := mk_prim "get_slice_int" [ST_int; ST_int; ST_int] ST_bits (λ vs,
  match vs with
  | [V_int w; V_int m; V_int o] => when (0 <=? w) (V_bitvector (PrimBits.get_slice_int w m o))
  | _ => None
  end).
(** set_slice_int : forall 'w. (int('w), int, int, bits('w)) -> int *)
Definition set_slice_int_prim := mk_prim "set_slice_int" [ST_int; ST_int; ST_int; ST_bits] ST_int (λ vs,
  match vs with
  | [V_int w; V_int m; V_int o; V_bitvector x] =>
      when (width x =? w) (V_int (PrimBits.set_slice_int w m o x))
  | _ => None
  end).
(** set_slice_bits : forall 'n 'm. (implicit('n), int('m), bits('n), int, bits('m)) -> bits('n).
    As in [sail_lib.ml], the two lengths are ignored, and the start is unconstrained. *)
Definition set_slice_prim := mk_prim "set_slice" [ST_int; ST_int; ST_bits; ST_int; ST_bits] ST_bits (λ vs,
  match vs with
  | [V_int n; V_int m; V_bitvector out; V_int start; V_bitvector x] =>
      when ((width out =? n) && (width x =? m)) (V_bitvector (PrimBits.set_slice out start x))
  | _ => None
  end).

(** ** All specified primitives *)

Definition prims : list prim := [
  (* Integers *)
  add_int_prim; sub_int_prim; sub_nat_prim; neg_int_prim; mult_int_prim;
  abs_int_prim; max_int_prim; min_int_prim;
  tdiv_int_prim; tmod_int_prim; ediv_int_prim; emod_int_prim;
  pow2_prim; shl_int_prim; shr_int_prim; shl_mach_int_prim; shr_mach_int_prim;
  eq_int_prim; lt_prim; lteq_prim; gt_prim; gteq_prim;
  (* Booleans *)
  not_prim; and_bool_prim; or_bool_prim; eq_bool_prim;
  (* Bitvectors *)
  eq_bits_prim; neq_bits_prim; length_prim;
  not_bits_prim; and_bits_prim; or_bits_prim; xor_bits_prim; add_bits_prim; sub_bits_prim;
  add_bits_int_prim; sub_bits_int_prim;
  zero_extend_prim; sign_extend_prim; truncate_prim; truncateLSB_prim; replicate_bits_prim;
  shiftl_prim; shiftr_prim; arith_shiftr_prim; shift_bits_left_prim; shift_bits_right_prim;
  append_prim; append_64_prim; zeros_prim; ones_prim;
  (* Indexing and updates *)
  vector_access_prim; vector_access_inc_prim;
  vector_subrange_prim; vector_subrange_inc_prim; slice_prim; slice_inc_prim;
  vector_update_prim; vector_update_inc_prim;
  vector_update_subrange_prim; vector_update_subrange_inc_prim;
  (* Conversions *)
  unsigned_prim; signed_prim; count_leading_zeros_prim; count_trailing_zeros_prim;
  get_slice_int_prim; set_slice_int_prim; set_slice_prim
].

Definition find_prim (name : string) : option prim :=
  List.find (λ p, String.eqb p.(prim_name) name) prims.

(** Every name appears once. *)
Example prims_names_unique : NoDup (List.map prim_name prims).
Proof. apply (bool_decide_unpack _). vm_compute. exact I. Qed.

(** ** Examples

These pin down argument orders and conventions on small values. *)

Local Notation bits n z := (V_bitvector (bv_to_bvn (Z_to_bv n z))).

(** Computed bitvectors can differ from the expected ones in their (irrelevant)
    well-formedness proofs, so we compare bitvectors by their unsigned value. *)
Ltac spec_ex :=
  vm_compute; repeat split;
  first [ reflexivity
        | apply (f_equal Some), (f_equal V_bitvector), (f_equal bv_to_bvn), bv_eq; reflexivity ].

(** [x[3 .. 2]] of [0b1100] is [0b11]. *)
Example vector_subrange_ex : prim_sem vector_subrange_prim [bits 4 12; V_int 3; V_int 2] = Some (bits 2 3).
Proof. spec_ex. Qed.

(** With increasing indices, [x[0 .. 1]] of [0b1100] is the two most significant bits. *)
Example vector_subrange_inc_ex : prim_sem vector_subrange_inc_prim [bits 4 12; V_int 0; V_int 1] = Some (bits 2 3).
Proof. spec_ex. Qed.

(** [slice(x, start, len)]: [slice(0b1100, 2, 2) = 0b11]. *)
Example slice_ex : prim_sem slice_prim [bits 4 12; V_int 2; V_int 2] = Some (bits 2 3).
Proof. spec_ex. Qed.

(** A slice past the end is padded with zeros. *)
Example slice_past_end_ex : prim_sem slice_prim [bits 4 12; V_int 3; V_int 3] = Some (bits 3 1).
Proof. spec_ex. Qed.

(** A negative start is treated as 0. *)
Example slice_negative_ex : prim_sem slice_prim [bits 4 12; V_int (-1); V_int 4] = Some (bits 4 12).
Proof. spec_ex. Qed.

(** [slice_inc(x, start, len)] counts [start] from the most significant bit. *)
Example slice_inc_ex : prim_sem slice_inc_prim [bits 4 12; V_int 0; V_int 2] = Some (bits 2 3).
Proof. spec_ex. Qed.

(** Bit 0 is the least significant. *)
Example vector_access_ex : prim_sem vector_access_prim [bits 4 1; V_int 0] = Some (bits 1 1).
Proof. spec_ex. Qed.

Example vector_access_inc_ex : prim_sem vector_access_inc_prim [bits 4 1; V_int 3] = Some (bits 1 1).
Proof. spec_ex. Qed.

Example vector_access_oob_ex : prim_sem vector_access_prim [bits 4 1; V_int 4] = None.
Proof. spec_ex. Qed.

(** [x[2] = 0b1] on [0b0000]. *)
Example vector_update_ex : prim_sem vector_update_prim [bits 4 0; V_int 2; bits 1 1] = Some (bits 4 4).
Proof. spec_ex. Qed.

Example vector_update_inc_ex : prim_sem vector_update_inc_prim [bits 4 0; V_int 0; bits 1 1] = Some (bits 4 8).
Proof. spec_ex. Qed.

(** [x[2 .. 1] = 0b11] on [0b0000]. *)
Example vector_update_subrange_ex :
  prim_sem vector_update_subrange_prim [bits 4 0; V_int 2; V_int 1; bits 2 3] = Some (bits 4 6).
Proof. spec_ex. Qed.

Example vector_update_subrange_inc_ex :
  prim_sem vector_update_subrange_inc_prim [bits 4 0; V_int 0; V_int 1; bits 2 3] = Some (bits 4 12).
Proof. spec_ex. Qed.

(** The second argument of [append] is the least significant part. *)
Example append_ex : prim_sem append_prim [bits 2 2; bits 2 1] = Some (bits 4 9).
Proof. spec_ex. Qed.

(** [truncate] keeps the least significant bits, [truncateLSB] the most significant. *)
Example truncate_ex : prim_sem truncate_prim [bits 4 12; V_int 2] = Some (bits 2 0).
Proof. spec_ex. Qed.

Example truncateLSB_ex : prim_sem truncateLSB_prim [bits 4 12; V_int 2] = Some (bits 2 3).
Proof. spec_ex. Qed.

(** A negative shift amount shifts the other way. *)
Example shiftl_negative_ex : prim_sem shiftl_prim [bits 4 12; V_int (-2)] = Some (bits 4 3).
Proof. spec_ex. Qed.

Example arith_shiftr_ex : prim_sem arith_shiftr_prim [bits 4 8; V_int 2] = Some (bits 4 14).
Proof. spec_ex. Qed.

Example replicate_bits_ex : prim_sem replicate_bits_prim [bits 2 2; V_int 3] = Some (bits 6 42).
Proof. spec_ex. Qed.

(** [set_slice(n, m, out, start, x)] writes [x] at bit [start] of [out]. *)
Example set_slice_ex : prim_sem set_slice_prim [V_int 4; V_int 2; bits 4 0; V_int 1; bits 2 3] = Some (bits 4 6).
Proof. spec_ex. Qed.

(** [get_slice_int(w, m, o)] is bits [o + w - 1 .. o] of [m], in two's complement. *)
Example get_slice_int_ex : prim_sem get_slice_int_prim [V_int 4; V_int (-1); V_int 2] = Some (bits 4 15).
Proof. spec_ex. Qed.

Example set_slice_int_ex : prim_sem set_slice_int_prim [V_int 2; V_int 0; V_int 1; bits 2 3] = Some (V_int 6).
Proof. spec_ex. Qed.

Example count_leading_zeros_ex : prim_sem count_leading_zeros_prim [bits 8 1] = Some (V_int 7).
Proof. spec_ex. Qed.

Example count_trailing_zeros_zero_ex : prim_sem count_trailing_zeros_prim [bits 8 0] = Some (V_int 8).
Proof. spec_ex. Qed.

Example signed_ex : prim_sem signed_prim [bits 4 12] = Some (V_int (-4)).
Proof. spec_ex. Qed.

(** Division rounds towards zero ([tdiv]) or is Euclidean ([ediv]), and
    division by zero gives 0. [tmod x 0 = emod x 0 = x]. *)
Example tdiv_ex : prim_sem tdiv_int_prim [V_int (-7); V_int 2] = Some (V_int (-3)).
Proof. spec_ex. Qed.

Example ediv_ex : prim_sem ediv_int_prim [V_int (-7); V_int 2] = Some (V_int (-4)).
Proof. spec_ex. Qed.

Example emod_neg_divisor_ex : prim_sem emod_int_prim [V_int (-7); V_int (-2)] = Some (V_int 1).
Proof. spec_ex. Qed.

Example div_zero_ex : prim_sem tdiv_int_prim [V_int 5; V_int 0] = Some (V_int 0) ∧
                      prim_sem ediv_int_prim [V_int 5; V_int 0] = Some (V_int 0) ∧
                      prim_sem tmod_int_prim [V_int 5; V_int 0] = Some (V_int 5) ∧
                      prim_sem emod_int_prim [V_int 5; V_int 0] = Some (V_int 5).
Proof. spec_ex. Qed.

Example pow2_negative_ex : prim_sem pow2_prim [V_int (-1)] = Some (V_int 0).
Proof. spec_ex. Qed.

Example sub_nat_ex : prim_sem sub_nat_prim [V_int 2; V_int 5] = Some (V_int 0).
Proof. spec_ex. Qed.

(** ** Inverting the semantics *)

(** [sem_inv H], for [H : prim_sem p vs = Some v], computes [prim_sem],
case splits on each match it is stuck on, discarding the cases where
it is [None], and finally substitutes the result for [v]. The guards
of the cases are kept as hypotheses named [Hpre]. *)
Ltac sem_inv H :=
  simpl in H; unfold when in H;
  repeat lazymatch type of H with
  | Some _ = Some ?v => is_var v; injection H as <-
  | Some _ = Some _ => injection H as H; subst
  | None = Some _ => discriminate H
  | context [fmap _ ?r] => let E := fresh "Hpre" in destruct r eqn:E; simpl in H
  | context [match ?x with _ => _ end] =>
      first [ is_var x; destruct x; simpl in H
            | let E := fresh "Hpre" in destruct x eqn:E; simpl in H ]
  end.

(** [solve_sem] proves the usual side conditions on the semantics of a
primitive, of the form [∀ xs v, prim_sem p vs = Some v → Q]. *)
Ltac solve_sem :=
  intros;
  lazymatch goal with H : prim_sem _ _ = Some _ |- _ => sem_inv H end;
  first [ by eauto | bool_to_prop; repeat split; first [done | lia] ].
