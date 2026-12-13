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

(** * SMT bitvector expressions

A small SMT-LIB like term language, used as the target of the verified primitive
generators in [SmtGen].

There are a few differences with vanilla SMT-LIB - we allow zero-width
bitvectors, like Sail does, we provide a default encoding for variable width
bitvectors, and add some extra operations. *)

From Stdlib Require Import ZArith.
From stdpp Require Import base.
From stdpp Require Import bitvector.definitions.

From Sail Require Import OptionUtil.

Open Scope Z_scope.

(** [Bvclz] and [Bvctz] count leading and trailing zeros. They are not SMT-LIB
operations, and are lowered into real SMT-LIB when required. *)

Inductive unop :=
  | Bvnot
  | Bvneg
  | Bvclz
  | Bvctz.

(** Binary bitvector operations. *)

Inductive binop :=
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
  | Bvsrem.

(** Comparison operators on bitvectors. *)

Inductive cmpop :=
  | Bvult
  | Bvule
  | Bvslt
  | Bvsle.

Inductive exp :=
  | Bool_lit (b : bool)
  | Bitvec_lit (n : N) (b : bv n)
  (** Variables are numbered, and bound by the caller. *)
  | Var (x : nat)
  | Not (e : exp)
  | And (e1 e2 : exp)
  | Or (e1 e2 : exp)
  | Eq (e1 e2 : exp)
  | Ite (c t e : exp)
  | Unop (op : unop) (e : exp)
  | Binop (op : binop) (e1 e2 : exp)
  | Cmp (op : cmpop) (e1 e2 : exp)
  | Concat (e1 e2 : exp)
  (** [Extract hi lo w e] extracts bits [hi] down to [lo] of [e], which has width [w]. *)
  | Extract (hi lo w : N) (e : exp)
  (** [ZeroExtend w k e] and [SignExtend w k e] extend [e] by [k] bits, giving a result of width [w]. *)
  | ZeroExtend (w k : N) (e : exp)
  | SignExtend (w k : N) (e : exp)
  (** Sail supports variable sized bitvectors, so we allow encoding these in our
      SMT representation as a length + contents pair. *)
  | Sbv_mk (len contents : exp)
  | Sbv_len (e : exp)
  | Sbv_contents (e : exp).

(** ** Semantics *)

(** [required_width n] is the width of the length field of a variable-width
bitvector with maximum length [n]. It is the number of bits needed to store [n]
as a signed integer, so it matches [required_width] (and therefore
[lbits_index]) in [smt_gen.ml]. *)
Definition required_width (n : N) : N := N.size n + 1.

(** Values of SMT terms. Bitvectors are a width and their unsigned
value, and variable-width bitvectors are a length (of width [iw]) with
contents (of width [w]). *)
Inductive sval :=
  | Bool (b : bool)
  | Bv (n : N) (b : bv n)
  | Sbv (n : N) (w : bv (required_width n)) (b : bv n).

(** Sorts of SMT terms. *)
Inductive sort :=
  | SBool
  | SBitVec (n : N)
  | SSbv (n : N).

Global Instance sort_eq_dec : EqDecision sort.
Proof. solve_decision. Defined.

Definition sort_of (v : sval) : sort :=
  match v with
  | Bool _ => SBool
  | Bv n _ => SBitVec n
  | Sbv n _ _ => SSbv n
  end.

(** Variable environments map variable [x] to the [x]th element. *)
Definition env := list sval.

Definition as_bool (v : sval) : option bool :=
  match v with
  | Bool b => Some b
  | _ => None
  end.

(** [as_bv n v] succeeds if [v] is a bitvector of width [n]. *)
Definition as_bv (n : N) (v : sval) : option (bv n) :=
  match v with
  | Bv _ b => bvn_to_bv n b
  | _ => None
  end.

Definition bv_clz {n} (x : bv n) : Z :=
  let v := bv_unsigned x in
  if Z.eqb v 0 then Z.of_N n else Z.of_N n - (Z.log2 v + 1).

Definition bv_ctz {n} (x : bv n) : Z :=
  let v := bv_unsigned x in
  if Z.eqb v 0 then Z.of_N n else Z.log2 (Z.land v (- v)).

(** SMT-LIB defines [bvudiv x 0] to be all ones. *)
Definition smt_udiv {n} (x y : bv n) : bv n :=
  if Z.eqb (bv_unsigned y) 0 then Z_to_bv n (-1) else bv_divu x y.

(** SMT-LIB defines [bvsdiv] in terms of [bvudiv] on the absolute values, so
    [bvsdiv x 0] is [-1] when [x] is non-negative, and [1] otherwise. *)
Definition smt_sdiv {n} (x y : bv n) : bv n :=
  if Z.eqb (bv_unsigned y) 0 then
    Z_to_bv n (if Z.ltb (bv_signed x) 0 then 1 else -1)
  else bv_quots x y.

(** For [bvurem] and [bvsrem], [Z.modulo x 0 = x] and [Z.rem x 0 = x] already
    agree with SMT-LIB. *)

Definition eval_unop (op : unop) {n} (x : bv n) : bv n :=
  match op with
  | Bvnot => bv_not x
  | Bvneg => bv_opp x
  | Bvclz => Z_to_bv n (bv_clz x)
  | Bvctz => Z_to_bv n (bv_ctz x)
  end.

Definition eval_binop (op : binop) {n} (x y : bv n) : bv n :=
  match op with
  | Bvadd => bv_add x y
  | Bvsub => bv_sub x y
  | Bvmul => bv_mul x y
  | Bvand => bv_and x y
  | Bvor => bv_or x y
  | Bvxor => bv_xor x y
  | Bvshl => bv_shiftl x y
  | Bvlshr => bv_shiftr x y
  | Bvashr => bv_ashiftr x y
  | Bvudiv => smt_udiv x y
  | Bvurem => bv_modu x y
  | Bvsdiv => smt_sdiv x y
  | Bvsrem => bv_rems x y
  end.

Definition eval_cmpop (op : cmpop) {n} (x y : bv n) : bool :=
  match op with
  | Bvult => Z.ltb (bv_unsigned x) (bv_unsigned y)
  | Bvule => Z.leb (bv_unsigned x) (bv_unsigned y)
  | Bvslt => Z.ltb (bv_signed x) (bv_signed y)
  | Bvsle => Z.leb (bv_signed x) (bv_signed y)
  end.

(** Equality is only defined between values of the same sort. *)
Definition eval_eq (v1 v2 : sval) : option bool :=
  match v1, v2 with
  | Bool b1, Bool b2 => Some (Bool.eqb b1 b2)
  | Bv n1 x1, Bv n2 x2 =>
      if decide (n1 = n2) then Some (bool_decide (bv_unsigned x1 = bv_unsigned x2))
      else None
  | Sbv n1 l1 x1, Sbv n2 l2 x2 =>
      if decide (n1 = n2) then
        Some (bool_decide (bv_unsigned l1 = bv_unsigned l2)
              && bool_decide (bv_unsigned x1 = bv_unsigned x2))
      else None
  | _, _ => None
  end.

(** We use [option_bind] from [OptionUtil] rather than stdpp's [mbind], as the
    latter is typed via the [MBind] class, which forces [Obj.magic] into the
    extracted OCaml. The local [←] notation shadows stdpp's; use [>>=] rather
    than stdpp's [≫=] for bind. *)
Local Notation "x ← y ; z" := (option_bind y (λ x, z))
  (at level 20, y at level 100, z at level 200, only parsing).

Local Notation "m ≫= f" := (option_bind m f) (at level 60, right associativity, only parsing).

(** [eval ρ e] evaluates [e] in the environment [ρ]. It returns [None] if [e]
    is ill-sorted, or contains a variable not bound by [ρ]. *)
Fixpoint eval (ρ : env) (e : exp) : option sval :=
  match e with
  | Bool_lit b => Some (Bool b)
  | Bitvec_lit n b => Some (Bv n b)
  | Var x => nth_error ρ x
  | Not e =>
      b ← eval ρ e ≫= as_bool;
      Some (Bool (negb b))
  | And e1 e2 =>
      b1 ← eval ρ e1 ≫= as_bool;
      b2 ← eval ρ e2 ≫= as_bool;
      Some (Bool (b1 && b2))
  | Or e1 e2 =>
      b1 ← eval ρ e1 ≫= as_bool;
      b2 ← eval ρ e2 ≫= as_bool;
      Some (Bool (b1 || b2))
  | Eq e1 e2 =>
      v1 ← eval ρ e1;
      v2 ← eval ρ e2;
      b ← eval_eq v1 v2;
      Some (Bool b)
  | Ite c t e =>
      b ← eval ρ c ≫= as_bool;
      v1 ← eval ρ t;
      v2 ← eval ρ e;
      if decide (sort_of v1 = sort_of v2) then Some (if (b : bool) then v1 else v2)
      else None
  | Unop op e =>
      match eval ρ e with
      | Some (Bv n x) => Some (Bv n (eval_unop op x))
      | _ => None
      end
  | Binop op e1 e2 =>
      match eval ρ e1 with
      | Some (Bv n x) =>
          y ← eval ρ e2 ≫= as_bv n;
          Some (Bv n (eval_binop op x y))
      | _ => None
      end
  | Cmp op e1 e2 =>
      match eval ρ e1 with
      | Some (Bv n x) =>
          y ← eval ρ e2 ≫= as_bv n;
          Some (Bool (eval_cmpop op x y))
      | _ => None
      end
  | Concat e1 e2 =>
      match eval ρ e1, eval ρ e2 with
      | Some (Bv n1 x), Some (Bv n2 y) => Some (Bv (n1 + n2) (bv_concat (n1 + n2) x y))
      | _, _ => None
      end
  | Extract hi lo w e =>
      x ← eval ρ e ≫= as_bv w;
      if decide (lo ≤ hi < w)%N then
        Some (Bv (hi - lo + 1) (bv_extract lo (hi - lo + 1) x))
      else None
  | ZeroExtend w k e =>
      x ← eval ρ e ≫= as_bv (w - k);
      if decide (k ≤ w)%N then Some (Bv w (bv_zero_extend w x)) else None
  | SignExtend w k e =>
      x ← eval ρ e ≫= as_bv (w - k);
      if decide (k ≤ w)%N then Some (Bv w (bv_sign_extend w x)) else None
  | Sbv_mk len contents =>
      match eval ρ contents with
      | Some (Bv n x) =>
          l ← eval ρ len ≫= as_bv (required_width n);
          Some (Sbv n l x)
      | _ => None
      end
  | Sbv_len e =>
      match eval ρ e with
      | Some (Sbv n l _) => Some (Bv (required_width n) l)
      | _ => None
      end
  | Sbv_contents e =>
      match eval ρ e with
      | Some (Sbv n _ x) => Some (Bv n x)
      | _ => None
      end
  end.
