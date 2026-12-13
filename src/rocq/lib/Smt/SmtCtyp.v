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

From Stdlib Require Import ZArith.
From stdpp Require Import base.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require Import Smt.SmtExp.

Open Scope Z_scope.

Inductive styp :=
  | ST_int
  | ST_bits
  | ST_bit
  | ST_bool.

Inductive ctyp :=
  | CT_lint
  | CT_fint (n : N)
  | CT_constant (c : Z)
  | CT_lbits
  | CT_sbits (n : N)
  | CT_fbits (n : N)
  | CT_bool.

Definition subtyp (t : ctyp) (t_s : styp) : Prop :=
  match t_s, t with
  | ST_int, (CT_lint | CT_fint _ | CT_constant _) => True
  | ST_bits, (CT_lbits | CT_sbits _ | CT_fbits _) => True
  (* Jib has no separate bit type: [bit] is lowered to [CT_fbits 1]. *)
  | ST_bit, CT_fbits n => n = 1%N
  | ST_bool, CT_bool => True
  | _, _ => False
  end.

Record config := {
  (** The width of [CT_lint] integers. *)
  cfg_lint_width : N;
  (** The maximum length of [CT_lbits] bitvectors. *)
  cfg_lbits_width : N
}.

Definition is_bits (ct : ctyp) : bool :=
  match ct with
  | CT_lbits | CT_sbits _ | CT_fbits _ => true
  | _ => false
  end.

Definition in_signed_range (n : N) (i : Z) : Prop :=
  - bv_half_modulus n ≤ i < bv_half_modulus n.

Definition in_signed_range_b (n : N) (i : Z) : bool :=
  Z.leb (- bv_half_modulus n) i && Z.ltb i (bv_half_modulus n).

Lemma in_signed_range_b_spec n i : in_signed_range_b n i = true ↔ in_signed_range n i.
Proof.
  unfold in_signed_range_b, in_signed_range.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. done.
Qed.

(** [signed_width c] is the width used to store the constant [c]. This matches
[required_width] in [smt_gen.ml], so [signed_width 0 = 1]. It is not always
minimal: [signed_width (-2^k) = k + 2]. *)
Definition signed_width (c : Z) : N := (N.size (Z.abs_N c) + 1)%N.

Lemma signed_width_in_range c : in_signed_range (signed_width c) c.
Proof.
  unfold in_signed_range, signed_width, bv_half_modulus, bv_modulus.
  rewrite N2Z.inj_add, Z.pow_add_r, Z.pow_1_r, Z.div_mul by lia.
  pose proof (N.size_gt (Z.abs_N c)) as H.
  apply N2Z.inj_lt in H. rewrite N2Z.inj_pow, Z_of_N_abs in H.
  lia.
Qed.

Definition valid (ct : ctyp) (v : value) : Prop :=
  match ct, v with
  | CT_bool, V_bool _ => True
  | CT_lint, V_int _ => True
  | CT_fint n, V_int i => in_signed_range n i
  | CT_constant c, V_int i => i = c
  | CT_lbits, V_bitvector _ => True
  | CT_sbits n, V_bitvector b => (b.(bvn_n) ≤ n)%N
  | CT_fbits n, V_bitvector b => b.(bvn_n) = n
  | _, _ => False
  end.

Definition fits (cfg : config) (ct : ctyp) (v : value) : Prop :=
  valid ct v ∧
  match ct, v with
  | CT_lint, V_int i => in_signed_range cfg.(cfg_lint_width) i
  | CT_lbits, V_bitvector b => (b.(bvn_n) ≤ cfg.(cfg_lbits_width))%N
  | _, _ => True
  end.

(** The shape of the SMT encoding. For integers we store the unsigned (two's
complement) encoding, so [encodes] together with [fits] gives that the signed
interpretation is the integer. Variable-width bitvectors are canonical: the length is the actual width, and
the contents is exactly the unsigned value, so all bits above the length are
zero. *)
Definition encodes (cfg : config) (ct : ctyp) (s : sval) (v : value) : Prop :=
  match ct, s, v with
  | CT_bool, Bool b, V_bool b' => b = b'
  | CT_lint, Bv n z, V_int i => n = cfg.(cfg_lint_width) ∧ bv_signed z = i
  | CT_fint w, Bv n z, V_int i => n = w ∧ bv_signed z = i
  | CT_constant c, Bv n z, V_int i => n = signed_width c ∧ bv_signed z = i
  | CT_fbits w, Bv n z, V_bitvector b => n = w ∧ bv_to_bvn z = b
  | CT_lbits, Sbv n l z, V_bitvector b =>
      n = cfg.(cfg_lbits_width) ∧
      bv_unsigned l = Z.of_N b.(bvn_n) ∧ bv_unsigned z = bvn_unsigned b
  | CT_sbits w, Sbv n l z, V_bitvector b =>
      n = w ∧ bv_unsigned l = Z.of_N b.(bvn_n) ∧ bv_unsigned z = bvn_unsigned b
  | _, _, _ => False
  end.

Definition repr (cfg : config) (ct : ctyp) (s : sval) (v : value) : Prop :=
  fits cfg ct v ∧ encodes cfg ct s v.

(** ** Basic properties of [repr] *)

(** The SMT sort used to represent each [ctyp]. *)
Definition ctyp_sort (cfg : config) (ct : ctyp) : sort :=
  match ct with
  | CT_bool => SBool
  | CT_lint => SBitVec cfg.(cfg_lint_width)
  | CT_fint n => SBitVec n
  | CT_constant c => SBitVec (signed_width c)
  | CT_fbits n => SBitVec n
  | CT_lbits => SSbv cfg.(cfg_lbits_width)
  | CT_sbits n => SSbv n
  end.

Lemma encodes_sort cfg ct s v :
  encodes cfg ct s v → sort_of s = ctyp_sort cfg ct.
Proof.
  destruct ct, s, v; simpl; try contradiction; intros H;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end; by subst.
Qed.

Lemma repr_sort cfg ct s v :
  repr cfg ct s v → sort_of s = ctyp_sort cfg ct.
Proof. intros [_ H]. by eapply encodes_sort. Qed.

Lemma repr_fits cfg ct s v : repr cfg ct s v → fits cfg ct v.
Proof. by intros []. Qed.

Lemma fits_valid cfg ct v : fits cfg ct v → valid ct v.
Proof. by intros []. Qed.

Lemma repr_valid cfg ct s v : repr cfg ct s v → valid ct v.
Proof. intros ?%repr_fits. by eapply fits_valid. Qed.

(** SMT equality on representations agrees with equality of the represented
values. *)
Lemma encodes_eq cfg ct s1 s2 v1 v2 :
  encodes cfg ct s1 v1 →
  encodes cfg ct s2 v2 →
  ∃ b, eval_eq s1 s2 = Some b ∧ (b = true ↔ v1 = v2).
Proof.
  destruct ct, s1 as [b1 | n1 x1 | n1 l1 x1], v1; simpl; try contradiction;
    destruct s2 as [b2 | n2 x2 | n2 l2 x2], v2; simpl; try contradiction;
    intros H1 H2;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end; subst;
    simpl; try rewrite decide_True by done; eexists; (split; [done |]).
  (* Booleans *)
  all: try (rewrite Bool.eqb_true_iff; split; congruence).
  (* Integers, compared via their signed interpretation *)
  all: try (rewrite bool_decide_eq_true, <- bv_eq, bv_eq_signed;
            split; [by intros -> | by intros [=]]).
  (* Fixed-width bitvectors *)
  all: try (rewrite bool_decide_eq_true, <- bv_eq;
            split; [by intros -> | by intros [= ?%(inj _)]]).
  (* Variable-width bitvectors *)
  all: rewrite andb_true_iff, !bool_decide_eq_true;
    split; [intros [? ?] | intros [= <-]]; [| lia].
  all: f_equal; apply bvn_eq; lia.
Qed.

Lemma repr_eq cfg ct s1 s2 v1 v2 :
  repr cfg ct s1 v1 →
  repr cfg ct s2 v2 →
  ∃ b, eval_eq s1 s2 = Some b ∧ (b = true ↔ v1 = v2).
Proof. intros [_ H1] [_ H2]. by eapply encodes_eq. Qed.

(** ** Sanity checks: [repr] is inhabited for the less obvious cases *)

Example repr_constant_neg cfg : repr cfg (CT_constant (-3)) (Bv 3 (Z_to_bv 3 (-3))) (V_int (-3)).
Proof. split; [split; [done | exact I] | split; [done | by vm_compute]]. Qed.

Example repr_constant_zero cfg : repr cfg (CT_constant 0) (Bv 1 (Z_to_bv 1 0)) (V_int 0).
Proof. split; [split; [done | exact I] | split; [done | by vm_compute]]. Qed.

(** A 3-bit value [0b101] stored in an [lbits] of maximum width 8. *)
Example repr_lbits :
  let cfg := {| cfg_lint_width := 16; cfg_lbits_width := 8 |} in
  repr cfg CT_lbits (Sbv 8 (Z_to_bv _ 3) (Z_to_bv 8 5)) (V_bitvector (Z_to_bv 3 5)).
Proof. split; [split; [exact I | simpl; lia] | by vm_compute]. Qed.

(** Zero-width bitvectors are representable, as a variable-width value. *)
Example repr_sbits_empty cfg : repr cfg (CT_sbits 4) (Sbv 4 (Z_to_bv _ 0) (Z_to_bv 4 0)) (V_bitvector (Z_to_bv 0 0)).
Proof. split; [split; [simpl; lia | exact I] | by vm_compute]. Qed.
