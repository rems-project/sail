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

(** * Verified SMT generation for bitvector shifts

[shiftl], [shiftr] and [arith_shiftr] shift a bitvector by any integer;
a negative amount shifts the other way. [shift_bits_left] and
[shift_bits_right] shift by the unsigned value of a bitvector, which we
convert to a non-negative integer and handle in the same way.

The shift is computed on the contents at width [K], at least the length
[L] of the bitvector. The amount is clamped to [K]: shifting by more
than that gives the same result (all bits shifted out, or all copies of
the sign bit). For arithmetic shifts the contents are first
sign-extended from [L] to [K] bits. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import micromega.Lia.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require PrimBits.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtEval.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.
From Sail Require Import Smt.SmtSpec.
From Sail Require Import Smt.SmtResize.
From Sail Require Import Smt.SmtInt.
From Sail Require Import Smt.SmtView.
From Sail Require Import Smt.SmtBits.
From Sail Require Import Smt.SmtExtend.

Open Scope Z_scope.
Open Scope gen_scope.

(** ** Arithmetic *)

Lemma pow2_K_gt K : Z.of_N K < bv_modulus K.
Proof. unfold bv_modulus. apply Z.pow_gt_lin_r; lia. Qed.

(** Shifting left by at least [L] clears every bit below [L]. *)
Lemma wrap_shiftl_big L u a : 0 ≤ u → Z.of_N L ≤ a → bv_wrap L (Z.shiftl u a) = 0.
Proof.
  intros Hu Ha. rewrite Z.shiftl_mul_pow2 by lia. unfold bv_wrap, bv_modulus.
  replace a with (Z.of_N L + (a - Z.of_N L)) by lia. rewrite Z.pow_add_r by lia.
  replace (u * (2 ^ Z.of_N L * 2 ^ (a - Z.of_N L))) with ((u * 2 ^ (a - Z.of_N L)) * 2 ^ Z.of_N L) by lia.
  apply Z.mod_mul. apply Z.pow_nonzero; lia.
Qed.

(** Clamping a left shift to [K ≥ L] does not change it modulo [2 ^ L]. *)
Lemma wrap_shiftl_clamp L K u j :
  (L ≤ K)%N → 0 ≤ u → 0 ≤ j →
  bv_wrap L (bv_wrap K (Z.shiftl u (Z.min j (Z.of_N K)))) = bv_wrap L (Z.shiftl u j).
Proof.
  intros HLK Hu Hj. rewrite bv_wrap_wrap by done.
  destruct (Z.le_ge_cases j (Z.of_N K)); [by rewrite Z.min_l |].
  rewrite Z.min_r by lia. rewrite !wrap_shiftl_big; lia.
Qed.

Lemma wrap_shiftl_clamp' L K u j :
  (L ≤ K)%N → 0 ≤ u → 0 ≤ j →
  bv_wrap L (Z.shiftl u (Z.min j (Z.of_N K))) = bv_wrap L (Z.shiftl u j).
Proof.
  intros HLK Hu Hj. rewrite <- (bv_wrap_wrap L K (Z.shiftl u _)) by done. by apply wrap_shiftl_clamp.
Qed.

(** Shifting right by at least the width gives 0. *)
Lemma shiftr_clamp_u K u j :
  0 ≤ u < bv_modulus K → 0 ≤ j → Z.shiftr u (Z.min j (Z.of_N K)) = Z.shiftr u j.
Proof.
  intros Hu Hj. destruct (Z.le_ge_cases j (Z.of_N K)); [by rewrite Z.min_l |].
  rewrite Z.min_r by lia. rewrite !Z.shiftr_div_pow2 by lia. unfold bv_modulus in *.
  assert (2 ^ Z.of_N K ≤ 2 ^ j) by (apply Z.pow_le_mono_r; lia).
  rewrite !Z.div_small; lia.
Qed.

Lemma shiftr_lt u L j : 0 ≤ u < 2 ^ Z.of_N L → 0 ≤ j → 0 ≤ Z.shiftr u j < 2 ^ Z.of_N L.
Proof.
  intros Hu Hj. rewrite Z.shiftr_div_pow2 by done.
  assert (0 < 2 ^ j) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
  assert (1 ≤ 2 ^ j) by lia. nia.
Qed.

(** ** Clamping an amount, as an unsigned value *)

Lemma eval_uclamp env m e (s : bv m) B K :
  eval env e = Some (Bv m s) →
  0 ≤ B < bv_modulus K →
  ∃ z : bv K, eval env (clamp m e B K) = Some (Bv K z) ∧
    (0 ≤ bv_signed s → bv_unsigned z = Z.min (bv_signed s) B).
Proof.
  intros He HB. unfold clamp. set (J := N.max m (signed_width B)).
  destruct (eval_cast_int env m J e s He) as (s' & Hs' & Hss').
  pose proof (eval_cmp env Bvsle _ _ J _ _ (eval_lit_Z env J B) Hs') as Hc.
  destruct (eval_cast_int env m K e s He) as (s'' & Hs'' & Hss'').
  eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hc (eval_lit_Z env K B) Hs'') |].
  intros Hs0. simpl.
  assert (Hsx : bv_signed s' = bv_signed s).
  { rewrite Hss'. destruct (decide (m = 0%N)) as [-> | Hm].
    - by rewrite bv_signed_N_0, bv_swrap_0.
    - apply bv_swrap_small. eapply in_signed_range_mono; [| by apply in_signed_range_signed]. lia. }
  rewrite Hsx, lit_signed by (eapply in_signed_range_mono; [| apply signed_width_in_range]; lia).
  destruct (Z.leb_spec B (bv_signed s)).
  - rewrite Z.min_r by lia. rewrite Z_to_bv_unsigned. by apply bv_wrap_small.
  - rewrite Z.min_l by lia.
    rewrite <- bv_wrap_signed, Hss'', bv_wrap_swrap. apply bv_wrap_small. lia.
Qed.

(** ** Sign-extending the contents to width [K] *)

(** The signed value of an [L]-bit unsigned value [u]. *)
Definition signed_of (L : N) (u : Z) : Z :=
  if (L =? 0)%N then 0 else if u <? 2 ^ (Z.of_N L - 1) then u else u - 2 ^ Z.of_N L.

Lemma signed_of_bvn (b : bvn) : bv_signed b.(bvn_val) = signed_of b.(bvn_n) (bvn_unsigned b).
Proof. rewrite bvn_signed_cases. done. Qed.

Lemma wrap_signed_of L u : 0 ≤ u < 2 ^ Z.of_N L → bv_wrap L (signed_of L u) = u.
Proof.
  intros Hu. unfold signed_of. destruct (N.eqb_spec L 0) as [-> | HL].
  { simpl in Hu. assert (u = 0) as -> by lia. apply bv_wrap_0. }
  destruct (Z.ltb_spec u (2 ^ (Z.of_N L - 1))).
  - apply bv_wrap_small. unfold bv_modulus. lia.
  - unfold bv_wrap, bv_modulus. symmetry. apply Z.mod_unique with (-1); lia.
Qed.

Lemma signed_of_range L K u :
  (L ≤ K)%N → K ≠ 0%N → 0 ≤ u < 2 ^ Z.of_N L → in_signed_range K (signed_of L u).
Proof.
  intros HLK HK Hu. unfold in_signed_range. rewrite bv_half_modulus_pow by done.
  assert (2 ^ (Z.of_N L - 1) ≤ 2 ^ (Z.of_N K - 1)) by (apply Z.pow_le_mono_r; lia).
  assert (0 < 2 ^ (Z.of_N K - 1)) by (apply Z.pow_pos_nonneg; lia).
  unfold signed_of. destruct (N.eqb_spec L 0) as [-> | HL]; [lia |].
  assert (Hh : 2 ^ Z.of_N L = 2 * 2 ^ (Z.of_N L - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  destruct (Z.ltb_spec u (2 ^ (Z.of_N L - 1))); lia.
Qed.

Definition sext_K (K : N) (le ce : exp) : exp :=
  Binop Bvadd ce (Ite (se_top K (Sbv_mk le ce)) (Binop Bvsub (lit K (-1)) (mask K le)) (lit K 0)).

Lemma eval_sext_K env K le ce (l : bv (required_width K)) (c : bv K) :
  eval env le = Some (Bv _ l) →
  eval env ce = Some (Bv K c) →
  ∃ s : bv K, eval env (sext_K K le ce) = Some (Bv K s) ∧
    ∀ L, bv_unsigned l = Z.of_N L → (L ≤ K)%N → 0 ≤ bv_unsigned c < 2 ^ Z.of_N L →
      bv_signed s = signed_of L (bv_unsigned c).
Proof.
  intros Hl Hc.
  destruct (eval_sbv_mk env le ce K _ l c Hc Hl eq_refl) as (l' & Hmk & Hul').
  destruct (eval_se_top env K _ l' c Hmk) as (t & Ht & Htv).
  destruct (eval_mask env K le l Hl) as (mk & Hmk' & Hmkv).
  pose proof (eval_binop env Bvsub _ _ K _ _ (eval_lit_Z env K (-1)) Hmk') as Hd.
  pose proof (eval_ite_bv env _ _ _ t K _ _ Ht Hd (eval_lit_Z env K 0)) as Hite.
  eexists. split; [exact (eval_binop env Bvadd _ _ K _ _ Hc Hite) |].
  intros L Hl1 HLK Hu.
  specialize (Htv ltac:(lia)). rewrite Hul', Hl1 in Htv. subst t.
  destruct (decide (K = 0%N)) as [-> | HK].
  { assert (L = 0%N) as -> by lia. rewrite bv_signed_N_0. done. }
  pose proof (signed_of_range L K (bv_unsigned c) HLK HK Hu) as Hr.
  revert Hr. unfold signed_of. cbn [SmtExp.eval_binop].
  destruct (N.eqb_spec L 0) as [HL0 | HL0].
  { subst L. simpl in *. intros _. assert (bv_unsigned c = 0) as Hc0 by lia.
    erewrite bv_signed_of_wrap; [apply bv_swrap_0 |].
    by rewrite bv_add_unsigned, Hc0, unsigned_zero. }
  replace (Z.of_N L =? 0) with false by (symmetry; apply Z.eqb_neq; lia). simpl.
  destruct (Z.leb_spec (2 ^ (Z.of_N L - 1)) (bv_unsigned c));
    destruct (Z.ltb_spec (bv_unsigned c) (2 ^ (Z.of_N L - 1))); try lia; simpl; intros Hr.
  - erewrite (bv_signed_of_wrap K _ (bv_unsigned c - 2 ^ Z.of_N L)); [by apply bv_swrap_small |].
    rewrite bv_add_unsigned, bv_sub_unsigned, Z_to_bv_unsigned, Hmkv by lia.
    rewrite Hl1, bv_wrap_sub_idemp_l, bv_wrap_add_idemp_r, Z.ones_equiv. f_equal. lia.
  - erewrite (bv_signed_of_wrap K _ (bv_unsigned c)); [by apply bv_swrap_small |].
    by rewrite bv_add_unsigned, unsigned_zero, Z.add_0_r.
Qed.

(** ** The shift body *)

Inductive shift_kind := Shl | Lshr | Ashr.

Definition kind_spec (k : shift_kind) (L : N) (u j : Z) : Z :=
  match k with
  | Shl => Z.shiftl u j
  | Lshr => Z.shiftr u j
  | Ashr => Z.shiftr (signed_of L u) j
  end.

Definition shl_part (K : N) (le ce amt : exp) : exp := Binop Bvand (Binop Bvshl ce amt) (mask K le).
Definition pos_amt (K m : N) (ea : exp) : exp := clamp m ea (Z.of_N K) K.
Definition neg_amt (K m : N) (ea : exp) : exp :=
  clamp (m + 1) (Unop Bvneg (cast_int m (m + 1) ea)) (Z.of_N K) K.

(** Shift the contents [ce] (of length [le]) at width [K] by the integer [ea] of width [m]. *)
Definition sh_body (k : shift_kind) (K : N) (le ce : exp) (m : N) (ea : exp) : exp :=
  let neg := Cmp Bvslt ea (lit m 0) in
  match k with
  | Shl => Ite neg (Binop Bvlshr ce (neg_amt K m ea)) (shl_part K le ce (pos_amt K m ea))
  | Lshr => Ite neg (shl_part K le ce (neg_amt K m ea)) (Binop Bvlshr ce (pos_amt K m ea))
  | Ashr => Ite neg (shl_part K le ce (neg_amt K m ea))
                  (Binop Bvand (Binop Bvashr (sext_K K le ce) (pos_amt K m ea)) (mask K le))
  end.

Lemma eval_neg_amt env K m ea (a : bv m) :
  eval env ea = Some (Bv m a) →
  ∃ z : bv K, eval env (neg_amt K m ea) = Some (Bv K z) ∧
    (bv_signed a ≤ 0 → bv_unsigned z = Z.min (- bv_signed a) (Z.of_N K)).
Proof.
  intros Ha. unfold neg_amt.
  destruct (eval_cast_int env m (m + 1) ea a Ha) as (a' & Ha' & Hsa').
  pose proof (eval_unop env Bvneg _ _ a' Ha') as Hn.
  destruct (eval_uclamp env (m + 1) _ _ (Z.of_N K) K Hn) as (z & Hz & Hzv);
    [pose proof (pow2_K_gt K); lia |].
  exists z. split; [done |]. intros Hle.
  (* [- a] is exact at width [m + 1] *)
  assert (Hneg : bv_signed (SmtExp.eval_unop Bvneg a') = - bv_signed a).
  { simpl. destruct (decide (m = 0%N)) as [-> | Hm].
    - rewrite bv_signed_N_0 in *. transitivity (bv_swrap (0 + 1) 0); [| by rewrite bv_swrap_0].
      apply bv_signed_of_wrap. rewrite bv_opp_unsigned.
      rewrite <- bv_wrap_signed, Hsa', bv_swrap_0, bv_wrap_0. done.
    - pose proof (in_signed_range_signed m a Hm) as Hr.
      assert (Hsa : bv_signed a' = bv_signed a).
      { rewrite Hsa'. apply bv_swrap_small. eapply in_signed_range_mono; [| exact Hr]. lia. }
      erewrite bv_signed_of_wrap; [apply bv_swrap_small |].
      + destruct (in_signed_range_bound m _ Hr) as (_ & Hr').
        unfold in_signed_range. rewrite bv_half_modulus_succ.
        pose proof (bv_half_modulus_twice m Hm). lia.
      + rewrite bv_opp_unsigned, <- Hsa. by rewrite <- (bv_wrap_opp_idemp _ (bv_signed a')), bv_wrap_signed. }
  rewrite Hzv, Hneg; lia.
Qed.

Lemma eval_pos_amt env K m ea (a : bv m) :
  eval env ea = Some (Bv m a) →
  ∃ z : bv K, eval env (pos_amt K m ea) = Some (Bv K z) ∧
    (0 ≤ bv_signed a → bv_unsigned z = Z.min (bv_signed a) (Z.of_N K)).
Proof. intros Ha. apply eval_uclamp; [done |]. pose proof (pow2_K_gt K). lia. Qed.

Lemma eval_shl_part env K le ce amt (l : bv (required_width K)) (c z : bv K) :
  eval env le = Some (Bv _ l) →
  eval env ce = Some (Bv K c) →
  eval env amt = Some (Bv K z) →
  ∃ r : bv K, eval env (shl_part K le ce amt) = Some (Bv K r) ∧
    ∀ L, bv_unsigned l = Z.of_N L → (L ≤ K)%N →
      bv_unsigned r = bv_wrap L (Z.shiftl (bv_unsigned c) (bv_unsigned z)).
Proof.
  intros Hl Hc Hz.
  pose proof (eval_binop env Bvshl _ _ K _ _ Hc Hz) as Hsh.
  destruct (eval_mask_and env K _ _ _ l Hsh Hl) as (r & Hr & Hrv).
  exists r. split; [done |]. intros L Hl1 HLK.
  rewrite Hrv by lia. cbn [SmtExp.eval_binop]. rewrite bv_shiftl_unsigned, Hl1.
  apply land_mask_wrap. done.
Qed.

Theorem eval_sh_body k env K le ce m ea (l : bv (required_width K)) (c : bv K) (a : bv m) :
  eval env le = Some (Bv _ l) →
  eval env ce = Some (Bv K c) →
  eval env ea = Some (Bv m a) →
  ∃ z : bv K, eval env (sh_body k K le ce m ea) = Some (Bv K z) ∧
    ∀ L, bv_unsigned l = Z.of_N L → (L ≤ K)%N → 0 ≤ bv_unsigned c < 2 ^ Z.of_N L →
      bv_unsigned z = bv_wrap L (kind_spec k L (bv_unsigned c) (bv_signed a)).
Proof.
  intros Hl Hc Ha.
  pose proof (eval_cmp env Bvslt ea (lit m 0) m a _ Ha (eval_lit_Z env m 0)) as Hneg.
  destruct (eval_neg_amt env K m ea a Ha) as (na & Hna & Hnav).
  destruct (eval_pos_amt env K m ea a Ha) as (pa & Hpa & Hpav).
  destruct (eval_shl_part env K le ce _ l c na Hl Hc Hna) as (sn & Hsn & Hsnv).
  destruct (eval_shl_part env K le ce _ l c pa Hl Hc Hpa) as (sp & Hsp & Hspv).
  pose proof (eval_binop env Bvlshr _ _ K _ _ Hc Hna) as Hrn.
  pose proof (eval_binop env Bvlshr _ _ K _ _ Hc Hpa) as Hrp.
  destruct (eval_sext_K env K le ce l c Hl Hc) as (sx & Hsx & Hsxv).
  pose proof (eval_binop env Bvashr _ _ K _ _ Hsx Hpa) as Has.
  destruct (eval_mask_and env K _ _ _ l Has Hl) as (am & Ham & Hamv).
  assert (Hpos : ∀ L, (L ≤ K)%N → 0 ≤ bv_unsigned c < 2 ^ Z.of_N L → bv_unsigned c < bv_modulus K).
  { intros L HLK Hu. pose proof (bv_modulus_le_mono L K HLK). unfold bv_modulus in *. lia. }
  destruct k.
  - (* Left shift *)
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hneg Hrn Hsp) |].
    intros L Hl1 HLK Hu. cbn [kind_spec eval_cmpop]. rewrite signed_zero.
    destruct (Z.ltb_spec (bv_signed a) 0) as [Hlt | Hge].
    + rewrite bv_shiftr_unsigned, Hnav by lia.
      rewrite shiftr_clamp_u by (pose proof (Hpos L HLK Hu); lia).
      rewrite <- (Z.opp_involutive (bv_signed a)) at 2. rewrite Z.shiftl_opp_r.
      symmetry. apply bv_wrap_small. pose proof (shiftr_lt (bv_unsigned c) L (- bv_signed a) Hu ltac:(lia)).
      unfold bv_modulus. lia.
    + rewrite (Hspv L), Hpav by lia. apply wrap_shiftl_clamp'; lia.
  - (* Logical right shift *)
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hneg Hsn Hrp) |].
    intros L Hl1 HLK Hu. cbn [kind_spec eval_cmpop]. rewrite signed_zero.
    destruct (Z.ltb_spec (bv_signed a) 0) as [Hlt | Hge].
    + rewrite (Hsnv L), Hnav by lia. rewrite wrap_shiftl_clamp' by lia.
      rewrite <- (Z.opp_involutive (bv_signed a)) at 2. by rewrite Z.shiftr_opp_r.
    + rewrite bv_shiftr_unsigned, Hpav by lia.
      rewrite shiftr_clamp_u by (pose proof (Hpos L HLK Hu); lia).
      symmetry. apply bv_wrap_small. pose proof (shiftr_lt (bv_unsigned c) L (bv_signed a) Hu ltac:(lia)).
      unfold bv_modulus. lia.
  - (* Arithmetic right shift *)
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hneg Hsn Ham) |].
    intros L Hl1 HLK Hu. cbn [kind_spec eval_cmpop]. rewrite signed_zero.
    destruct (Z.ltb_spec (bv_signed a) 0) as [Hlt | Hge].
    + rewrite (Hsnv L), Hnav by lia. rewrite wrap_shiftl_clamp' by lia.
      rewrite <- (Z.opp_involutive (bv_signed a)) at 2. rewrite Z.shiftr_opp_r.
      rewrite !Z.shiftl_mul_pow2 by lia.
      rewrite <- (bv_wrap_mul_idemp_l L (signed_of L (bv_unsigned c))), wrap_signed_of by done. done.
    + rewrite Hamv by lia. cbn [SmtExp.eval_binop]. rewrite bv_ashiftr_unsigned, Hpav, (Hsxv L) by lia.
      rewrite Hl1. rewrite land_mask_wrap by done.
      destruct (decide (K = 0%N)) as [-> | HK].
      { assert (L = 0%N) as -> by lia. unfold bv_wrap. by rewrite bv_modulus_0, !Z.mod_1_r. }
      rewrite <- shiftr_clamp; [done | by apply signed_of_range | lia].
Qed.

(** ** Shifting by an integer *)

Section shift_int.
  Context (k : shift_kind) (g : bvn → Z → bvn).
  Context (Hg : ∀ x j, bvn_n (g x j) = bvn_n x ∧
                       bvn_unsigned (g x j) = bv_wrap (bvn_n x) (kind_spec k (bvn_n x) (bvn_unsigned x) j)).

  Definition gen_shift_int : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match int_width cfg ct2 with
        | Some m =>
            match ct1, rt with
            | CT_fbits a, CT_fbits n =>
                if N.eqb a n then ret (sh_body k a (lit (required_width a) (Z.of_N a)) e1 m e2)
                else ret (lit n 0)
            | _, _ =>
                match bits_max cfg ct1 with
                | Some K =>
                    let* v := view cfg ct1 K e1 in
                    project cfg K rt (Sbv_mk (Sbv_len v) (sh_body k K (Sbv_len v) (Sbv_contents v) m e2))
                | None => fail "gen_shift_int"
                end
            end
        | None => fail "gen_shift_int"
        end
    | _, _ => fail "gen_shift_int"
    end.

  Theorem gen_shift_int_correct p :
    p.(prim_args) = [ST_bits; ST_int] →
    p.(prim_ret) = ST_bits →
    (∀ x j v, p.(prim_sem) [V_bitvector x; V_int j] = Some v → v = V_bitvector (g x j)) →
    implements p gen_shift_int.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, Hrt.
    destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
    destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
    assert (Hgen :
      ∃ e cs, (let* v := view cfg ct1 K e1 in
               project cfg K rt (Sbv_mk (Sbv_len v) (sh_body k K (Sbv_len v) (Sbv_contents v) m e2))) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _).
      destruct (project_total cfg K rt (Sbv_mk (Sbv_len v) (sh_body k K (Sbv_len v) (Sbv_contents v) m e2)) Hrt)
        as (e & cs & Hp & Hpwf).
      exists e, cs. rewrite Hv, bind_Ok_nil, Hp. split; [done |]. split.
      - intros env Hs1 Hs2. apply Hpwf.
        destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
        destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (a & Ha).
        pose proof (eval_sbv_len env v K l c He1) as Hl.
        destruct (eval_sh_body k env K _ _ m e2 l c a Hl (eval_sbv_contents env v K l c He1) Ha) as (z & Hz & _).
        destruct (eval_sbv_mk env _ _ K _ l z Hz Hl eq_refl) as (l' & Hm' & _). by eapply has_sort_Sbv.
      - intros env a1 a2 r Ha1 Ha2 Hs Hv'.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
          as (v' & x & l & c & Hv1 & -> & He1 & Hl & Hc & Hx).
        rewrite Hv in Hv1. injection Hv1 as <-.
        destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & a & -> & Ha & Hsa & _).
        rewrite (Hsem _ _ _ Hs) in Hv' |- *.
        destruct (Hg x j) as (Hgn & Hgu).
        pose proof (eval_sbv_len env v K l c He1) as Hle.
        destruct (eval_sh_body k env K _ _ m e2 l c a Hle (eval_sbv_contents env v K l c He1) Ha) as (z & Hz & Hzv).
        destruct (eval_sbv_mk env _ _ K _ l z Hz Hle eq_refl) as (l' & Hm' & Hul').
        eapply project_ok; [done | done | exact Hp | exact Hm' | | | | done].
        + by rewrite Hul', Hl, Hgn.
        + rewrite (Hzv (bvn_n x)), Hgu, Hc, Hsa; [done | done | done |]. rewrite Hc. apply bvn_unsigned_bound.
        + by rewrite Hgn. }
    unfold gen_shift_int. rewrite Hm.
    destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
    all: destruct rt; try discriminate; try (rewrite HK; exact Hgen).
    destruct (N.eqb_spec n n0) as [<- | Hne].
    - assert (Hl : ∀ env, eval env (lit (required_width n) (Z.of_N n)) =
                     Some (Bv (required_width n) (Z_to_bv (required_width n) (Z.of_N n)))) by done.
      assert (Hul : bv_unsigned (Z_to_bv (required_width n) (Z.of_N n)) = Z.of_N n).
      { apply lit_unsigned, required_width_bound. done. }
      do 2 eexists. split; [reflexivity |]. split.
      + intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx).
        destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (a & Ha).
        destruct (eval_sh_body k env n _ _ m e2 _ x a (Hl env) Hx Ha) as (z & Hz & _). by eapply fbits_wf.
      + intros env a1 a2 r Ha1 Ha2 Hs Hv.
        destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
        destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & a & -> & Ha & Hsa & _).
        rewrite (Hsem _ _ _ Hs) in Hv |- *. destruct (Hg x j) as (Hgn & Hgu).
        destruct (eval_sh_body k env n _ _ m e2 _ x a (Hl env) Hx Ha) as (z & Hz & Hzv).
        eapply fbits_ok; [exact Hz | | done].
        rewrite (Hzv n), Hgu, Hsa; [done | done | done |]. apply (bv_unsigned_in_range n x).
    - do 2 eexists. split; [reflexivity |]. split; [intros env _ _; eapply fbits_wf; apply eval_lit_Z |].
      intros env a1 a2 r Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
      destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & a & -> & _).
      rewrite (Hsem _ _ _ Hs) in Hv. destruct (Hg x j) as (Hgn & _). simpl in Hv, Hgn. exfalso. lia.
  Qed.
End shift_int.

Definition gen_shiftl := gen_shift_int Shl.
Definition gen_shiftr := gen_shift_int Lshr.
Definition gen_arith_shiftr := gen_shift_int Ashr.

Ltac shift_spec_tac :=
  intros x j; split; [done |]; unfold bvn_unsigned; simpl; rewrite Z_to_bv_unsigned.

Theorem gen_shiftl_correct : implements shiftl_prim gen_shiftl.
Proof.
  apply (gen_shift_int_correct Shl PrimBits.shiftl); [shift_spec_tac; done | done | done |].
  intros x j v H. simpl in H. by injection H as <-.
Qed.

Theorem gen_shiftr_correct : implements shiftr_prim gen_shiftr.
Proof.
  apply (gen_shift_int_correct Lshr PrimBits.shiftr); [shift_spec_tac; done | done | done |].
  intros x j v H. simpl in H. by injection H as <-.
Qed.

Theorem gen_arith_shiftr_correct : implements arith_shiftr_prim gen_arith_shiftr.
Proof.
  apply (gen_shift_int_correct Ashr PrimBits.arith_shiftr); [| done | done |].
  - intros x j. split; [done |]. unfold PrimBits.arith_shiftr, bvn_unsigned. simpl.
    rewrite Z_to_bv_unsigned. f_equal. f_equal. apply signed_of_bvn.
  - intros x j v H. simpl in H. by injection H as <-.
Qed.

(** ** Shifting by the unsigned value of a bitvector *)

(** The unsigned value of [contents] (of width [Ky]) as a non-negative integer of width [Ky + 1]. *)
Definition uint_of (Ky : N) (c : exp) : exp := ZeroExtend (Ky + 1) 1 c.

Lemma eval_uint_of env Ky ce (c : bv Ky) :
  eval env ce = Some (Bv Ky c) →
  ∃ a : bv (Ky + 1), eval env (uint_of Ky ce) = Some (Bv _ a) ∧ bv_signed a = bv_unsigned c.
Proof.
  intros Hc. destruct (eval_zero_extend env ce (Ky + 1) 1 Ky c Hc) as (a & Ha & Hua); [lia |].
  exists a. split; [done |]. unfold bv_signed. rewrite Hua. apply bv_swrap_small.
  pose proof (bv_unsigned_in_range Ky c). rewrite bv_half_modulus_succ. lia.
Qed.

Section shift_bits.
  Context (k : shift_kind) (g : bvn → bvn → bvn).
  Context (Hg : ∀ x y, bvn_n (g x y) = bvn_n x ∧
    bvn_unsigned (g x y) = bv_wrap (bvn_n x) (kind_spec k (bvn_n x) (bvn_unsigned x) (bvn_unsigned y))).

  Definition gen_shift_bits : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match ct1, ct2, rt with
        | CT_fbits a, CT_fbits b, CT_fbits n =>
            if N.eqb a n then ret (sh_body k a (lit (required_width a) (Z.of_N a)) e1 (b + 1) (uint_of b e2))
            else ret (lit n 0)
        | _, _, _ =>
            match bits_max cfg ct1, bits_max cfg ct2 with
            | Some K, Some Ky =>
                let* v := view cfg ct1 K e1 in
                let* w := view cfg ct2 Ky e2 in
                project cfg K rt (Sbv_mk (Sbv_len v)
                  (sh_body k K (Sbv_len v) (Sbv_contents v) (Ky + 1) (uint_of Ky (Sbv_contents w))))
            | _, _ => fail "gen_shift_bits"
            end
        end
    | _, _ => fail "gen_shift_bits"
    end.

  Theorem gen_shift_bits_correct p :
    p.(prim_args) = [ST_bits; ST_bits] →
    p.(prim_ret) = ST_bits →
    (∀ x y v, p.(prim_sem) [V_bitvector x; V_bitvector y] = Some v → v = V_bitvector (g x y)) →
    implements p gen_shift_bits.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, H2, Hrt.
    destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
    destruct (is_bits_bits_max cfg ct2 H2) as (Ky & HKy).
    set (body := λ v w, Sbv_mk (Sbv_len v)
      (sh_body k K (Sbv_len v) (Sbv_contents v) (Ky + 1) (uint_of Ky (Sbv_contents w)))).
    assert (Hgen :
      ∃ e cs, (let* v := view cfg ct1 K e1 in let* w := view cfg ct2 Ky e2 in project cfg K rt (body v w)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _).
      destruct (view_total cfg ct2 Ky e2 H2) as (w & Hw & _).
      destruct (project_total cfg K rt (body v w) Hrt) as (e & cs & Hp & Hpwf).
      exists e, cs. rewrite Hv, bind_Ok_nil, Hw, bind_Ok_nil, Hp. split; [done |]. split.
      - intros env Hs1 Hs2. apply Hpwf.
        destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
        destruct (view_sort cfg env ct2 Ky e2 w H2 Hw Hs2) as (ly & cy & He2).
        destruct (eval_uint_of env Ky _ cy (eval_sbv_contents env w Ky ly cy He2)) as (a & Ha & _).
        pose proof (eval_sbv_len env v K l c He1) as Hl.
        destruct (eval_sh_body k env K _ _ _ _ l c a Hl (eval_sbv_contents env v K l c He1) Ha) as (z & Hz & _).
        destruct (eval_sbv_mk env _ _ K _ l z Hz Hl eq_refl) as (l' & Hm' & _). by eapply has_sort_Sbv.
      - intros env a1 a2 r Ha1 Ha2 Hs Hv'.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
          as (v' & x & l & c & Hv1 & -> & He1 & Hl & Hc & Hx).
        destruct (view_arg cfg env ct2 Ky e2 a2 Hcfg H2 ltac:(intros ? Hn; rewrite HKy in Hn; injection Hn as <-; lia) Ha2)
          as (w' & y & ly & cy & Hw1 & -> & He2 & Hly & Hcy & Hy).
        rewrite Hv in Hv1. injection Hv1 as <-. rewrite Hw in Hw1. injection Hw1 as <-.
        rewrite (Hsem _ _ _ Hs) in Hv' |- *.
        destruct (Hg x y) as (Hgn & Hgu).
        destruct (eval_uint_of env Ky _ cy (eval_sbv_contents env w Ky ly cy He2)) as (a & Ha & Hsa).
        pose proof (eval_sbv_len env v K l c He1) as Hle.
        destruct (eval_sh_body k env K _ _ _ _ l c a Hle (eval_sbv_contents env v K l c He1) Ha) as (z & Hz & Hzv).
        destruct (eval_sbv_mk env _ _ K _ l z Hz Hle eq_refl) as (l' & Hm' & Hul').
        eapply project_ok; [done | done | exact Hp | exact Hm' | | | | done].
        + by rewrite Hul', Hl, Hgn.
        + rewrite (Hzv (bvn_n x)), Hgu, Hc, Hsa, Hcy; [done | done | done |]. rewrite Hc. apply bvn_unsigned_bound.
        + by rewrite Hgn. }
    unfold gen_shift_bits.
    destruct ct1; try discriminate; try (rewrite HK, HKy; exact Hgen).
    all: destruct ct2; try discriminate; try (rewrite HK, HKy; exact Hgen).
    all: destruct rt; try discriminate; try (rewrite HK, HKy; exact Hgen).
    destruct (N.eqb_spec n n1) as [<- | Hne].
    - assert (Hl : ∀ env, eval env (lit (required_width n) (Z.of_N n)) =
                     Some (Bv (required_width n) (Z_to_bv (required_width n) (Z.of_N n)))) by done.
      assert (Hul : bv_unsigned (Z_to_bv (required_width n) (Z.of_N n)) = Z.of_N n).
      { apply lit_unsigned, required_width_bound. done. }
      do 2 eexists. split; [reflexivity |]. split.
      + intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx). destruct (has_sort_bv _ _ _ Hs2) as (y & Hy).
        destruct (eval_uint_of env n0 e2 y Hy) as (a & Ha & _).
        destruct (eval_sh_body k env n _ _ _ _ _ x a (Hl env) Hx Ha) as (z & Hz & _). by eapply fbits_wf.
      + intros env a1 a2 r Ha1 Ha2 Hs Hv.
        destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
        rewrite (Hsem _ _ _ Hs) in Hv |- *. destruct (Hg x y) as (Hgn & Hgu).
        destruct (eval_uint_of env n0 e2 y Hy) as (a & Ha & Hsa).
        destruct (eval_sh_body k env n _ _ _ _ _ x a (Hl env) Hx Ha) as (z & Hz & Hzv).
        eapply fbits_ok; [exact Hz | | done].
        rewrite (Hzv n), Hgu, Hsa; [done | done | done |]. apply (bv_unsigned_in_range n x).
    - do 2 eexists. split; [reflexivity |]. split; [intros env _ _; eapply fbits_wf; apply eval_lit_Z |].
      intros env a1 a2 r Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
      rewrite (Hsem _ _ _ Hs) in Hv. destruct (Hg x y) as (Hgn & _). simpl in Hv, Hgn. exfalso. lia.
  Qed.
End shift_bits.

Definition gen_shift_bits_left := gen_shift_bits Shl.
Definition gen_shift_bits_right := gen_shift_bits Lshr.

Theorem gen_shift_bits_left_correct : implements shift_bits_left_prim gen_shift_bits_left.
Proof.
  apply (gen_shift_bits_correct Shl PrimBits.shift_bits_left); [| done | done |].
  - intros x y. split; [done |]. unfold PrimBits.shift_bits_left, PrimBits.shiftl, bvn_unsigned. simpl.
    by rewrite Z_to_bv_unsigned.
  - intros x y v H. simpl in H. by injection H as <-.
Qed.

Theorem gen_shift_bits_right_correct : implements shift_bits_right_prim gen_shift_bits_right.
Proof.
  apply (gen_shift_bits_correct Lshr PrimBits.shift_bits_right); [| done | done |].
  - intros x y. split; [done |]. unfold PrimBits.shift_bits_right, PrimBits.shiftr, bvn_unsigned. simpl.
    by rewrite Z_to_bv_unsigned.
  - intros x y v H. simpl in H. by injection H as <-.
Qed.
