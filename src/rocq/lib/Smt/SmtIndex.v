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

(** * Verified SMT generation for indexing and updating bitvectors

[vector_access], [vector_subrange], [slice] and their [_inc] variants all
extract [n] bits starting at bit [start], where [start] and [n] are
linear functions of the length of the bitvector and the integer
arguments. They are computed as [(c >> max(start, 0)) & mask(n)] on the
contents. The index arithmetic is done exactly at a width [J] with
enough headroom. *)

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
From Sail Require Import Smt.SmtShift.

Open Scope Z_scope.
Open Scope gen_scope.

Lemma of_to_N z : Z.of_N (Z.to_N z) = Z.max 0 z.
Proof. destruct z; simpl; lia. Qed.

(** ** Linear index expressions *)

(** Linear expressions over the length [L] of the bitvector and up to two
    integer arguments. *)
Inductive lin :=
  | LLen
  | LArg1
  | LArg2
  | LConst (z : Z)
  | LAdd (a b : lin)
  | LSub (a b : lin).

Fixpoint lin_eval (e : lin) (L i j : Z) : Z :=
  match e with
  | LLen => L
  | LArg1 => i
  | LArg2 => j
  | LConst z => z
  | LAdd a b => lin_eval a L i j + lin_eval b L i j
  | LSub a b => lin_eval a L i j - lin_eval b L i j
  end.

(** The expression at width [J], given the length (of width [w]) and the
    integer arguments (of widths [m1] and [m2]). *)
Fixpoint lin_exp (e : lin) (J w : N) (le : exp) (m1 : N) (e1 : exp) (m2 : N) (e2 : exp) : exp :=
  match e with
  | LLen => ucast_int w J le
  | LArg1 => cast_int m1 J e1
  | LArg2 => cast_int m2 J e2
  | LConst z => lit J z
  | LAdd a b => Binop Bvadd (lin_exp a J w le m1 e1 m2 e2) (lin_exp b J w le m1 e1 m2 e2)
  | LSub a b => Binop Bvsub (lin_exp a J w le m1 e1 m2 e2) (lin_exp b J w le m1 e1 m2 e2)
  end.

(** Evaluated at width [J], the expression has its value modulo [2 ^ J]. *)
Lemma eval_lin_exp env e J w le m1 e1 m2 e2 (l : bv w) (x : bv m1) (y : bv m2) :
  eval env le = Some (Bv w l) →
  eval env e1 = Some (Bv m1 x) →
  eval env e2 = Some (Bv m2 y) →
  ∃ z : bv J, eval env (lin_exp e J w le m1 e1 m2 e2) = Some (Bv J z) ∧
    bv_unsigned z = bv_wrap J (lin_eval e (bv_unsigned l) (bv_signed x) (bv_signed y)).
Proof.
  intros Hl Hx Hy. induction e as [| | | z | a IHa b IHb | a IHa b IHb]; simpl.
  - destruct (eval_ucast_int env w J le l Hl) as (z & Hz & Hzv). eauto.
  - destruct (eval_cast_int env m1 J e1 x Hx) as (z & Hz & Hzv).
    exists z. split; [done |]. by rewrite <- bv_wrap_signed, Hzv, bv_wrap_swrap.
  - destruct (eval_cast_int env m2 J e2 y Hy) as (z & Hz & Hzv).
    exists z. split; [done |]. by rewrite <- bv_wrap_signed, Hzv, bv_wrap_swrap.
  - exists (Z_to_bv J z). split; [done |]. apply Z_to_bv_unsigned.
  - destruct IHa as (za & Ha & Hav), IHb as (zb & Hb & Hbv).
    eexists. split; [exact (eval_binop env Bvadd _ _ J _ _ Ha Hb) |].
    simpl. by rewrite bv_add_unsigned, Hav, Hbv, bv_wrap_add_idemp.
  - destruct IHa as (za & Ha & Hav), IHb as (zb & Hb & Hbv).
    eexists. split; [exact (eval_binop env Bvsub _ _ J _ _ Ha Hb) |].
    simpl. by rewrite bv_sub_unsigned, Hav, Hbv, bv_wrap_sub_idemp.
Qed.

(** If the value is in range, the signed value is exact. *)
Lemma lin_signed J (z : bv J) v : bv_unsigned z = bv_wrap J v → in_signed_range J v → bv_signed z = v.
Proof. intros Hz Hr. rewrite (bv_signed_of_wrap J z v Hz). by apply bv_swrap_small. Qed.

(** ** Extracting bits *)

(** [max(e, 0)] clamped to [K], at width [K], for [e] of width [m]. *)
Definition nonneg_amt (K m : N) (e : exp) : exp :=
  Ite (Cmp Bvslt e (lit m 0)) (lit K 0) (pos_amt K m e).

Lemma eval_nonneg_amt env K m e (s : bv m) :
  eval env e = Some (Bv m s) →
  ∃ z : bv K, eval env (nonneg_amt K m e) = Some (Bv K z) ∧
    bv_unsigned z = Z.min (Z.max 0 (bv_signed s)) (Z.of_N K).
Proof.
  intros He. destruct (eval_pos_amt env K m e s He) as (p & Hp & Hpv).
  pose proof (eval_cmp env Bvslt e (lit m 0) m s _ He (eval_lit_Z env m 0)) as Hc.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hc (eval_lit_Z env K 0) Hp) |].
  simpl. rewrite signed_zero. destruct (Z.ltb_spec (bv_signed s) 0).
  - rewrite unsigned_zero. lia.
  - rewrite Hpv by done. lia.
Qed.

(** The [n] bits of [c] (of width [K]) starting at [start]: both of width [J]. *)
Definition extract_contents (K J : N) (c es en : exp) : exp :=
  Binop Bvand (Binop Bvlshr c (nonneg_amt K J es)) (mask K (len_from_int J en K)).

Lemma eval_extract_contents env K J c es en (cv : bv K) (s n : bv J) :
  eval env c = Some (Bv K cv) →
  eval env es = Some (Bv J s) →
  eval env en = Some (Bv J n) →
  ∃ z : bv K, eval env (extract_contents K J c es en) = Some (Bv K z) ∧
    (0 ≤ bv_signed n ≤ Z.of_N K →
     bv_unsigned z = bv_wrap (Z.to_N (bv_signed n)) (Z.shiftr (bv_unsigned cv) (Z.max 0 (bv_signed s)))).
Proof.
  intros Hc Hs Hn.
  destruct (eval_nonneg_amt env K J es s Hs) as (a & Ha & Hav).
  pose proof (eval_binop env Bvlshr _ _ K _ _ Hc Ha) as Hsh.
  destruct (eval_len_from_int env J en n K Hn) as (l & Hl & Hlv).
  destruct (eval_mask_and env K _ _ _ l Hsh Hl) as (z & Hz & Hzv).
  exists z. split; [done |]. intros Hr.
  rewrite Hzv, Hlv by lia. cbn [SmtExp.eval_binop]. rewrite bv_shiftr_unsigned, Hav.
  rewrite shiftr_clamp_u by (pose proof (bv_unsigned_in_range K cv); lia).
  rewrite Z.land_ones by lia. unfold bv_wrap, bv_modulus. by rewrite Z2N.id by lia.
Qed.

(** *** Bounds on linear expressions *)

Fixpoint leaves (e : lin) : nat :=
  match e with
  | LAdd a b | LSub a b => leaves a + leaves b
  | _ => 1
  end.

Fixpoint small_consts (e : lin) : bool :=
  match e with
  | LConst z => Z.abs z <=? 1
  | LAdd a b | LSub a b => small_consts a && small_consts b
  | _ => true
  end.

Lemma lin_bound e L i j B :
  1 ≤ B → Z.abs L ≤ B → Z.abs i ≤ B → Z.abs j ≤ B → small_consts e = true →
  Z.abs (lin_eval e L i j) ≤ Z.of_nat (leaves e) * B.
Proof.
  intros HB HL Hi Hj. induction e; simpl; intros Hs; try lia.
  all: try (apply Z.leb_le in Hs; lia).
  all: apply andb_true_iff in Hs as [Ha Hb]; specialize (IHe1 Ha); specialize (IHe2 Hb);
    rewrite Nat2Z.inj_add; lia.
Qed.

(** The width for index arithmetic. *)
Definition idx_width (K m1 m2 : N) : N := (N.max (required_width K) (N.max m1 m2) + 2)%N.

Lemma idx_width_range K m1 m2 e L i j :
  0 ≤ L ≤ Z.of_N K →
  (m1 = 0%N ∨ in_signed_range m1 i) → (m2 = 0%N ∨ in_signed_range m2 j) →
  (m1 = 0%N → i = 0) → (m2 = 0%N → j = 0) →
  (leaves e ≤ 3)%nat → small_consts e = true →
  in_signed_range (idx_width K m1 m2) (lin_eval e L i j).
Proof.
  intros HL Hi Hj Hi0 Hj0 Hleaves Hsmall. set (J := idx_width K m1 m2).
  set (B := 2 ^ (Z.of_N J - 3)).
  assert (HJ : (3 ≤ J)%N) by (unfold J, idx_width, required_width; lia).
  assert (HB : 1 ≤ B) by (unfold B; pose proof (Z.pow_pos_nonneg 2 (Z.of_N J - 3)); lia).
  assert (Hpow : ∀ k, (k + 2 ≤ J)%N → 2 ^ (Z.of_N k - 1) ≤ B).
  { intros k Hk. destruct (decide (k = 0%N)) as [-> | Hk0]; [simpl; lia |].
    apply Z.pow_le_mono_r; lia. }
  assert (HLB : Z.abs L ≤ B).
  { assert (Z.of_N K < 2 ^ (Z.of_N (required_width K) - 1)).
    { unfold required_width. rewrite N2Z.inj_add. replace (Z.of_N (N.size K) + Z.of_N 1 - 1) with (Z.of_N (N.size K)) by lia.
      pose proof (N.size_gt K) as Hs. apply N2Z.inj_lt in Hs. by rewrite N2Z.inj_pow in Hs. }
    pose proof (Hpow (required_width K) ltac:(unfold J, idx_width; lia)). lia. }
  assert (HiB : Z.abs i ≤ B).
  { destruct Hi as [-> | (Hm & Hr)%in_signed_range_bound]; [rewrite Hi0 by done; lia |].
    rewrite bv_half_modulus_pow in Hr by done. pose proof (Hpow m1 ltac:(unfold J, idx_width; lia)). lia. }
  assert (HjB : Z.abs j ≤ B).
  { destruct Hj as [-> | (Hm & Hr)%in_signed_range_bound]; [rewrite Hj0 by done; lia |].
    rewrite bv_half_modulus_pow in Hr by done. pose proof (Hpow m2 ltac:(unfold J, idx_width; lia)). lia. }
  pose proof (lin_bound e L i j B HB HLB HiB HjB Hsmall) as Hb.
  unfold in_signed_range. rewrite bv_half_modulus_pow by lia.
  assert (2 ^ (Z.of_N J - 1) = 4 * B) as ->.
  { unfold B. replace (Z.of_N J - 1) with (2 + (Z.of_N J - 3)) by lia. rewrite Z.pow_add_r by lia. done. }
  apply inj_le in Hleaves. nia.
Qed.

(** An integer argument: its value, and whether its width is zero. *)
Lemma int_arg_range (m : N) (x : bv m) : (m = 0%N ∨ in_signed_range m (bv_signed x)) ∧ (m = 0%N → bv_signed x = 0).
Proof.
  destruct (decide (m = 0%N)) as [-> | Hm].
  - split; [by left | intros _; apply bv_signed_N_0].
  - split; [right; by apply in_signed_range_signed | done].
Qed.

(** ** Extracting a range of bits *)

Section extract2.
  Context (start len : lin) (g : bvn → Z → Z → bvn) (pre : bvn → Z → Z → bool).
  Context (Hsize : (leaves start ≤ 3)%nat ∧ (leaves len ≤ 3)%nat ∧ small_consts start = true ∧ small_consts len = true).
  Context (Hg : ∀ x i j, pre x i j = true →
    let L := Z.of_N x.(bvn_n) in
    0 ≤ lin_eval len L i j ∧
    bvn_n (g x i j) = Z.to_N (lin_eval len L i j) ∧
    bvn_unsigned (g x i j) =
      bv_wrap (Z.to_N (lin_eval len L i j)) (Z.shiftr (bvn_unsigned x) (Z.max 0 (lin_eval start L i j)))).

  Definition gen_extract2 : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2; ct3], [e1; e2; e3] =>
        match bits_max cfg ct1, int_width cfg ct2, int_width cfg ct3 with
        | Some kx, Some m1, Some m2 =>
            let K := N.max kx (rt_max cfg rt) in
            let J := idx_width K m1 m2 in
            let* v := view cfg ct1 K e1 in
            let es := lin_exp start J (required_width K) (Sbv_len v) m1 e2 m2 e3 in
            let en := lin_exp len J (required_width K) (Sbv_len v) m1 e2 m2 e3 in
            int_len_result cfg rt K J en (extract_contents K J (Sbv_contents v) es en)
        | _, _, _ => fail "gen_extract2"
        end
    | _, _ => fail "gen_extract2"
    end.

  Theorem gen_extract2_correct p :
    p.(prim_args) = [ST_bits; ST_int; ST_int] →
    p.(prim_ret) = ST_bits →
    (∀ x i j v, p.(prim_sem) [V_bitvector x; V_int i; V_int j] = Some v →
       pre x i j = true ∧ v = V_bitvector (g x i j)) →
    implements p gen_extract2.
  Proof.
    intros Hargs Hret Hsem. destruct Hsize as (Hls & Hll & Hss & Hsl).
    eapply implements3; [exact Hargs |].
    intros cfg ct1 ct2 ct3 rt e1 e2 e3 Hcfg H1 H2 H3 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, Hrt.
    destruct (is_bits_bits_max cfg ct1 H1) as (kx & Hkx).
    destruct (subtyp_int_width cfg ct2 H2) as (m1 & Hm1).
    destruct (subtyp_int_width cfg ct3 H3) as (m2 & Hm2).
    unfold gen_extract2. rewrite Hkx, Hm1, Hm2.
    set (K := N.max kx (rt_max cfg rt)). set (J := idx_width K m1 m2).
    destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _). rewrite Hv, bind_Ok_nil.
    set (es := lin_exp start J (required_width K) (Sbv_len v) m1 e2 m2 e3).
    set (en := lin_exp len J (required_width K) (Sbv_len v) m1 e2 m2 e3).
    destruct (int_len_result_total cfg rt K J en (extract_contents K J (Sbv_contents v) es en) Hrt)
      as (e & cs & Hg' & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1 Hs2 Hs3.
      destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
      destruct (int_has_sort cfg env ct2 m1 e2 Hm1 Hs2) as (x & Hx).
      destruct (int_has_sort cfg env ct3 m2 e3 Hm2 Hs3) as (y & Hy).
      pose proof (eval_sbv_len env v K l c He1) as Hl.
      destruct (eval_lin_exp env start J _ _ m1 e2 m2 e3 l x y Hl Hx Hy) as (s & Hs & _).
      destruct (eval_lin_exp env len J _ _ m1 e2 m2 e3 l x y Hl Hx Hy) as (n & Hn & _).
      destruct (eval_extract_contents env K J _ es en c s n (eval_sbv_contents env v K l c He1) Hs Hn)
        as (z & Hz & _).
      eapply Hwf; [exact Hn | by eexists].
    - intros env a1 a2 a3 r Ha1 Ha2 Ha3 Hs Hvr.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha1)
        as (v' & b & l & c & Hv1 & -> & He1 & Hlb & Hcb & Hb).
      rewrite Hv in Hv1. injection Hv1 as <-.
      destruct (int_arg cfg env ct2 m1 e2 a2 Hm1 Ha2) as (i & x & -> & Hx & Hsx & _).
      destruct (int_arg cfg env ct3 m2 e3 a3 Hm2 Ha3) as (j & y & -> & Hy & Hsy & _).
      destruct (Hsem _ _ _ _ Hs) as (Hpre & ->).
      destruct (Hg b i j Hpre) as (Hlen0 & Hgn & Hgu).
      pose proof (eval_sbv_len env v K l c He1) as Hl.
      destruct (eval_lin_exp env start J _ _ m1 e2 m2 e3 l x y Hl Hx Hy) as (s & Hs' & Hsv).
      destruct (eval_lin_exp env len J _ _ m1 e2 m2 e3 l x y Hl Hx Hy) as (n & Hn & Hnv).
      rewrite Hlb, Hsx, Hsy in Hsv, Hnv.
      destruct (int_arg_range m1 x) as (Hrx & Hx0). destruct (int_arg_range m2 y) as (Hry & Hy0).
      assert (HL : 0 ≤ Z.of_N (bvn_n b) ≤ Z.of_N K) by lia.
      assert (Hsn : bv_signed n = lin_eval len (Z.of_N (bvn_n b)) i j).
      { apply lin_signed; [done |]. subst i j. apply idx_width_range; auto. }
      assert (Hss' : bv_signed s = lin_eval start (Z.of_N (bvn_n b)) i j).
      { apply lin_signed; [done |]. subst i j. apply idx_width_range; auto. }
      destruct (eval_extract_contents env K J _ es en c s n (eval_sbv_contents env v K l c He1) Hs' Hn)
        as (z & Hz & Hzv).
      eapply int_len_result_ok; [done | done | | exact Hg' | exact Hn | | by eexists | | done].
      + intros k Hk. subst K. rewrite (rt_max_spec cfg rt k Hk). lia.
      + rewrite Hsn, Hgn. lia.
      + intros Hle. exists z. split; [done |].
        rewrite Hzv, Hgu, Hcb, Hss', Hsn; [done |]. rewrite Hgn in Hle. lia.
  Qed.
End extract2.

Ltac extract_spec_tac :=
  intros x i j Hpre; simpl;
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                       | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                       | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.

Definition gen_vector_subrange := gen_extract2 LArg2 (LAdd (LSub LArg1 LArg2) (LConst 1)).
Definition gen_vector_subrange_inc :=
  gen_extract2 (LSub (LSub LLen (LConst 1)) LArg2) (LAdd (LSub LArg2 LArg1) (LConst 1)).
Definition gen_slice := gen_extract2 LArg1 LArg2.
Definition gen_slice_inc := gen_extract2 (LSub (LSub LLen LArg2) LArg1) LArg2.

Lemma extract_unsigned (x : bvn) s l :
  bvn_unsigned (bv_to_bvn (bv_extract (Z.to_N s) (Z.to_N l) (bvn_val x))) =
    bv_wrap (Z.to_N l) (Z.shiftr (bvn_unsigned x) (Z.max 0 s)).
Proof. unfold bvn_unsigned. simpl. by rewrite bv_extract_unsigned, of_to_N. Qed.

Theorem gen_vector_subrange_correct : implements vector_subrange_prim gen_vector_subrange.
Proof.
  eapply (gen_extract2_correct _ _ (λ x n m, PrimBits.subrange x n m)
            (λ x hi lo, (0 <=? lo) && (lo <=? hi) && (hi <? PrimBits.width x))); [repeat split; cbn; lia || reflexivity | | done | done |].
  - extract_spec_tac. unfold PrimBits.subrange. split; [lia |]. split; [done |].
    apply extract_unsigned.
  - intros x i j v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_vector_subrange_inc_correct : implements vector_subrange_inc_prim gen_vector_subrange_inc.
Proof.
  eapply (gen_extract2_correct _ _ (λ x n m, PrimBits.subrange_inc x n m)
            (λ x lo hi, (0 <=? lo) && (lo <=? hi) && (hi <? PrimBits.width x))); [repeat split; cbn; lia || reflexivity | | done | done |].
  - extract_spec_tac. unfold PrimBits.subrange_inc, PrimBits.subrange, PrimBits.width in *.
    split; [lia |]. split; [simpl; f_equal; lia |].
    rewrite extract_unsigned.
    match goal with |- bv_wrap ?a ?b = bv_wrap ?c ?d =>
      replace a with c by (f_equal; lia); replace b with d by (repeat f_equal; try lia) end.
    reflexivity.
  - intros x i j v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_slice_correct : implements slice_prim gen_slice.
Proof.
  eapply (gen_extract2_correct _ _ (λ x n m, PrimBits.slice x n m) (λ x s n, 0 <=? n)); [repeat split; cbn; lia || reflexivity | | done | done |].
  - extract_spec_tac. unfold PrimBits.slice. split; [lia |]. split; [done |]. apply extract_unsigned.
  - intros x i j v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_slice_inc_correct : implements slice_inc_prim gen_slice_inc.
Proof.
  eapply (gen_extract2_correct _ _ (λ x n m, PrimBits.slice_inc x n m)
            (λ x s n, (0 <=? s) && (s <? PrimBits.width x) && (s + n <=? PrimBits.width x) && (0 <=? n)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - extract_spec_tac. unfold PrimBits.slice_inc, PrimBits.subrange, PrimBits.width in *.
    split; [lia |]. split; [simpl; f_equal; lia |].
    rewrite extract_unsigned.
    match goal with |- bv_wrap ?a ?b = bv_wrap ?c ?d =>
      replace a with c by (f_equal; lia); replace b with d by (repeat f_equal; try lia) end.
    reflexivity.
  - intros x i j v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Accessing a single bit *)

Section access.
  Context (idx : lin) (g : bvn → Z → bvn) (pre : bvn → Z → bool).
  Context (Hsize : (leaves idx ≤ 3)%nat ∧ small_consts idx = true).
  Context (Hg : ∀ x i, pre x i = true →
    bvn_n (g x i) = 1%N ∧
    bvn_unsigned (g x i) = bv_wrap 1 (Z.shiftr (bvn_unsigned x) (Z.max 0 (lin_eval idx (Z.of_N x.(bvn_n)) i i)))).

  Definition gen_access : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match bits_max cfg ct1, int_width cfg ct2 with
        | Some kx, Some m =>
            let K := N.max kx 1 in
            let J := idx_width K m m in
            let* v := view cfg ct1 K e1 in
            ret (Extract 0 0 K (Binop Bvlshr (Sbv_contents v)
                   (nonneg_amt K J (lin_exp idx J (required_width K) (Sbv_len v) m e2 m e2))))
        | _, _ => fail "gen_access"
        end
    | _, _ => fail "gen_access"
    end.

  Theorem gen_access_correct p :
    p.(prim_args) = [ST_bits; ST_int] →
    p.(prim_ret) = ST_bit →
    (∀ x i v, p.(prim_sem) [V_bitvector x; V_int i] = Some v → pre x i = true ∧ v = V_bitvector (g x i)) →
    implements p gen_access.
  Proof.
    intros Hargs Hret Hsem. destruct Hsize as (Hl3 & Hsm).
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    destruct rt; try contradiction. simpl in Hrt. subst n.
    apply subtyp_bits_is_bits in H1.
    destruct (is_bits_bits_max cfg ct1 H1) as (kx & Hkx).
    destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
    unfold gen_access. rewrite Hkx, Hm.
    set (K := N.max kx 1). set (J := idx_width K m m).
    destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _). rewrite Hv, bind_Ok_nil.
    set (ei := lin_exp idx J (required_width K) (Sbv_len v) m e2 m e2).
    (* The body evaluates to bit [max 0 idx] of the contents *)
    assert (Hbody : ∀ env l (c : bv K) (x : bv m),
      eval env v = Some (Sbv K l c) → eval env e2 = Some (Bv m x) →
      ∃ (s : bv J) (y : bv 1),
        eval env ei = Some (Bv J s) ∧
        eval env (Extract 0 0 K (Binop Bvlshr (Sbv_contents v) (nonneg_amt K J ei))) = Some (Bv 1 y) ∧
        bv_unsigned y = bv_wrap 1 (Z.shiftr (bv_unsigned c) (Z.max 0 (bv_signed s)))).
    { intros env l c x He1 Hx.
      pose proof (eval_sbv_len env v K l c He1) as Hl.
      destruct (eval_lin_exp env idx J _ _ m e2 m e2 l x x Hl Hx Hx) as (s & Hs & _).
      destruct (eval_nonneg_amt env K J ei s Hs) as (a & Ha & Hav).
      pose proof (eval_binop env Bvlshr _ _ K _ _ (eval_sbv_contents env v K l c He1) Ha) as Hsh.
      pose proof (eval_extract env _ 0 0 K _ Hsh ltac:(lia)) as Hex.
      exists s, (bv_extract 0 (0 - 0 + 1) (SmtExp.eval_binop Bvlshr c a)). split; [done |]. split; [exact Hex |].
      cbn [SmtExp.eval_binop]. rewrite bv_extract_unsigned, Z.shiftr_0_r, bv_shiftr_unsigned, Hav.
      rewrite shiftr_clamp_u by (pose proof (bv_unsigned_in_range K c); lia). done. }
    do 2 eexists. split; [reflexivity |]. split.
    - intros env Hs1 Hs2.
      destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
      destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (x & Hx).
      destruct (Hbody env l c x He1 Hx) as (s & y & _ & Hy & _). by eapply fbits_wf.
    - intros env a1 a2 r Ha1 Ha2 Hs Hvr.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha1)
        as (v' & b & l & c & Hv1 & -> & He1 & Hlb & Hcb & Hb).
      rewrite Hv in Hv1. injection Hv1 as <-.
      destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (i & x & -> & Hx & Hsx & _).
      destruct (Hsem _ _ _ Hs) as (Hpre & ->).
      destruct (Hg b i Hpre) as (Hgn & Hgu).
      destruct (Hbody env l c x He1 Hx) as (s & y & Hs' & Hy & Hyv).
      pose proof (eval_sbv_len env v K l c He1) as Hl.
      destruct (eval_lin_exp env idx J _ _ m e2 m e2 l x x Hl Hx Hx) as (s' & Hs'' & Hsv).
      fold ei in Hs''. rewrite Hs' in Hs''. assert (Bv J s = Bv J s') as Hbv%Bv_inj by congruence. subst s'.
      rewrite Hlb, Hsx in Hsv.
      destruct (int_arg_range m x) as (Hrx & Hx0).
      assert (Hss : bv_signed s = lin_eval idx (Z.of_N (bvn_n b)) i i).
      { apply lin_signed; [done |]. subst i. apply idx_width_range; auto; lia. }
      eapply fbits_ok; [exact Hy | | done].
      by rewrite Hyv, Hgu, Hcb, Hss.
  Qed.
End access.

Definition gen_vector_access := gen_access LArg1.
Definition gen_vector_access_inc := gen_access (LSub (LSub LLen (LConst 1)) LArg1).

Theorem gen_vector_access_correct : implements vector_access_prim gen_vector_access.
Proof.
  eapply (gen_access_correct _ PrimBits.access (λ x i, (0 <=? i) && (i <? PrimBits.width x)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i _. unfold PrimBits.access. split; [done |]. unfold bvn_unsigned. simpl.
    by rewrite bv_extract_unsigned, of_to_N.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_vector_access_inc_correct : implements vector_access_inc_prim gen_vector_access_inc.
Proof.
  eapply (gen_access_correct _ PrimBits.access_inc (λ x i, (0 <=? i) && (i <? PrimBits.width x)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i _. unfold PrimBits.access_inc, PrimBits.access, PrimBits.width. split; [done |].
    unfold bvn_unsigned. simpl. by rewrite bv_extract_unsigned, of_to_N.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Updating bits *)

Lemma testbit_wrap K z i : 0 ≤ i → Z.testbit (bv_wrap K z) i = (i <? Z.of_N K) && Z.testbit z i.
Proof.
  intros Hi. unfold bv_wrap, bv_modulus. destruct (Z.ltb_spec i (Z.of_N K)).
  - by rewrite Z.mod_pow2_bits_low by lia.
  - rewrite Z.mod_pow2_bits_high by lia. done.
Qed.

(** Computing the update at width [K] and masking to [L ≤ K] is the update at width [L]. *)
Lemma update_bits L K uc uy s w :
  (L ≤ K)%N → 0 ≤ w →
  Z.land (Z.lor (Z.land uc (bv_wrap K (Z.lnot (bv_wrap K (Z.shiftl (Z.ones w) s))))) (bv_wrap K (Z.shiftl uy s)))
         (Z.ones (Z.of_N L)) =
  bv_wrap L (Z.lor (Z.land uc (Z.lnot (Z.shiftl (Z.ones w) s))) (Z.shiftl uy s)).
Proof.
  intros HLK Hw. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, testbit_wrap by done.
  rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n (Z.of_N L)); simpl; [| by rewrite andb_false_r].
  rewrite andb_true_r, !Z.lor_spec, !Z.land_spec, !testbit_wrap, !Z.lnot_spec, !testbit_wrap by done.
  replace (n <? Z.of_N K) with true by (symmetry; apply Z.ltb_lt; lia). done.
Qed.

(** Write the contents [cy] (of length [ly]) into [cx] (of length [lx]) at bit [s]. *)
Definition upd_body (K J : N) (lx cx ly cy s : exp) : exp :=
  let amt := nonneg_amt K J s in
  Binop Bvand (Binop Bvor (Binop Bvand cx (Unop Bvnot (Binop Bvshl (mask K ly) amt))) (Binop Bvshl cy amt))
              (mask K lx).

Lemma eval_upd_body env K J lx cx ly cy s (llx lly : bv (required_width K)) (ux uy : bv K) (sv : bv J) :
  eval env lx = Some (Bv _ llx) → eval env cx = Some (Bv K ux) →
  eval env ly = Some (Bv _ lly) → eval env cy = Some (Bv K uy) →
  eval env s = Some (Bv J sv) →
  ∃ z : bv K, eval env (upd_body K J lx cx ly cy s) = Some (Bv K z) ∧
    (bv_unsigned llx ≤ Z.of_N K → bv_unsigned lly ≤ Z.of_N K → 0 ≤ bv_signed sv ≤ Z.of_N K →
     bv_unsigned z = bv_wrap (Z.to_N (bv_unsigned llx))
       (Z.lor (Z.land (bv_unsigned ux) (Z.lnot (Z.shiftl (Z.ones (bv_unsigned lly)) (bv_signed sv))))
              (Z.shiftl (bv_unsigned uy) (bv_signed sv)))).
Proof.
  intros Hlx Hcx Hly Hcy Hs. unfold upd_body.
  destruct (eval_nonneg_amt env K J s sv Hs) as (a & Ha & Hav).
  destruct (eval_mask env K ly lly Hly) as (my & Hmy & Hmyv).
  pose proof (eval_binop env Bvshl _ _ K _ _ Hmy Ha) as Hsh1.
  pose proof (eval_unop env Bvnot _ K _ Hsh1) as Hnot.
  pose proof (eval_binop env Bvand _ _ K _ _ Hcx Hnot) as Hand.
  pose proof (eval_binop env Bvshl _ _ K _ _ Hcy Ha) as Hsh2.
  pose proof (eval_binop env Bvor _ _ K _ _ Hand Hsh2) as Hor.
  destruct (eval_mask_and env K _ _ _ llx Hor Hlx) as (z & Hz & Hzv).
  exists z. split; [exact Hz |]. intros Hlxk Hlyk Hsk.
  rewrite Hzv by done. cbn [SmtExp.eval_binop SmtExp.eval_unop].
  rewrite bv_or_unsigned, bv_and_unsigned, bv_not_unsigned, !bv_shiftl_unsigned, Hmyv, Hav by done.
  replace (Z.min (Z.max 0 (bv_signed sv)) (Z.of_N K)) with (bv_signed sv) by lia.
  pose proof (bv_unsigned_in_range _ llx).
  rewrite <- (Z2N.id (bv_unsigned llx)) at 1 by lia.
  apply update_bits; [lia | apply bv_unsigned_in_range].
Qed.

Lemma update_subrange_spec (x y : bvn) n m :
  Z.of_N y.(bvn_n) = n - m + 1 →
  bvn_n (PrimBits.update_subrange x n m y) = bvn_n x ∧
  bvn_unsigned (PrimBits.update_subrange x n m y) =
    bv_wrap (bvn_n x) (Z.lor (Z.land (bvn_unsigned x) (Z.lnot (Z.shiftl (Z.ones (Z.of_N y.(bvn_n))) m)))
                             (Z.shiftl (bvn_unsigned y) m)).
Proof.
  intros Hw. split; [done |]. unfold PrimBits.update_subrange, PrimBits.uint, bvn_unsigned. simpl.
  rewrite Z_to_bv_unsigned. rewrite Z.shiftl_1_l, <- Z.ones_equiv, <- Hw.
  rewrite Z.land_ones by lia. rewrite Z.mod_small; [done |].
  apply bv_unsigned_in_range.
Qed.

(** Arguments of an update: the bitvector, two integers and the bitvector to write. *)
Section update.
  Context (low : lin) (g : bvn → Z → Z → bvn → bvn) (pre : bvn → Z → Z → bvn → bool).
  Context (Hsize : (leaves low ≤ 3)%nat ∧ small_consts low = true).
  Context (Hg : ∀ x i j y, pre x i j y = true →
    let L := Z.of_N x.(bvn_n) in
    let s := lin_eval low L i j in
    0 ≤ s ≤ L ∧
    bvn_n (g x i j y) = bvn_n x ∧
    bvn_unsigned (g x i j y) = bv_wrap (bvn_n x)
      (Z.lor (Z.land (bvn_unsigned x) (Z.lnot (Z.shiftl (Z.ones (Z.of_N y.(bvn_n))) s))) (Z.shiftl (bvn_unsigned y) s))).

  Definition update_core (cfg : config) (rt : ctyp) (ct1 ct4 : ctyp) (m1 m2 : N) (e1 e2 e3 e4 : exp) : gen exp :=
    match bits_max cfg ct1, bits_max cfg ct4 with
    | Some kx, Some ky =>
        let K := N.max kx (N.max ky (rt_max cfg rt)) in
        let J := idx_width K m1 m2 in
        let* vx := view cfg ct1 K e1 in
        let* vy := view cfg ct4 K e4 in
        let se := lin_exp low J (required_width K) (Sbv_len vx) m1 e2 m2 e3 in
        project cfg K rt (Sbv_mk (Sbv_len vx)
          (upd_body K J (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy) (Sbv_contents vy) se))
    | _, _ => fail "update_core"
    end.

  Lemma update_core_ok cfg ct1 ct2 ct3 ct4 rt m1 m2 e1 e2 e3 e4 :
    config_wf cfg →
    is_bits ct1 = true → is_bits ct4 = true → is_bits rt = true →
    int_width cfg ct2 = Some m1 → int_width cfg ct3 = Some m2 →
    ∃ e cs, update_core cfg rt ct1 ct4 m1 m2 e1 e2 e3 e4 = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              has_sort env e3 (ctyp_sort cfg ct3) → has_sort env e4 (ctyp_sort cfg ct4) →
              result_wf cfg env rt e cs) ∧
      (∀ env x i j y,
         arg_ok cfg env ct1 e1 (V_bitvector x) → arg_ok cfg env ct2 e2 (V_int i) →
         arg_ok cfg env ct3 e3 (V_int j) → arg_ok cfg env ct4 e4 (V_bitvector y) →
         pre x i j y = true → valid rt (V_bitvector (g x i j y)) →
         result_ok cfg env rt e cs (V_bitvector (g x i j y))).
  Proof.
    intros Hcfg H1 H4 Hrt Hm1 Hm2. destruct Hsize as (Hl3 & Hsm).
    destruct (is_bits_bits_max cfg ct1 H1) as (kx & Hkx).
    destruct (is_bits_bits_max cfg ct4 H4) as (ky & Hky).
    unfold update_core. rewrite Hkx, Hky.
    set (K := N.max kx (N.max ky (rt_max cfg rt))). set (J := idx_width K m1 m2).
    destruct (view_total cfg ct1 K e1 H1) as (vx & Hvx & _).
    destruct (view_total cfg ct4 K e4 H4) as (vy & Hvy & _).
    rewrite Hvx, bind_Ok_nil, Hvy, bind_Ok_nil.
    set (se := lin_exp low J (required_width K) (Sbv_len vx) m1 e2 m2 e3).
    set (body := Sbv_mk (Sbv_len vx) (upd_body K J (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy) (Sbv_contents vy) se)).
    destruct (project_total cfg K rt body Hrt) as (e & cs & Hp & Hpwf).
    exists e, cs. split; [done |].
    assert (Hb : ∀ env lx (cx : bv K) ly (cy : bv K) (a : bv m1) (b : bv m2),
      eval env vx = Some (Sbv K lx cx) → eval env vy = Some (Sbv K ly cy) →
      eval env e2 = Some (Bv m1 a) → eval env e3 = Some (Bv m2 b) →
      ∃ (sv : bv J) l' z, eval env se = Some (Bv J sv) ∧ eval env body = Some (Sbv K l' z) ∧
        bv_unsigned l' = bv_unsigned lx ∧
        bv_unsigned sv = bv_wrap J (lin_eval low (bv_unsigned lx) (bv_signed a) (bv_signed b)) ∧
        (bv_unsigned lx ≤ Z.of_N K → bv_unsigned ly ≤ Z.of_N K → 0 ≤ bv_signed sv ≤ Z.of_N K →
         bv_unsigned z = bv_wrap (Z.to_N (bv_unsigned lx))
           (Z.lor (Z.land (bv_unsigned cx) (Z.lnot (Z.shiftl (Z.ones (bv_unsigned ly)) (bv_signed sv))))
                  (Z.shiftl (bv_unsigned cy) (bv_signed sv))))).
    { intros env lx cx ly cy a b Hx Hy Ha Hb.
      pose proof (eval_sbv_len env vx K lx cx Hx) as Hlx.
      pose proof (eval_sbv_len env vy K ly cy Hy) as Hly.
      destruct (eval_lin_exp env low J _ _ m1 e2 m2 e3 lx a b Hlx Ha Hb) as (sv & Hs & Hsv).
      destruct (eval_upd_body env K J _ _ _ _ se lx ly cx cy sv Hlx (eval_sbv_contents env vx K lx cx Hx)
                  Hly (eval_sbv_contents env vy K ly cy Hy) Hs) as (z & Hz & Hzv).
      destruct (eval_sbv_mk env _ _ K _ lx z Hz Hlx eq_refl) as (l' & Hm & Hul').
      exists sv, l', z. done. }
    split.
    - intros env Hs1 Hs2 Hs3 Hs4. apply Hpwf.
      destruct (view_sort cfg env ct1 K e1 vx H1 Hvx Hs1) as (lx & cx & Hx).
      destruct (view_sort cfg env ct4 K e4 vy H4 Hvy Hs4) as (ly & cy & Hy).
      destruct (int_has_sort cfg env ct2 m1 e2 Hm1 Hs2) as (a & Ha).
      destruct (int_has_sort cfg env ct3 m2 e3 Hm2 Hs3) as (b & Hb').
      destruct (Hb env lx cx ly cy a b Hx Hy Ha Hb') as (sv & l' & z & _ & Hm & _). by eexists.
    - intros env x i j y Ha1 Ha2 Ha3 Ha4 Hpre Hv.
      destruct (view_arg cfg env ct1 K e1 _ Hcfg H1 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha1)
        as (vx' & x' & lx & cx & Hvx' & [= <-] & Hx & Hlx & Hcx & HxK).
      destruct (view_arg cfg env ct4 K e4 _ Hcfg H4 ltac:(intros ? Hn; rewrite Hky in Hn; injection Hn as <-; lia) Ha4)
        as (vy' & y' & ly & cy & Hvy' & [= <-] & Hy & Hly & Hcy & HyK).
      rewrite Hvx in Hvx'. injection Hvx' as <-. rewrite Hvy in Hvy'. injection Hvy' as <-.
      destruct (int_arg cfg env ct2 m1 e2 _ Hm1 Ha2) as (? & a & [= <-] & Ha & Hsa & _).
      destruct (int_arg cfg env ct3 m2 e3 _ Hm2 Ha3) as (? & b & [= <-] & Hb' & Hsb & _).
      destruct (Hg x i j y Hpre) as (Hs0 & Hgn & Hgu).
      destruct (Hb env lx cx ly cy a b Hx Hy Ha Hb') as (sv & l' & z & Hs & Hm & Hul' & Hsv & Hzv).
      rewrite Hlx, Hsa, Hsb in Hsv.
      destruct (int_arg_range m1 a) as (Hra & Ha0). destruct (int_arg_range m2 b) as (Hrb & Hb0).
      assert (Hss : bv_signed sv = lin_eval low (Z.of_N (bvn_n x)) i j).
      { apply lin_signed; [done |]. subst i j. apply idx_width_range; auto. lia. }
      eapply project_ok; [done | done | exact Hp | exact Hm | | | | done].
      + by rewrite Hul', Hlx, Hgn.
      + rewrite Hzv, Hgu, Hlx, Hly, Hcx, Hcy, Hss, N2Z.id by lia. done.
      + rewrite Hgn. lia.
  Qed.
End update.

(** [vector_update_subrange] and its [_inc] variant: four arguments. *)
Definition gen_update_subrange_gen (low : lin) : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2; ct3; ct4], [e1; e2; e3; e4] =>
      match int_width cfg ct2, int_width cfg ct3 with
      | Some m1, Some m2 => update_core low cfg rt ct1 ct4 m1 m2 e1 e2 e3 e4
      | _, _ => fail "gen_update_subrange"
      end
  | _, _ => fail "gen_update_subrange"
  end.

Theorem gen_update_subrange_gen_correct (low : lin) g pre p :
  (leaves low ≤ 3)%nat ∧ small_consts low = true →
  (∀ x i j y, pre x i j y = true →
    let L := Z.of_N x.(bvn_n) in
    let s := lin_eval low L i j in
    0 ≤ s ≤ L ∧ bvn_n (g x i j y) = bvn_n x ∧
    bvn_unsigned (g x i j y) = bv_wrap (bvn_n x)
      (Z.lor (Z.land (bvn_unsigned x) (Z.lnot (Z.shiftl (Z.ones (Z.of_N y.(bvn_n))) s))) (Z.shiftl (bvn_unsigned y) s))) →
  p.(prim_args) = [ST_bits; ST_int; ST_int; ST_bits] →
  p.(prim_ret) = ST_bits →
  (∀ x i j y v, p.(prim_sem) [V_bitvector x; V_int i; V_int j; V_bitvector y] = Some v →
     pre x i j y = true ∧ v = V_bitvector (g x i j y)) →
  implements p (gen_update_subrange_gen low).
Proof.
  intros Hsize Hg Hargs Hret Hsem.
  eapply implements4; [exact Hargs |].
  intros cfg ct1 ct2 ct3 ct4 rt e1 e2 e3 e4 Hcfg H1 H2 H3 H4 Hrt. rewrite Hret in Hrt.
  apply subtyp_bits_is_bits in H1, H4, Hrt.
  destruct (subtyp_int_width cfg ct2 H2) as (m1 & Hm1).
  destruct (subtyp_int_width cfg ct3 H3) as (m2 & Hm2).
  unfold gen_update_subrange_gen. rewrite Hm1, Hm2.
  destruct (update_core_ok low g pre Hsize Hg cfg ct1 ct2 ct3 ct4 rt m1 m2 e1 e2 e3 e4 Hcfg H1 H4 Hrt Hm1 Hm2)
    as (e & cs & Hc & Hwf & Hok).
  exists e, cs. split; [done |]. split; [done |].
  intros env a1 a2 a3 a4 v Ha1 Ha2 Ha3 Ha4 Hs Hv.
  assert (∃ x, a1 = V_bitvector x) as [x ->].
  { destruct Ha1 as (? & _ & [[Hval _] _]). destruct ct1, a1; simpl in *; try discriminate; try contradiction; eauto. }
  assert (∃ y, a4 = V_bitvector y) as [y ->].
  { destruct Ha4 as (? & _ & [[Hval _] _]). destruct ct4, a4; simpl in *; try discriminate; try contradiction; eauto. }
  destruct (int_arg cfg env ct2 m1 e2 a2 Hm1 Ha2) as (i & ? & -> & _).
  destruct (int_arg cfg env ct3 m2 e3 a3 Hm2 Ha3) as (j & ? & -> & _).
  destruct (Hsem _ _ _ _ _ Hs) as (Hpre & ->). by apply Hok.
Qed.

(** [vector_update] and its [_inc] variant: the bit is the third argument. *)
Definition gen_update_bit_gen (low : lin) : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2; ct3], [e1; e2; e3] =>
      match int_width cfg ct2 with
      | Some m => update_core low cfg rt ct1 ct3 m m e1 e2 e2 e3
      | None => fail "gen_update_bit"
      end
  | _, _ => fail "gen_update_bit"
  end.

Theorem gen_update_bit_gen_correct (low : lin) g pre p :
  (leaves low ≤ 3)%nat ∧ small_consts low = true →
  (∀ x i y, pre x i y = true →
    let L := Z.of_N x.(bvn_n) in
    let s := lin_eval low L i i in
    0 ≤ s ≤ L ∧ bvn_n (g x i y) = bvn_n x ∧
    bvn_unsigned (g x i y) = bv_wrap (bvn_n x)
      (Z.lor (Z.land (bvn_unsigned x) (Z.lnot (Z.shiftl (Z.ones (Z.of_N y.(bvn_n))) s))) (Z.shiftl (bvn_unsigned y) s))) →
  p.(prim_args) = [ST_bits; ST_int; ST_bit] →
  p.(prim_ret) = ST_bits →
  (∀ x i y v, p.(prim_sem) [V_bitvector x; V_int i; V_bitvector y] = Some v →
     pre x i y = true ∧ v = V_bitvector (g x i y)) →
  implements p (gen_update_bit_gen low).
Proof.
  intros Hsize Hg Hargs Hret Hsem.
  eapply implements3; [exact Hargs |].
  intros cfg ct1 ct2 ct3 rt e1 e2 e3 Hcfg H1 H2 H3 Hrt. rewrite Hret in Hrt.
  apply subtyp_bits_is_bits in H1, Hrt.
  assert (H3' : is_bits ct3 = true) by (destruct ct3; simpl in *; done).
  destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
  unfold gen_update_bit_gen. rewrite Hm.
  destruct (update_core_ok low (λ x i _ y, g x i y) (λ x i j y, (i =? j) && pre x i y) Hsize
              ltac:(intros x i j y Hp; apply andb_true_iff in Hp as [->%Z.eqb_eq Hp]; by apply Hg)
              cfg ct1 ct2 ct2 ct3 rt m m e1 e2 e2 e3 Hcfg H1 H3' Hrt Hm Hm)
    as (e & cs & Hc & Hwf & Hok).
  exists e, cs. split; [done |]. split.
  - intros env Hs1 Hs2 Hs3. by apply Hwf.
  - intros env a1 a2 a3 v Ha1 Ha2 Ha3 Hs Hv.
    assert (∃ x, a1 = V_bitvector x) as [x ->].
    { destruct Ha1 as (? & _ & [[Hval _] _]). destruct ct1, a1; simpl in *; try discriminate; try contradiction; eauto. }
    assert (∃ y, a3 = V_bitvector y) as [y ->].
    { destruct Ha3 as (? & _ & [[Hval _] _]). destruct ct3, a3; simpl in *; try discriminate; try contradiction; eauto. }
    destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (i & ? & -> & _).
    destruct (Hsem _ _ _ _ Hs) as (Hpre & ->).
    apply (Hok env x i i y); [done | done | done | done | | done].
    by rewrite Z.eqb_refl.
Qed.

Definition low_inc (a : lin) : lin := LSub (LSub LLen (LConst 1)) a.

Definition gen_vector_update_subrange := gen_update_subrange_gen LArg2.
Definition gen_vector_update_subrange_inc := gen_update_subrange_gen (low_inc LArg2).
Definition gen_vector_update := gen_update_bit_gen LArg1.
Definition gen_vector_update_inc := gen_update_bit_gen (low_inc LArg1).

Theorem gen_vector_update_subrange_correct : implements vector_update_subrange_prim gen_vector_update_subrange.
Proof.
  eapply (gen_update_subrange_gen_correct LArg2 PrimBits.update_subrange
            (λ x hi lo y, (0 <=? lo) && (lo <=? hi) && (hi <? PrimBits.width x) && (PrimBits.width y =? hi - lo + 1)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i j y Hpre. simpl.
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
    repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                         | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                         | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
    unfold PrimBits.width in *.
    destruct (update_subrange_spec x y i j ltac:(lia)) as (Hn & Hu).
    split; [lia |]. split; [done | done].
  - intros x i j y v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_vector_update_subrange_inc_correct :
  implements vector_update_subrange_inc_prim gen_vector_update_subrange_inc.
Proof.
  eapply (gen_update_subrange_gen_correct (low_inc LArg2) PrimBits.update_subrange_inc
            (λ x lo hi y, (0 <=? lo) && (lo <=? hi) && (hi <? PrimBits.width x) && (PrimBits.width y =? hi - lo + 1)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i j y Hpre. simpl.
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
    repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                         | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                         | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
    unfold PrimBits.update_subrange_inc, PrimBits.width in *.
    destruct (update_subrange_spec x y (Z.of_N (bvn_n x) - 1 - i) (Z.of_N (bvn_n x) - 1 - j) ltac:(lia)) as (Hn & Hu).
    split; [lia |]. split; [done | done].
  - intros x i j y v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_vector_update_correct : implements vector_update_prim gen_vector_update.
Proof.
  eapply (gen_update_bit_gen_correct LArg1 PrimBits.set_slice (λ x i y, (0 <=? i) && (i <? PrimBits.width x)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i y Hpre. simpl. apply andb_true_iff in Hpre as [H1%Z.leb_le H2%Z.ltb_lt].
    unfold PrimBits.set_slice, PrimBits.width in *.
    destruct (update_subrange_spec x y (i + Z.of_N (bvn_n y) - 1) i ltac:(lia)) as (Hn & Hu).
    split; [lia |]. split; [done | done].
  - intros x i y v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Theorem gen_vector_update_inc_correct : implements vector_update_inc_prim gen_vector_update_inc.
Proof.
  eapply (gen_update_bit_gen_correct (low_inc LArg1) PrimBits.update_inc (λ x i y, (0 <=? i) && (i <? PrimBits.width x)));
    [repeat split; cbn; lia || reflexivity | | done | done |].
  - intros x i y Hpre. simpl. apply andb_true_iff in Hpre as [H1%Z.leb_le H2%Z.ltb_lt].
    unfold PrimBits.update_inc, PrimBits.set_slice, PrimBits.width in *.
    destruct (update_subrange_spec x y (Z.of_N (bvn_n x) - 1 - i + Z.of_N (bvn_n y) - 1) (Z.of_N (bvn_n x) - 1 - i)
                ltac:(lia)) as (Hn & Hu).
    split; [lia |]. split; [done | done].
  - intros x i y v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Replication *)

(** [rep_val L u k] is [k] copies of the [L]-bit value [u]. *)
Fixpoint rep_val (L : N) (u : Z) (k : nat) : Z :=
  match k with
  | O => 0
  | S k => rep_val L u k * 2 ^ Z.of_N L + u
  end.

(** Shifting left and or-ing in a smaller value is addition. *)
Lemma lor_shift_add a u L : 0 ≤ u < 2 ^ L → 0 ≤ L → Z.lor (a * 2 ^ L) u = a * 2 ^ L + u.
Proof.
  intros Hu HL. rewrite <- Z.add_nocarry_lor; [done |].
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  rewrite <- Z.shiftl_mul_pow2 by done.
  destruct (Z.lt_ge_cases n L).
  - by rewrite Z.shiftl_spec_low.
  - destruct (Z.eq_dec u 0) as [-> | Hu0]; [by rewrite Z.bits_0, andb_false_r |].
    rewrite (Z.bits_above_log2 u n); [by rewrite andb_false_r | lia |].
    apply Z.log2_lt_pow2; [lia |]. assert (2 ^ L ≤ 2 ^ n) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma rep_val_succ_r L u k : rep_val L u (S k) = u * 2 ^ (Z.of_nat k * Z.of_N L) + rep_val L u k.
Proof.
  induction k as [| k IH]; [cbn [rep_val]; rewrite Z.mul_0_l, Z.pow_0_r; lia |].
  change (rep_val L u (S (S k))) with (rep_val L u (S k) * 2 ^ Z.of_N L + u).
  rewrite IH at 1. cbn [rep_val].
  rewrite Nat2Z.inj_succ, Z.mul_succ_l, Z.pow_add_r by lia. ring.
Qed.

Lemma replicate_aux_spec k (x acc : bvn) :
  bvn_n (PrimBits.replicate_bits_aux k x acc) = (bvn_n acc + N.of_nat k * bvn_n x)%N ∧
  bvn_unsigned (PrimBits.replicate_bits_aux k x acc) =
    bvn_unsigned acc * 2 ^ (Z.of_nat k * Z.of_N (bvn_n x)) + rep_val (bvn_n x) (bvn_unsigned x) k.
Proof.
  revert acc. induction k as [| k IH]; intros acc; simpl.
  - split; [lia |]. rewrite Z.mul_0_l, Z.pow_0_r. lia.
  - destruct (IH (PrimBits.append acc x)) as (Hn & Hu). split.
    + rewrite Hn. unfold PrimBits.append. simpl. lia.
    + rewrite Hu, append_unsigned, Z.shiftl_mul_pow2 by lia.
      rewrite lor_shift_add by (apply bvn_unsigned_bound || lia).
      pose proof (rep_val_succ_r (bvn_n x) (bvn_unsigned x) k) as Hr. cbn [rep_val] in Hr. rewrite Hr.
      rewrite Nat2Z.inj_succ, Z.mul_succ_l, Z.pow_add_r by lia. ring.
Qed.

Lemma rep_val_bound L u k : 0 ≤ u < 2 ^ Z.of_N L → 0 ≤ rep_val L u k < 2 ^ (Z.of_nat k * Z.of_N L).
Proof.
  intros Hu. induction k as [| k IH]; [simpl; lia |].
  rewrite rep_val_succ_r, Nat2Z.inj_succ, Z.mul_succ_l, Z.pow_add_r by lia.
  assert (0 < 2 ^ (Z.of_nat k * Z.of_N L)) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Lemma rep_val_add L u n d : rep_val L u (n + d) = rep_val L u d * 2 ^ (Z.of_nat n * Z.of_N L) + rep_val L u n.
Proof.
  induction d as [| d IH]; [rewrite Nat.add_0_r; simpl; lia |].
  rewrite Nat.add_succ_r, !rep_val_succ_r, IH.
  rewrite Nat2Z.inj_add, Z.mul_add_distr_r, Z.pow_add_r by lia. ring.
Qed.

(** Unroll [acc := (acc << amt) + c], [R] times, at width [K]. *)
Fixpoint rep_loop (R : nat) (K : N) (amt c : exp) : exp :=
  match R with
  | O => lit K 0
  | S R => Binop Bvadd (Binop Bvshl (rep_loop R K amt c) amt) c
  end.

Lemma eval_rep_loop env R K amt c (a cv : bv K) L :
  eval env amt = Some (Bv K a) →
  eval env c = Some (Bv K cv) →
  ∃ z : bv K, eval env (rep_loop R K amt c) = Some (Bv K z) ∧
    (bv_unsigned a = Z.of_N L → bv_unsigned z = bv_wrap K (rep_val L (bv_unsigned cv) R)).
Proof.
  intros Ha Hc. induction R as [| R IH]; simpl.
  - exists (Z_to_bv K 0). split; [done |]. intros _. by rewrite unsigned_zero, bv_wrap_0.
  - destruct IH as (z & Hz & Hzv).
    pose proof (eval_binop env Bvshl _ _ K _ _ Hz Ha) as Hsh.
    eexists. split; [exact (eval_binop env Bvadd _ _ K _ _ Hsh Hc) |].
    intros Hua. cbn [SmtExp.eval_binop]. rewrite bv_add_unsigned, bv_shiftl_unsigned, Hzv, Hua by done.
    rewrite Z.shiftl_mul_pow2 by lia.
    rewrite bv_wrap_add_idemp_l.
    rewrite <- (bv_wrap_add_idemp_l K (bv_wrap K _ * _)), bv_wrap_mul_idemp_l, bv_wrap_add_idemp_l. done.
Qed.

Definition rep_width (K m : N) : N := (required_width K + m + 1)%N.

Definition gen_replicate_bits : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] =>
      match bits_max cfg ct1, int_width cfg ct2 with
      | Some kx, Some m =>
          let K := N.max kx (rt_max cfg rt) in
          let J := rep_width K m in
          let* v := view cfg ct1 K e1 in
          let amt := ucast_int (required_width K) K (Sbv_len v) in
          let elen := Binop Bvmul (ucast_int (required_width K) J (Sbv_len v)) (cast_int m J e2) in
          int_len_result cfg rt K J elen
            (Binop Bvand (rep_loop (N.to_nat K) K amt (Sbv_contents v)) (mask K (len_from_int J elen K)))
      | _, _ => fail "gen_replicate_bits"
      end
  | _, _ => fail "gen_replicate_bits"
  end.

Theorem gen_replicate_bits_correct : implements replicate_bits_prim gen_replicate_bits.
Proof.
  eapply implements2; [reflexivity |].
  intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in H1, Hrt.
  destruct (is_bits_bits_max cfg ct1 H1) as (kx & Hkx).
  destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
  unfold gen_replicate_bits. rewrite Hkx, Hm.
  set (K := N.max kx (rt_max cfg rt)). set (J := rep_width K m).
  destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _). rewrite Hv, bind_Ok_nil.
  set (amt := ucast_int (required_width K) K (Sbv_len v)).
  set (elen := Binop Bvmul (ucast_int (required_width K) J (Sbv_len v)) (cast_int m J e2)).
  set (body := Binop Bvand (rep_loop (N.to_nat K) K amt (Sbv_contents v)) (mask K (len_from_int J elen K))).
  destruct (int_len_result_total cfg rt K J elen body Hrt) as (e & cs & Hg & Hwf).
  (* Evaluating the pieces *)
  assert (Hev : ∀ env l (c : bv K) (x : bv m),
    eval env v = Some (Sbv K l c) → eval env e2 = Some (Bv m x) →
    ∃ (ln : bv J) (z : bv K), eval env elen = Some (Bv J ln) ∧ eval env body = Some (Bv K z) ∧
      bv_unsigned ln = bv_wrap J (bv_unsigned l * bv_signed x) ∧
      (bv_unsigned l ≤ Z.of_N K → 0 ≤ bv_signed ln ≤ Z.of_N K → bv_signed ln = bv_unsigned l * bv_signed x →
       bv_unsigned z = bv_wrap (Z.to_N (bv_unsigned l * bv_signed x))
                         (rep_val (Z.to_N (bv_unsigned l)) (bv_unsigned c) (N.to_nat K)))).
  { intros env l c x He1 Hx.
    pose proof (eval_sbv_len env v K l c He1) as Hl.
    destruct (eval_ucast_int env _ K _ l Hl) as (a & Ha & Hua).
    destruct (eval_ucast_int env _ J _ l Hl) as (lj & Hlj & Hulj).
    destruct (eval_cast_int env m J e2 x Hx) as (xj & Hxj & Hsxj).
    pose proof (eval_binop env Bvmul _ _ J _ _ Hlj Hxj) as Hln.
    destruct (eval_rep_loop env (N.to_nat K) K amt (Sbv_contents v) a c (Z.to_N (bv_unsigned l)) Ha
                (eval_sbv_contents env v K l c He1)) as (r & Hr & Hrv).
    destruct (eval_len_from_int env J elen _ K Hln) as (lfi & Hlfi & Hulfi).
    destruct (eval_mask_and env K _ _ _ lfi Hr Hlfi) as (z & Hz & Hzv).
    exists (SmtExp.eval_binop Bvmul lj xj), z. split; [exact Hln |]. split; [exact Hz |]. split.
    { cbn [SmtExp.eval_binop]. rewrite bv_mul_unsigned, Hulj.
      rewrite <- (bv_wrap_signed J xj), Hsxj, bv_wrap_swrap. by rewrite bv_wrap_mul_idemp. }
    intros HlK Hr0 Hsl.
    pose proof (bv_unsigned_in_range _ l) as Hlr.
    rewrite Hzv, Hulfi, Hsl by lia.
    rewrite Hrv; [| rewrite Hua, bv_wrap_small, Z2N.id by (pose proof (pow2_K_gt K); lia); lia].
    rewrite Z.land_ones by lia.
    rewrite <- (bv_wrap_wrap (Z.to_N (bv_unsigned l * bv_signed x)) K) by lia.
    unfold bv_wrap at 2. unfold bv_modulus. rewrite Z2N.id by lia. reflexivity. }
  exists e, cs. split; [done |]. split.
  - intros env Hs1 Hs2.
    destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
    destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (x & Hx).
    destruct (Hev env l c x He1 Hx) as (ln & z & Hln & Hz & _).
    eapply Hwf; [exact Hln | by eexists].
  - intros env a1 a2 r Ha1 Ha2 Hs Hvr.
    destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha1)
      as (v' & b & l & c & Hv1 & -> & He1 & Hlb & Hcb & Hb).
    rewrite Hv in Hv1. injection Hv1 as <-.
    destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (n & x & -> & Hx & Hsx & _).
    simpl in Hs. unfold when in Hs. destruct (Z.leb_spec 0 n) as [Hn0 | Hn0]; [| discriminate].
    injection Hs as <-.
    unfold PrimBits.replicate_bits, PrimBits.zeros in *. change (Z.to_N 0) with 0%N in *.
    destruct (replicate_aux_spec (Z.to_nat n) b (bv_0 0)) as (Hgn & Hgu).
    simpl in Hgn, Hgu.
    assert (H0 : bvn_unsigned (bv_0 0) = 0) by (unfold bvn_unsigned; simpl; apply (bv_0_unsigned (n := 0))).
    rewrite H0 in Hgu.
    destruct (Hev env l c x He1 Hx) as (ln & z & Hln & Hz & Hlnv & Hzv).
    rewrite Hlb, Hsx in Hlnv, Hzv.
    set (L := Z.of_N (bvn_n b)) in *.
    (* The length is exact *)
    assert (Hrange : in_signed_range J (L * n)).
    { destruct (int_arg_range m x) as (Hrx & Hx0).
      unfold in_signed_range, J, rep_width. rewrite bv_half_modulus_pow by lia.
      assert (HLb : L < 2 ^ (Z.of_N (required_width K) - 1)).
      { unfold required_width. rewrite N2Z.inj_add.
        replace (Z.of_N (N.size K) + Z.of_N 1 - 1) with (Z.of_N (N.size K)) by lia.
        pose proof (N.size_gt K) as Hs. apply N2Z.inj_lt in Hs. rewrite N2Z.inj_pow in Hs. lia. }
      assert (Hnb : n ≤ 2 ^ Z.of_N m).
      { destruct Hrx as [-> | (Hm0 & Hr)%in_signed_range_bound].
        - rewrite <- Hsx, Hx0 by done. simpl. lia.
        - rewrite <- Hsx. rewrite bv_half_modulus_pow in Hr by done.
          pose proof (Z.pow_le_mono_r 2 (Z.of_N m - 1) (Z.of_N m) ltac:(lia) ltac:(lia)). lia. }
      replace (Z.of_N (required_width K + m + 1) - 1) with ((Z.of_N (required_width K) - 1) + (Z.of_N m + 1)) by lia.
      rewrite Z.pow_add_r by (unfold required_width; lia).
      assert (2 ^ Z.of_N m ≤ 2 ^ (Z.of_N m + 1)) by (apply Z.pow_le_mono_r; lia).
      assert (0 < 2 ^ (Z.of_N (required_width K) - 1)) by (apply Z.pow_pos_nonneg; unfold required_width; lia).
      nia. }
    assert (Hsln : bv_signed ln = L * n) by (apply lin_signed; [| done]; rewrite Hlnv; f_equal; lia).
    assert (HgnZ : Z.of_N (bvn_n (PrimBits.replicate_bits_aux (Z.to_nat n) b (bv_0 0))) = L * n).
    { rewrite Hgn. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z, Z2Nat.id by lia. subst L. lia. }
    eapply int_len_result_ok; [done | done | | exact Hg | exact Hln | | by eexists | | done].
    + intros k Hk. subst K. rewrite (rt_max_spec cfg rt k Hk). lia.
    + by rewrite Hsln, HgnZ.
    + intros Hle. exists z. split; [done |].
      apply N2Z.inj_le in Hle. rewrite HgnZ in Hle. rewrite Hzv by lia.
      rewrite Hgu, Z.mul_0_l, Z.add_0_l, Hcb.
      replace (Z.to_N L) with (bvn_n b) by (subst L; by rewrite N2Z.id).
      pose proof (bvn_unsigned_bound b) as Hub.
      destruct (decide (L = 0)) as [HL0 | HL0].
      { assert (Hb0 : bvn_n b = 0%N) by (subst L; lia).
        assert (bvn_unsigned b = 0) as Hu0 by (rewrite Hb0, bv_modulus_0 in Hub; lia).
        rewrite Hu0. assert (∀ k, rep_val (bvn_n b) 0 k = 0) as Hr0.
        { intros k. induction k as [| k IH]; [done |]. cbn [rep_val]. rewrite IH. lia. }
        rewrite !Hr0. apply bv_wrap_0. }
      (* At least [n] copies are made, and the extra ones are masked off *)
      assert (Hnk : (Z.to_nat n ≤ N.to_nat K)%nat) by nia.
      replace (N.to_nat K) with (Z.to_nat n + (N.to_nat K - Z.to_nat n))%nat by lia.
      rewrite rep_val_add.
      pose proof (rep_val_bound (bvn_n b) (bvn_unsigned b) (Z.to_nat n) Hub) as Hrb.
      replace (Z.of_nat (Z.to_nat n) * Z.of_N (bvn_n b)) with (L * n) in * by (rewrite Z2Nat.id by lia; subst L; lia).
      unfold bv_wrap, bv_modulus. rewrite Z2N.id by lia.
      rewrite Z.add_comm, Z.mod_add by (apply Z.pow_nonzero; lia).
      apply Z.mod_small. lia.
Qed.
