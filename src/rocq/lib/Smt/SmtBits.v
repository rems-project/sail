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

(** * Verified SMT generation for bitvector primitives

Each primitive has a single generator that handles every lowering of its
types. When all the types are fixed-width, it uses the SMT operation
directly. Otherwise each argument is converted with [view] into a
variable-width bitvector [Sbv K len contents] for a [K] large enough to
hold every argument, the result is computed on the contents at width
[K] and masked to its length, and converted into the return type with
[project].

Operations are described by an integer function [F] on unsigned values,
so that [bv_unsigned (op x y) = bv_wrap n (F (bv_unsigned x) (bv_unsigned y))]
at every width [n]. Computing at width [K] and masking to [len ≤ K] gives
[bv_wrap len (F ...)], which is the value of the operation at width [len]. *)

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

Open Scope Z_scope.
Open Scope gen_scope.

(** ** Arithmetic *)

Lemma bv_wrap_wrap l K z : (l ≤ K)%N → bv_wrap l (bv_wrap K z) = bv_wrap l z.
Proof.
  intros Hle. unfold bv_wrap, bv_modulus. apply Z.mod_mod_divide.
  exists (2 ^ (Z.of_N K - Z.of_N l)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma land_mask_wrap l K z : (l ≤ K)%N → Z.land (bv_wrap K z) (Z.ones (Z.of_N l)) = bv_wrap l z.
Proof. intros Hle. rewrite Z.land_ones by lia. fold (bv_modulus l). exact (bv_wrap_wrap l K z Hle). Qed.

Lemma eval_mask_and env K e (z : bv K) le (l : bv (required_width K)) :
  eval env e = Some (Bv K z) →
  eval env le = Some (Bv _ l) →
  ∃ r : bv K, eval env (Binop Bvand e (mask K le)) = Some (Bv K r) ∧
    (bv_unsigned l ≤ Z.of_N K → bv_unsigned r = Z.land (bv_unsigned z) (Z.ones (bv_unsigned l))).
Proof.
  intros He Hl. destruct (eval_mask env K le l Hl) as (m & Hm & Hmv).
  eexists. split; [exact (eval_binop env Bvand _ _ K _ _ He Hm) |].
  intros Hle. simpl. by rewrite bv_and_unsigned, Hmv.
Qed.

(** ** Arguments and results *)

Lemma fbits_value cfg env n e v :
  arg_ok cfg env (CT_fbits n) e v → ∃ x : bv n, eval env e = Some (Bv n x) ∧ v = V_bitvector x.
Proof. apply fbits_arg. Qed.

Lemma fbits_ok cfg env n e (y : bv n) b :
  eval env e = Some (Bv n y) →
  bv_unsigned y = bvn_unsigned b →
  b.(bvn_n) = n →
  result_ok cfg env (CT_fbits n) e [] (V_bitvector b).
Proof.
  intros He Hy Hn. apply result_ok_no_checks; [| simpl; done].
  intros _. by eapply fbits_result.
Qed.

Lemma fbits_wf cfg env n e (y : bv n) : eval env e = Some (Bv n y) → result_wf cfg env (CT_fbits n) e [].
Proof. intros He. split; [by eexists | constructor]. Qed.

Lemma bits_has_sort cfg env ct e :
  is_bits ct = true →
  has_sort env e (ctyp_sort cfg ct) →
  (∃ n (x : bv n), ct = CT_fbits n ∧ eval env e = Some (Bv n x)) ∨
  (∃ w l (x : bv w), var_width cfg ct = Some w ∧ eval env e = Some (Sbv w l x)).
Proof.
  intros Hb Hs. destruct ct; try discriminate; simpl in Hs.
  - right. destruct (has_sort_sbv _ _ _ Hs) as (l & x & Hx). eauto 10.
  - right. destruct (has_sort_sbv _ _ _ Hs) as (l & x & Hx). eauto 10.
  - left. destruct (has_sort_bv _ _ _ Hs) as (x & Hx). eauto.
Qed.

(** Viewing an argument at a large enough width. *)
Lemma view_arg cfg env ct K e v :
  config_wf cfg →
  is_bits ct = true →
  (∀ n, bits_max cfg ct = Some n → (n ≤ K)%N) →
  arg_ok cfg env ct e v →
  ∃ e' b l (c : bv K), view cfg ct K e = Ok (e', []) ∧ v = V_bitvector b ∧
    eval env e' = Some (Sbv K l c) ∧
    bv_unsigned l = Z.of_N b.(bvn_n) ∧ bv_unsigned c = bvn_unsigned b ∧ (b.(bvn_n) ≤ K)%N.
Proof.
  intros Hcfg Hb HK Ha.
  destruct (is_bits_bits_max cfg ct Hb) as (n & Hn).
  destruct (view_total cfg ct K e Hb) as (e' & Hv & _).
  assert (∃ b, v = V_bitvector b) as [b ->].
  { destruct Ha as (s & _ & [[Hval _] _]). destruct ct, v; simpl in *; try discriminate; try contradiction; eauto. }
  destruct (view_ok cfg env ct n K e e' b Hcfg Hn (HK n Hn) Hv Ha) as (l & c & He' & Hl & Hc & Hle).
  exists e', b, l, c. done.
Qed.

Lemma view_sort cfg env ct K e e' :
  is_bits ct = true →
  view cfg ct K e = Ok (e', []) →
  has_sort env e (ctyp_sort cfg ct) →
  ∃ l (c : bv K), eval env e' = Some (Sbv K l c).
Proof.
  intros Hb Hv Hs. destruct (view_total cfg ct K e Hb) as (e'' & Hv' & Hwf).
  rewrite Hv in Hv'. injection Hv' as <-.
  by apply has_sort_sbv, Hwf.
Qed.

Lemma subtyp_bits_is_bits ct : subtyp ct ST_bits → is_bits ct = true.
Proof. destruct ct; simpl; done. Qed.

Lemma lift2_Some (f : ∀ n, bv n → bv n → bv n) x y r :
  PrimBits.lift2 f x y = Some r →
  ∃ y' : bv x.(bvn_n), y.(bvn_n) = x.(bvn_n) ∧ bv_unsigned y' = bvn_unsigned y ∧
    r = bv_to_bvn (f _ x.(bvn_val) y').
Proof.
  destruct x as [n x], y as [m y]. unfold PrimBits.lift2. simpl.
  unfold bvn_to_bv. simpl. destruct (decide (m = n)) as [-> | Hne]; [| discriminate].
  simpl. intros [= <-]. by exists y.
Qed.

(** ** Binary operations on bitvectors of the same width *)

Section bits2.
  Context (f : ∀ n, bv n → bv n → bv n) (op : binop) (F : Z → Z → Z).
  Context (Hf : ∀ n (x y : bv n), bv_unsigned (f n x y) = bv_wrap n (F (bv_unsigned x) (bv_unsigned y))).
  Context (Hop : ∀ n (x y : bv n), bv_unsigned (SmtExp.eval_binop op x y) = bv_wrap n (F (bv_unsigned x) (bv_unsigned y))).

  Definition bits2_body (K : N) (v1 v2 : exp) : exp :=
    Sbv_mk (Sbv_len v1) (Binop Bvand (Binop op (Sbv_contents v1) (Sbv_contents v2)) (mask K (Sbv_len v1))).

  Definition gen_bits2 : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match ct1, ct2, rt with
        | CT_fbits n1, CT_fbits n2, CT_fbits n3 =>
            if N.eqb n1 n3 && N.eqb n2 n3 then ret (Binop op e1 e2) else ret (lit n3 0)
        | _, _, _ =>
            match bits_max cfg ct1, bits_max cfg ct2 with
            | Some k1, Some k2 =>
                let K := N.max k1 k2 in
                let* v1 := view cfg ct1 K e1 in
                let* v2 := view cfg ct2 K e2 in
                project cfg K rt (bits2_body K v1 v2)
            | _, _ => fail "gen_bits2"
            end
        end
    | _, _ => fail "gen_bits2"
    end.

  Lemma eval_bits2_body env K v1 v2 l1 l2 (c1 c2 : bv K) :
    eval env v1 = Some (Sbv K l1 c1) →
    eval env v2 = Some (Sbv K l2 c2) →
    ∃ l r, eval env (bits2_body K v1 v2) = Some (Sbv K l r) ∧
      bv_unsigned l = bv_unsigned l1 ∧
      (bv_unsigned l1 ≤ Z.of_N K →
       bv_unsigned r = bv_wrap (Z.to_N (bv_unsigned l1)) (F (bv_unsigned c1) (bv_unsigned c2))).
  Proof.
    intros H1 H2.
    pose proof (eval_sbv_len env v1 K l1 c1 H1) as Hl1.
    pose proof (eval_binop env op _ _ K _ _ (eval_sbv_contents env v1 K l1 c1 H1)
                  (eval_sbv_contents env v2 K l2 c2 H2)) as Hop'.
    destruct (eval_mask_and env K _ _ _ l1 Hop' Hl1) as (r & Hr & Hrv).
    destruct (eval_sbv_mk env _ _ K _ l1 r Hr Hl1 eq_refl) as (l & Hl & Hul).
    exists l, r. split; [done |]. split; [done |].
    intros Hle. rewrite (Hrv Hle), Hop.
    pose proof (bv_unsigned_in_range _ l1).
    rewrite <- (Z2N.id (bv_unsigned l1)) at 1 by lia.
    apply land_mask_wrap. lia.
  Qed.

  Theorem gen_bits2_correct p g :
    p.(prim_args) = [ST_bits; ST_bits] →
    p.(prim_ret) = ST_bits →
    (∀ x y v, p.(prim_sem) [V_bitvector x; V_bitvector y] = Some v →
       ∃ r, g x y = Some r ∧ v = V_bitvector r) →
    (∀ x y r, g x y = Some r → PrimBits.lift2 f x y = Some r) →
    implements p gen_bits2.
  Proof.
    intros Hargs Hret Hsem Hg.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, H2, Hrt.
    destruct (is_bits_bits_max cfg ct1 H1) as (k1 & Hk1).
    destruct (is_bits_bits_max cfg ct2 H2) as (k2 & Hk2).
    set (K := N.max k1 k2).
    (* The general path *)
    assert (Hgen :
      ∃ e cs, (let* v1 := view cfg ct1 K e1 in let* v2 := view cfg ct2 K e2 in
               project cfg K rt (bits2_body K v1 v2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
      destruct (view_total cfg ct2 K e2 H2) as (v2 & Hv2 & _).
      destruct (project_total cfg K rt (bits2_body K v1 v2) Hrt) as (e & cs & Hp & Hpwf).
      exists e, cs. rewrite Hv1. simpl. rewrite Hv2. simpl. rewrite Hp. simpl. split; [done |]. split.
      - intros env Hs1 Hs2. apply Hpwf.
        destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
        destruct (view_sort cfg env ct2 K e2 v2 H2 Hv2 Hs2) as (l2 & c2 & He2).
        destruct (eval_bits2_body env K v1 v2 l1 l2 c1 c2 He1 He2) as (l & r & Hr & _). by eexists.
      - intros env a1 a2 v Ha1 Ha2 Hs Hv.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hk1 in Hn; injection Hn as <-; lia) Ha1)
          as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
        destruct (view_arg cfg env ct2 K e2 a2 Hcfg H2 ltac:(intros ? Hn; rewrite Hk2 in Hn; injection Hn as <-; lia) Ha2)
          as (v2' & y & l2 & c2 & Hv2' & -> & He2 & Hl2 & Hc2 & Hy).
        rewrite Hv1 in Hv1'. injection Hv1' as <-. rewrite Hv2 in Hv2'. injection Hv2' as <-.
        destruct (Hsem _ _ _ Hs) as (r & Hr & ->).
        destruct (lift2_Some f x y r (Hg _ _ _ Hr)) as (y' & Hyn & Huy & ->).
        destruct (eval_bits2_body env K v1 v2 l1 l2 c1 c2 He1 He2) as (l & z & Hz & Hul & Hzv).
        eapply project_ok; [done | done | exact Hp | exact Hz | | | | done].
        + simpl. by rewrite Hul.
        + rewrite Hzv by lia. rewrite Hl1, N2Z.id, Hc1, Hc2.
          transitivity (bv_unsigned (f _ (bvn_val x) y')); [| done]. by rewrite Hf, Huy.
        + simpl. done. }
    unfold gen_bits2.
    destruct ct1; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
    all: destruct ct2; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
    all: destruct rt; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
    (* All fixed-width *)
    destruct (N.eqb_spec n n1) as [<- | Hne1]; destruct (N.eqb_spec n0 n) as [<- | Hne2]; simpl.
    { do 2 eexists. split; [reflexivity |]. split.
      + intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx). destruct (has_sort_bv _ _ _ Hs2) as (y & Hy).
        eapply fbits_wf. exact (eval_binop env op e1 e2 _ x y Hx Hy).
      + intros env a1 a2 v Ha1 Ha2 Hs Hv.
        destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
        destruct (Hsem _ _ _ Hs) as (r & Hr & ->).
        destruct (lift2_Some f x y r (Hg _ _ _ Hr)) as (y' & _ & Huy & ->).
        eapply fbits_ok; [exact (eval_binop env op e1 e2 _ x y Hx Hy) | | done].
        transitivity (bv_unsigned (f _ x y')); [| done]. rewrite Hop, Hf. do 2 f_equal. symmetry. exact Huy. }
    (* Mismatched widths: impossible for valid values, but still well-sorted *)
    all: do 2 eexists; (split; [reflexivity |]); split;
      [intros env _ _; eapply fbits_wf; apply eval_lit_Z |].
    all: intros env a1 a2 v Ha1 Ha2 Hs Hv;
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->); destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->);
      destruct (Hsem _ _ _ Hs) as (r & Hr & ->);
      destruct (lift2_Some f x y r (Hg _ _ _ Hr)) as (y' & Hyn & _ & ->);
      simpl in Hyn, Hv; lia.
  Qed.
End bits2.

(** ** Unary operations *)

Section bits1.
  Context (f : ∀ n, bv n → bv n) (op : unop) (F : Z → Z).
  Context (Hf : ∀ n (x : bv n), bv_unsigned (f n x) = bv_wrap n (F (bv_unsigned x))).
  Context (Hop : ∀ n (x : bv n), bv_unsigned (SmtExp.eval_unop op x) = bv_wrap n (F (bv_unsigned x))).

  Definition bits1_body (K : N) (v1 : exp) : exp :=
    Sbv_mk (Sbv_len v1) (Binop Bvand (Unop op (Sbv_contents v1)) (mask K (Sbv_len v1))).

  Definition gen_bits1 : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1], [e1] =>
        match ct1, rt with
        | CT_fbits n1, CT_fbits n3 => if N.eqb n1 n3 then ret (Unop op e1) else ret (lit n3 0)
        | _, _ =>
            match bits_max cfg ct1 with
            | Some K =>
                let* v1 := view cfg ct1 K e1 in
                project cfg K rt (bits1_body K v1)
            | None => fail "gen_bits1"
            end
        end
    | _, _ => fail "gen_bits1"
    end.

  Lemma eval_bits1_body env K v1 l1 (c1 : bv K) :
    eval env v1 = Some (Sbv K l1 c1) →
    ∃ l r, eval env (bits1_body K v1) = Some (Sbv K l r) ∧
      bv_unsigned l = bv_unsigned l1 ∧
      (bv_unsigned l1 ≤ Z.of_N K → bv_unsigned r = bv_wrap (Z.to_N (bv_unsigned l1)) (F (bv_unsigned c1))).
  Proof.
    intros H1.
    pose proof (eval_sbv_len env v1 K l1 c1 H1) as Hl1.
    pose proof (eval_unop env op _ K _ (eval_sbv_contents env v1 K l1 c1 H1)) as Hop'.
    destruct (eval_mask_and env K _ _ _ l1 Hop' Hl1) as (r & Hr & Hrv).
    destruct (eval_sbv_mk env _ _ K _ l1 r Hr Hl1 eq_refl) as (l & Hl & Hul).
    exists l, r. split; [done |]. split; [done |].
    intros Hle. rewrite (Hrv Hle), Hop.
    pose proof (bv_unsigned_in_range _ l1).
    rewrite <- (Z2N.id (bv_unsigned l1)) at 1 by lia.
    apply land_mask_wrap. lia.
  Qed.

  Theorem gen_bits1_correct p :
    p.(prim_args) = [ST_bits] →
    p.(prim_ret) = ST_bits →
    (∀ x v, p.(prim_sem) [V_bitvector x] = Some v → v = V_bitvector (f _ x.(bvn_val))) →
    implements p gen_bits1.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements1; [exact Hargs |].
    intros cfg ct1 rt e1 Hcfg H1 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, Hrt.
    destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
    assert (Hgen :
      ∃ e cs, (let* v1 := view cfg ct1 K e1 in project cfg K rt (bits1_body K v1)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
        (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → p.(prim_sem) [v1] = Some v → valid rt v →
           result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
      destruct (project_total cfg K rt (bits1_body K v1) Hrt) as (e & cs & Hp & Hpwf).
      exists e, cs. rewrite Hv1. simpl. rewrite Hp. simpl. split; [done |]. split.
      - intros env Hs1. apply Hpwf.
        destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
        destruct (eval_bits1_body env K v1 l1 c1 He1) as (l & r & Hr & _). by eexists.
      - intros env a1 v Ha1 Hs Hv.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
          as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
        rewrite Hv1 in Hv1'. injection Hv1' as <-.
        rewrite (Hsem _ _ Hs) in Hv |- *.
        destruct (eval_bits1_body env K v1 l1 c1 He1) as (l & z & Hz & Hul & Hzv).
        eapply project_ok; [done | done | exact Hp | exact Hz | | | | done].
        + simpl. by rewrite Hul.
        + rewrite Hzv by lia. rewrite Hl1, N2Z.id, Hc1.
          transitivity (bv_unsigned (f _ (bvn_val x))); [| done]. by rewrite Hf.
        + simpl. done. }
    unfold gen_bits1.
    destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
    all: destruct rt; try discriminate; try (rewrite HK; exact Hgen).
    destruct (N.eqb_spec n n0) as [<- | Hne].
    - do 2 eexists. split; [reflexivity |]. split.
      + intros env Hs1. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx).
        eapply fbits_wf. exact (eval_unop env op e1 _ x Hx).
      + intros env a1 v Ha1 Hs Hv.
        destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
        rewrite (Hsem _ _ Hs).
        eapply fbits_ok; [exact (eval_unop env op e1 _ x Hx) | | done].
        transitivity (bv_unsigned (f _ x)); [| done]. by rewrite Hop, Hf.
    - do 2 eexists. split; [reflexivity |]. split; [intros env _; eapply fbits_wf; apply eval_lit_Z |].
      intros env a1 v Ha1 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
      rewrite (Hsem _ _ Hs) in Hv. simpl in Hv. lia.
  Qed.
End bits1.

(** ** Instances *)

Lemma wrap_unsigned_eq n (x : bv n) z : bv_unsigned x = z → bv_unsigned x = bv_wrap n z.
Proof. intros <-. by rewrite bv_wrap_bv_unsigned. Qed.

Lemma Hf_and n (x y : bv n) : bv_unsigned (bv_and x y) = bv_wrap n (Z.land (bv_unsigned x) (bv_unsigned y)).
Proof. apply wrap_unsigned_eq, bv_and_unsigned. Qed.
Lemma Hf_or n (x y : bv n) : bv_unsigned (bv_or x y) = bv_wrap n (Z.lor (bv_unsigned x) (bv_unsigned y)).
Proof. apply wrap_unsigned_eq, bv_or_unsigned. Qed.
Lemma Hf_xor n (x y : bv n) : bv_unsigned (bv_xor x y) = bv_wrap n (Z.lxor (bv_unsigned x) (bv_unsigned y)).
Proof. apply wrap_unsigned_eq, bv_xor_unsigned. Qed.

Ltac bits2_sem_tac :=
  intros ? ? ? H; simpl in H;
  match type of H with
  | (V_bitvector <$> ?r) = Some _ => destruct r eqn:?; simpl in H; [injection H as <-; eauto | discriminate]
  end.

Definition gen_and_bits := gen_bits2 Bvand.
Definition gen_or_bits := gen_bits2 Bvor.
Definition gen_xor_bits := gen_bits2 Bvxor.
Definition gen_add_bits := gen_bits2 Bvadd.
Definition gen_sub_bits := gen_bits2 Bvsub.
Definition gen_not_bits := gen_bits1 Bvnot.

Theorem gen_and_bits_correct : implements and_bits_prim gen_and_bits.
Proof.
  eapply (gen_bits2_correct (λ n, bv_and) Bvand Z.land Hf_and Hf_and); [done | done | bits2_sem_tac | done].
Qed.

Theorem gen_or_bits_correct : implements or_bits_prim gen_or_bits.
Proof.
  eapply (gen_bits2_correct (λ n, bv_or) Bvor Z.lor Hf_or Hf_or); [done | done | bits2_sem_tac | done].
Qed.

Theorem gen_xor_bits_correct : implements xor_bits_prim gen_xor_bits.
Proof.
  eapply (gen_bits2_correct (λ n, bv_xor) Bvxor Z.lxor Hf_xor Hf_xor); [done | done | bits2_sem_tac | done].
Qed.

Theorem gen_add_bits_correct : implements add_bits_prim gen_add_bits.
Proof.
  eapply (gen_bits2_correct (λ n, bv_add) Bvadd Z.add (λ n, bv_add_unsigned) (λ n, bv_add_unsigned));
    [done | done | bits2_sem_tac | done].
Qed.

Theorem gen_sub_bits_correct : implements sub_bits_prim gen_sub_bits.
Proof.
  eapply (gen_bits2_correct (λ n, bv_sub) Bvsub Z.sub (λ n, bv_sub_unsigned) (λ n, bv_sub_unsigned));
    [done | done | bits2_sem_tac | done].
Qed.

Theorem gen_not_bits_correct : implements not_bits_prim gen_not_bits.
Proof.
  eapply (gen_bits1_correct (λ n, bv_not) Bvnot Z.lnot (λ n, bv_not_unsigned) (λ n, bv_not_unsigned));
    [done | done |].
  intros x v H. simpl in H. by injection H as <-.
Qed.

(** ** Operations on a bitvector and an integer *)

Section bits_int.
  Context (g : bvn → Z → bvn) (op : binop) (F : Z → Z → Z).
  Context (Hg : ∀ x i, bvn_n (g x i) = bvn_n x ∧ bvn_unsigned (g x i) = bv_wrap (bvn_n x) (F (bvn_unsigned x) i)).
  Context (Hop : ∀ n (x y : bv n), bv_unsigned (SmtExp.eval_binop op x y) = bv_wrap n (F (bv_unsigned x) (bv_unsigned y))).
  (** [F] is well defined modulo [2^K] in its second argument. *)
  Context (HF : ∀ l K a b, (l ≤ K)%N → bv_wrap l (F a (bv_wrap K b)) = bv_wrap l (F a b)).

  Definition bits_int_body (K m : N) (v1 e2 : exp) : exp :=
    Sbv_mk (Sbv_len v1) (Binop Bvand (Binop op (Sbv_contents v1) (cast_int m K e2)) (mask K (Sbv_len v1))).

  Definition gen_bits_int : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match int_width cfg ct2 with
        | Some m =>
            match ct1, rt with
            | CT_fbits n1, CT_fbits n3 =>
                if N.eqb n1 n3 then ret (Binop op e1 (cast_int m n1 e2)) else ret (lit n3 0)
            | _, _ =>
                match bits_max cfg ct1 with
                | Some K =>
                    let* v1 := view cfg ct1 K e1 in
                    project cfg K rt (bits_int_body K m v1 e2)
                | None => fail "gen_bits_int"
                end
            end
        | None => fail "gen_bits_int"
        end
    | _, _ => fail "gen_bits_int"
    end.

  Lemma unsigned_cast_int m n e (x : bv m) env :
    eval env e = Some (Bv m x) →
    ∃ y : bv n, eval env (cast_int m n e) = Some (Bv n y) ∧ bv_unsigned y = bv_wrap n (bv_signed x).
  Proof.
    intros He. destruct (eval_cast_int env m n e x He) as (y & Hy & Hsy).
    exists y. split; [done |]. by rewrite <- bv_wrap_signed, Hsy, bv_wrap_swrap.
  Qed.

  Lemma eval_bits_int_body env K m v1 e2 l1 (c1 : bv K) (x : bv m) :
    eval env v1 = Some (Sbv K l1 c1) →
    eval env e2 = Some (Bv m x) →
    ∃ l r, eval env (bits_int_body K m v1 e2) = Some (Sbv K l r) ∧
      bv_unsigned l = bv_unsigned l1 ∧
      (bv_unsigned l1 ≤ Z.of_N K →
       bv_unsigned r = bv_wrap (Z.to_N (bv_unsigned l1)) (F (bv_unsigned c1) (bv_signed x))).
  Proof.
    intros H1 H2.
    pose proof (eval_sbv_len env v1 K l1 c1 H1) as Hl1.
    destruct (unsigned_cast_int m K e2 x env H2) as (i & Hi & Hui).
    pose proof (eval_binop env op _ _ K _ _ (eval_sbv_contents env v1 K l1 c1 H1) Hi) as Hop'.
    destruct (eval_mask_and env K _ _ _ l1 Hop' Hl1) as (r & Hr & Hrv).
    destruct (eval_sbv_mk env _ _ K _ l1 r Hr Hl1 eq_refl) as (l & Hl & Hul).
    exists l, r. split; [done |]. split; [done |].
    intros Hle. rewrite (Hrv Hle), Hop, Hui.
    pose proof (bv_unsigned_in_range _ l1).
    rewrite <- (Z2N.id (bv_unsigned l1)) at 1 by lia.
    rewrite land_mask_wrap by lia. apply HF. lia.
  Qed.

  Theorem gen_bits_int_correct p :
    p.(prim_args) = [ST_bits; ST_int] →
    p.(prim_ret) = ST_bits →
    (∀ x i v, p.(prim_sem) [V_bitvector x; V_int i] = Some v → v = V_bitvector (g x i)) →
    implements p gen_bits_int.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, Hrt.
    destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
    destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
    assert (Hgen :
      ∃ e cs, (let* v1 := view cfg ct1 K e1 in project cfg K rt (bits_int_body K m v1 e2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
      destruct (project_total cfg K rt (bits_int_body K m v1 e2) Hrt) as (e & cs & Hp & Hpwf).
      exists e, cs. rewrite Hv1. simpl. rewrite Hp. simpl. split; [done |]. split.
      - intros env Hs1 Hs2. apply Hpwf.
        destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
        destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (x & Hx).
        destruct (eval_bits_int_body env K m v1 e2 l1 c1 x He1 Hx) as (l & r & Hr & _). by eexists.
      - intros env a1 a2 v Ha1 Ha2 Hs Hv.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
          as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
        rewrite Hv1 in Hv1'. injection Hv1' as <-.
        destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (i & y & -> & Hy & Hsy & _).
        rewrite (Hsem _ _ _ Hs) in Hv |- *.
        destruct (Hg x i) as (Hgn & Hgu).
        destruct (eval_bits_int_body env K m v1 e2 l1 c1 y He1 Hy) as (l & z & Hz & Hul & Hzv).
        eapply project_ok; [done | done | exact Hp | exact Hz | | | | done].
        + rewrite Hul, Hl1, Hgn. done.
        + rewrite Hzv by lia. rewrite Hl1, N2Z.id, Hc1, Hsy, Hgu. done.
        + rewrite Hgn. done. }
    unfold gen_bits_int. rewrite Hm.
    destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
    all: destruct rt; try discriminate; try (rewrite HK; exact Hgen).
    destruct (N.eqb_spec n n0) as [<- | Hne].
    - do 2 eexists. split; [reflexivity |]. split.
      + intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx).
        destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (y & Hy).
        destruct (unsigned_cast_int m n e2 y env Hy) as (i & Hi & _).
        eapply fbits_wf. exact (eval_binop env op e1 _ _ x i Hx Hi).
      + intros env a1 a2 v Ha1 Ha2 Hs Hv.
        destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
        destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & y & -> & Hy & Hsy & _).
        rewrite (Hsem _ _ _ Hs) in Hv |- *.
        destruct (unsigned_cast_int m n e2 y env Hy) as (i & Hi & Hui).
        destruct (Hg x j) as (Hgn & Hgu).
        eapply fbits_ok; [exact (eval_binop env op e1 _ _ x i Hx Hi) | | done].
        rewrite Hop, Hui, Hgu, Hsy. simpl. by apply HF.
    - do 2 eexists. split; [reflexivity |]. split; [intros env _ _; eapply fbits_wf; apply eval_lit_Z |].
      intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
      destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & y & -> & _).
      rewrite (Hsem _ _ _ Hs) in Hv. destruct (Hg x j) as (Hgn & _). simpl in Hv, Hgn. exfalso. lia.
  Qed.
End bits_int.

Lemma HF_add l K a b : (l ≤ K)%N → bv_wrap l (a + bv_wrap K b) = bv_wrap l (a + b).
Proof.
  intros Hle. rewrite <- (bv_wrap_wrap l K (a + bv_wrap K b)) by done.
  rewrite bv_wrap_add_idemp_r. by apply bv_wrap_wrap.
Qed.

Lemma HF_sub l K a b : (l ≤ K)%N → bv_wrap l (a - bv_wrap K b) = bv_wrap l (a - b).
Proof.
  intros Hle. rewrite <- (bv_wrap_wrap l K (a - bv_wrap K b)) by done.
  rewrite bv_wrap_sub_idemp_r. by apply bv_wrap_wrap.
Qed.

Definition gen_add_bits_int := gen_bits_int Bvadd.
Definition gen_sub_bits_int := gen_bits_int Bvsub.

Theorem gen_add_bits_int_correct : implements add_bits_int_prim gen_add_bits_int.
Proof.
  eapply (gen_bits_int_correct PrimBits.add_bits_int Bvadd Z.add);
    [intros x i; split; [done | apply bv_add_Z_unsigned] | intros; apply bv_add_unsigned | exact HF_add | done | done |].
  intros x i v H. simpl in H. by injection H as <-.
Qed.

Theorem gen_sub_bits_int_correct : implements sub_bits_int_prim gen_sub_bits_int.
Proof.
  eapply (gen_bits_int_correct PrimBits.sub_bits_int Bvsub Z.sub);
    [intros x i; split; [done | apply bv_sub_Z_unsigned] | intros; apply bv_sub_unsigned | exact HF_sub | done | done |].
  intros x i v H. simpl in H. by injection H as <-.
Qed.

(** ** Equality *)

(** Equality, negated when [neg] is true. Variable-width bitvectors are
    canonical, so they are equal exactly when their lengths and contents
    are. *)
Definition eq_result (neg : bool) (e : exp) : exp := if neg then Not e else e.

Definition gen_eq_bits_gen (neg : bool) : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] =>
      match ct1, ct2 with
      | CT_fbits n1, CT_fbits n2 =>
          if N.eqb n1 n2 then ret (eq_result neg (Eq e1 e2)) else ret (Bool_lit neg)
      | _, _ =>
          match bits_max cfg ct1, bits_max cfg ct2 with
          | Some k1, Some k2 =>
              let K := N.max k1 k2 in
              let* v1 := view cfg ct1 K e1 in
              let* v2 := view cfg ct2 K e2 in
              ret (eq_result neg (Eq v1 v2))
          | _, _ => fail "gen_eq_bits"
          end
      end
  | _, _ => fail "gen_eq_bits"
  end.

Lemma eval_eq_result env neg e b :
  eval env e = Some (Bool b) → eval env (eq_result neg e) = Some (Bool (if neg then negb b else b)).
Proof. intros He. destruct neg; [by apply eval_not | done]. Qed.

Lemma bool_repr cfg env e b :
  eval env e = Some (Bool b) → ∃ s, eval env e = Some s ∧ repr cfg CT_bool s (V_bool b).
Proof. intros He. exists (Bool b). split; [done |]. split; [split; exact I | done]. Qed.

Theorem gen_eq_bits_gen_correct (p : prim) (neg : bool) :
  p.(prim_args) = [ST_bits; ST_bits] →
  p.(prim_ret) = ST_bool →
  (∀ x y v, p.(prim_sem) [V_bitvector x; V_bitvector y] = Some v →
     v = V_bool (if neg then negb (PrimBits.eq_bits x y) else PrimBits.eq_bits x y)) →
  implements p (gen_eq_bits_gen neg).
Proof.
  intros Hargs Hret Hsem.
  eapply implements2; [exact Hargs |].
  intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt. destruct rt; try contradiction.
  apply subtyp_bits_is_bits in H1, H2.
  destruct (is_bits_bits_max cfg ct1 H1) as (k1 & Hk1).
  destruct (is_bits_bits_max cfg ct2 H2) as (k2 & Hk2).
  set (K := N.max k1 k2).
  assert (Hgen :
    ∃ e cs, (let* v1 := view cfg ct1 K e1 in let* v2 := view cfg ct2 K e2 in
             ret (eq_result neg (Eq v1 v2))) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              result_wf cfg env CT_bool e cs) ∧
      (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
         p.(prim_sem) [v1; v2] = Some v → valid CT_bool v → result_ok cfg env CT_bool e cs v)).
  { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
    destruct (view_total cfg ct2 K e2 H2) as (v2 & Hv2 & _).
    do 2 eexists. rewrite Hv1. simpl. rewrite Hv2. simpl. split; [reflexivity |]. split.
    - intros env Hs1 Hs2. split; [| constructor].
      destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
      destruct (view_sort cfg env ct2 K e2 v2 H2 Hv2 Hs2) as (l2 & c2 & He2).
      eexists. split; [apply eval_eq_result; simpl; rewrite He1, He2; simpl; by rewrite decide_True | done].
    - intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hk1 in Hn; injection Hn as <-; lia) Ha1)
        as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
      destruct (view_arg cfg env ct2 K e2 a2 Hcfg H2 ltac:(intros ? Hn; rewrite Hk2 in Hn; injection Hn as <-; lia) Ha2)
        as (v2' & y & l2 & c2 & Hv2' & -> & He2 & Hl2 & Hc2 & Hy).
      rewrite Hv1 in Hv1'. injection Hv1' as <-. rewrite Hv2 in Hv2'. injection Hv2' as <-.
      rewrite (Hsem _ _ _ Hs).
      apply result_ok_no_checks; [| done]. intros _. apply bool_repr, eval_eq_result.
      simpl. rewrite He1, He2. simpl. rewrite decide_True by done.
      unfold PrimBits.eq_bits. rewrite Hl1, Hl2, Hc1, Hc2. simpl. do 2 f_equal.
      unfold bvn_unsigned in *.
      destruct (N.eqb_spec (bvn_n x) (bvn_n y)), (Z.eqb_spec (bv_unsigned (bvn_val x)) (bv_unsigned (bvn_val y)));
        repeat case_bool_decide; simpl; try done; exfalso; lia. }
  unfold gen_eq_bits_gen.
  destruct ct1; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
  all: destruct ct2; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
  destruct (N.eqb_spec n n0) as [<- | Hne].
  - do 2 eexists. split; [reflexivity |]. split.
    + intros env Hs1 Hs2. split; [| constructor].
      destruct (has_sort_bv _ _ _ Hs1) as (x & Hx). destruct (has_sort_bv _ _ _ Hs2) as (y & Hy).
      eexists. split; [apply eval_eq_result; exact (eval_eq_bv env e1 e2 _ x y Hx Hy) | done].
    + intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
      rewrite (Hsem _ _ _ Hs).
      apply result_ok_no_checks; [| done]. intros _. apply bool_repr, eval_eq_result.
      rewrite (eval_eq_bv env e1 e2 _ x y Hx Hy). do 3 f_equal.
      unfold PrimBits.eq_bits. simpl. rewrite N.eqb_refl. simpl.
      case_bool_decide; symmetry; [by apply Z.eqb_eq | by apply Z.eqb_neq].
  - do 2 eexists. split; [reflexivity |]. split.
    + intros env _ _. split; [by eexists | constructor].
    + intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
      rewrite (Hsem _ _ _ Hs).
      apply result_ok_no_checks; [| done]. intros _. apply bool_repr.
      simpl. unfold PrimBits.eq_bits. simpl.
      destruct (N.eqb_spec n n0); [lia |]. by destruct neg.
Qed.

Definition gen_eq_bits := gen_eq_bits_gen false.
Definition gen_neq_bits := gen_eq_bits_gen true.

Theorem gen_eq_bits_correct : implements eq_bits_prim gen_eq_bits.
Proof.
  apply gen_eq_bits_gen_correct; [done | done |].
  intros x y v H. simpl in H. unfold when in H. case_match; [by injection H as <- | discriminate].
Qed.

Theorem gen_neq_bits_correct : implements neq_bits_prim gen_neq_bits.
Proof.
  apply gen_eq_bits_gen_correct; [done | done |].
  intros x y v H. simpl in H. unfold when in H. case_match; [by injection H as <- | discriminate].
Qed.

(** ** Length *)

Lemma bind_Ok_nil {A B} (x : A) (f : A → gen B) : bind (Ok (x, [])) f = f x.
Proof. unfold bind. destruct (f x) as [[] |]; done. Qed.

Definition gen_length : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1], [e1] =>
      match ct1 with
      | CT_fbits n =>
          let r := Z.of_N n in resize cfg (CT_constant r) rt (lit (signed_width r) r)
      | _ =>
          match bits_max cfg ct1 with
          | Some K =>
              let* v1 := view cfg ct1 K e1 in
              resize cfg (CT_fint (required_width K)) rt (Sbv_len v1)
          | None => fail "gen_length"
          end
      end
  | _, _ => fail "gen_length"
  end.

Lemma length_in_range K z : 0 ≤ z ≤ Z.of_N K → in_signed_range (required_width K) z.
Proof.
  intros Hz. unfold in_signed_range, required_width. rewrite bv_half_modulus_succ.
  pose proof (N.size_gt K) as H. apply N2Z.inj_lt in H. rewrite N2Z.inj_pow in H.
  unfold bv_modulus. lia.
Qed.

Theorem gen_length_correct : implements length_prim gen_length.
Proof.
  eapply implements1; [reflexivity |].
  intros cfg ct1 rt e1 Hcfg H1 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in H1.
  destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
  assert (Hgen :
    ∃ e cs, (let* v1 := view cfg ct1 K e1 in resize cfg (CT_fint (required_width K)) rt (Sbv_len v1)) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
      (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → prim_sem length_prim [v1] = Some v → valid rt v →
         result_ok cfg env rt e cs v)).
  { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
    destruct (resize_total cfg (CT_fint (required_width K)) rt ST_int (Sbv_len v1) I Hrt) as (e & cs & Hg & Hwf).
    exists e, cs. rewrite Hv1, bind_Ok_nil, Hg. split; [done |]. split.
    - intros env Hs1. apply Hwf.
      destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
      eexists. split; [exact (eval_sbv_len env v1 K l1 c1 He1) | done].
    - intros env a1 v Ha1 Hs Hv.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
        as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
      rewrite Hv1 in Hv1'. injection Hv1' as <-.
      simpl in Hs. injection Hs as <-.
      assert (Hr : in_signed_range (required_width K) (Z.of_N (bvn_n x))) by (apply length_in_range; lia).
      eapply (resize_ok cfg env (CT_fint (required_width K)) rt ST_int); [done | done | done | exact Hg | | done].
      eapply fint_arg_ok; [exact (eval_sbv_len env v1 K l1 c1 He1) | | done].
      unfold PrimBits.width, bv_signed. rewrite Hl1. by apply bv_swrap_small. }
  unfold gen_length.
  destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
  destruct (fold_total cfg rt (Z.of_N n) Hrt) as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. split; [intros env _; apply Hwf |].
  intros env a1 v Ha1 Hs Hv.
  destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). simpl in Hs. injection Hs as <-.
  by eapply fold_ok.
Qed.
