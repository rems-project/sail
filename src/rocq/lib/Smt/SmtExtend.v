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

(** * Verified SMT generation for bitvector primitives that change the width

[zero_extend], [sign_extend], [sail_truncate], [sail_truncateLSB],
[zeros] and [ones] take the length of their result from an integer
argument; [append] adds the lengths of its arguments.

When all the types are fixed-width the result is computed directly.
Otherwise, the result is built as a variable-width bitvector of maximum
length [K] and converted into the return type with [project]. For results
whose length [i] comes from an integer, [K] covers every valid result, and
when the return type is [CT_lbits] we also check [i ≤ K] explicitly: if it
does not hold the result cannot fit, and otherwise everything is exact. *)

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

Open Scope Z_scope.
Open Scope gen_scope.

(** ** Combining checks *)

Lemma result_ok_cons_false cfg env rt e c cs v :
  eval env c = Some (Bool false) →
  result_ok cfg env rt e cs v →
  result_ok cfg env rt e (c :: cs) v.
Proof.
  intros Hc (Hwf & Hs & Hx). split; [| split].
  - constructor; [by eexists | done].
  - intros Hp. inversion Hp; subst. by apply Hs.
  - intros Hf. constructor; [done | by apply Hx].
Qed.

Lemma result_ok_cons_true cfg env rt e c cs v :
  eval env c = Some (Bool true) →
  checks_wf env cs →
  ¬ fits cfg rt v →
  result_ok cfg env rt e (c :: cs) v.
Proof.
  intros Hc Hwf Hnf. split; [| split].
  - constructor; [by eexists | done].
  - intros Hp. inversion Hp as [| ? ? Hc' _]; subst. rewrite Hc in Hc'. discriminate.
  - intros Hf. contradiction.
Qed.

Lemma checks_wf_of_sorted env cs : Forall (λ c, has_sort env c SBool) cs → checks_wf env cs.
Proof.
  intros H. unfold checks_wf. eapply Forall_impl; [| exact H].
  intros c ([] & Hc & Hs); simpl in Hs; try discriminate. by eexists.
Qed.

Lemma bool_has_sort env c : has_sort env c SBool → ∃ b, eval env c = Some (Bool b).
Proof. intros ([] & Hc & Hs); simpl in Hs; try discriminate. by eexists. Qed.

(** ** Results whose length comes from an integer *)

Definition int_len_result (cfg : config) (rt : ctyp) (K m : N) (elen c : exp) : gen exp :=
  overflow_if (may_overflow rt) (Not (len_le m elen (Z.of_N K)));;
  project cfg K rt (Sbv_mk (len_from_int m elen K) c).

Lemma int_len_body_sort env K m elen c (x : bv m) :
  eval env elen = Some (Bv m x) →
  has_sort env c (SBitVec K) →
  has_sort env (Sbv_mk (len_from_int m elen K) c) (SSbv K).
Proof.
  intros Hl Hc. destruct (has_sort_bv _ _ _ Hc) as (c' & Hc').
  destruct (eval_len_from_int env m elen x K Hl) as (l & Hl' & _).
  destruct (eval_sbv_mk env _ _ K _ l c' Hc' Hl' eq_refl) as (l' & Hm & _).
  by eapply has_sort_Sbv.
Qed.

Lemma int_len_result_total cfg rt K m elen c :
  is_bits rt = true →
  ∃ e cs, int_len_result cfg rt K m elen c = Ok (e, cs) ∧
    ∀ env (x : bv m), eval env elen = Some (Bv m x) → has_sort env c (SBitVec K) →
      result_wf cfg env rt e cs.
Proof.
  intros Hb. unfold int_len_result.
  destruct (project_total cfg K rt (Sbv_mk (len_from_int m elen K) c) Hb) as (e & cs & Hp & Hwf).
  destruct (may_overflow rt); simpl; rewrite Hp; simpl; do 2 eexists; (split; [reflexivity |]);
    intros env x Hl Hc; destruct (Hwf env (int_len_body_sort env K m elen c x Hl Hc)) as (Hs & Hcs);
    (split; [done |]); try done.
  constructor; [| done]. eexists. split; [apply eval_not, (eval_len_le env m elen x _ Hl) | done].
Qed.

Lemma int_len_result_ok cfg env rt K m elen c e cs (x : bv m) b :
  config_wf cfg →
  is_bits rt = true →
  (∀ n, bits_max cfg rt = Some n → (n ≤ K)%N) →
  int_len_result cfg rt K m elen c = Ok (e, cs) →
  eval env elen = Some (Bv m x) →
  bv_signed x = Z.of_N b.(bvn_n) →
  has_sort env c (SBitVec K) →
  ((b.(bvn_n) ≤ K)%N → ∃ c' : bv K, eval env c = Some (Bv K c') ∧ bv_unsigned c' = bvn_unsigned b) →
  valid rt (V_bitvector b) →
  result_ok cfg env rt e cs (V_bitvector b).
Proof.
  intros Hcfg Hb HK Hg Hl Hx Hcs Hc Hv. unfold int_len_result in Hg.
  destruct (project_total cfg K rt (Sbv_mk (len_from_int m elen K) c) Hb) as (e' & cs' & Hp & Hpwf).
  pose proof (Hpwf env (int_len_body_sort env K m elen c x Hl Hcs)) as (_ & Hpcs).
  (* The result is exact when its length is at most [K] *)
  assert (Hexact : (b.(bvn_n) ≤ K)%N → result_ok cfg env rt e' cs' (V_bitvector b)).
  { intros Hle. destruct (Hc Hle) as (c' & Hc' & Huc).
    destruct (eval_len_from_int env m elen x K Hl) as (l & Hl' & Hul).
    destruct (eval_sbv_mk env _ _ K _ l c' Hc' Hl' eq_refl) as (l' & Hm & Hul').
    eapply project_ok; [done | done | exact Hp | exact Hm | | done | done | done].
    rewrite Hul', Hul; [done | lia]. }
  destruct (may_overflow rt) eqn:Ho; simpl in Hg; rewrite Hp in Hg; simpl in Hg; injection Hg as <- <-.
  - pose proof (eval_not env _ _ (eval_len_le env m elen x (Z.of_N K) Hl)) as Hchk.
    destruct (N.le_gt_cases b.(bvn_n) K) as [Hle | Hgt].
    + apply result_ok_cons_false; [| by apply Hexact].
      rewrite Hchk, Hx. do 2 f_equal. apply negb_false_iff, Z.leb_le. lia.
    + apply result_ok_cons_true; [| by apply checks_wf_of_sorted |].
      * rewrite Hchk, Hx. do 2 f_equal. apply negb_true_iff, Z.leb_gt. lia.
      * intros Hf. destruct rt; try discriminate.
        pose proof (HK _ eq_refl). destruct Hf as [_ Hf]. simpl in Hf. lia.
  - apply Hexact.
    destruct (is_bits_bits_max cfg rt Hb) as (n & Hn).
    pose proof (HK n Hn).
    destruct rt; try discriminate; simpl in *; injection Hn as <-; lia.
Qed.

(** ** A bitvector and the length of the result *)

Definition rt_max (cfg : config) (rt : ctyp) : N :=
  match bits_max cfg rt with Some n => n | None => 0%N end.

Lemma rt_max_spec cfg rt n : bits_max cfg rt = Some n → rt_max cfg rt = n.
Proof. unfold rt_max. by intros ->. Qed.

Section ext.
  Context (g : bvn → Z → bvn) (pre : bvn → Z → bool).
  (** [fast a e n]: the result from a fixed-width [bits(a)] into [bits(n)]. *)
  Context (fast : N → exp → N → exp).
  (** [body K v elen m]: the contents of the result at width [K], from the
      view [v] of the bitvector argument and the length [elen] of width [m]. *)
  Context (body : N → exp → exp → N → exp).

  Context (Hglen : ∀ x i, pre x i = true → bvn_n (g x i) = Z.to_N i ∧ 0 ≤ i).
  Context (Hfast : ∀ env a n e1 (x : bv a),
    eval env e1 = Some (Bv a x) →
    ∃ y : bv n, eval env (fast a e1 n) = Some (Bv n y) ∧
      ∀ i, pre x i = true → bvn_n (g x i) = n → bv_unsigned y = bvn_unsigned (g x i)).
  Context (Hbody : ∀ env K m v elen l (c : bv K) (i : bv m),
    eval env v = Some (Sbv K l c) →
    eval env elen = Some (Bv m i) →
    ∃ z : bv K, eval env (body K v elen m) = Some (Bv K z) ∧
      ∀ b, bv_unsigned l = Z.of_N b.(bvn_n) → bv_unsigned c = bvn_unsigned b → (b.(bvn_n) ≤ K)%N →
        pre b (bv_signed i) = true → ((g b (bv_signed i)).(bvn_n) ≤ K)%N →
        bv_unsigned z = bvn_unsigned (g b (bv_signed i))).

  Definition gen_ext : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match ct1, rt with
        | CT_fbits a, CT_fbits n => ret (fast a e1 n)
        | _, _ =>
            match bits_max cfg ct1, int_width cfg ct2 with
            | Some kx, Some m =>
                let K := N.max kx (rt_max cfg rt) in
                let* v := view cfg ct1 K e1 in
                int_len_result cfg rt K m e2 (body K v e2 m)
            | _, _ => fail "gen_ext"
            end
        end
    | _, _ => fail "gen_ext"
    end.

  Theorem gen_ext_correct p :
    p.(prim_args) = [ST_bits; ST_int] →
    p.(prim_ret) = ST_bits →
    (∀ x i v, p.(prim_sem) [V_bitvector x; V_int i] = Some v → pre x i = true ∧ v = V_bitvector (g x i)) →
    implements p gen_ext.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1, Hrt.
    destruct (subtyp_int_width cfg ct2 H2) as (m & Hm).
    destruct (is_bits_bits_max cfg ct1 H1) as (kx & Hkx).
    set (K := N.max kx (rt_max cfg rt)).
    assert (Hgen :
      ∃ e cs, (let* v := view cfg ct1 K e1 in int_len_result cfg rt K m e2 (body K v e2 m)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v & Hv & _).
      destruct (int_len_result_total cfg rt K m e2 (body K v e2 m) Hrt) as (e & cs & Hg & Hwf).
      exists e, cs. rewrite Hv, bind_Ok_nil, Hg. split; [done |]. split.
      - intros env Hs1 Hs2.
        destruct (view_sort cfg env ct1 K e1 v H1 Hv Hs1) as (l & c & He1).
        destruct (int_has_sort cfg env ct2 m e2 Hm Hs2) as (i & Hi).
        destruct (Hbody env K m v e2 l c i He1 Hi) as (z & Hz & _).
        eapply Hwf; [exact Hi | by eexists].
      - intros env a1 a2 r Ha1 Ha2 Hs Hv'.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha1)
          as (v' & x & l & c & Hv1 & -> & He1 & Hl & Hc & Hx).
        rewrite Hv in Hv1. injection Hv1 as <-.
        destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & i & -> & Hi & Hsi & _).
        destruct (Hsem _ _ _ Hs) as (Hpre & ->).
        destruct (Hglen x j Hpre) as (Hlen & Hj).
        destruct (Hbody env K m v e2 l c i He1 Hi) as (z & Hz & Hzv).
        eapply int_len_result_ok; [done | done | | exact Hg | exact Hi | | by eexists | | done].
        + intros n Hn. subst K. rewrite (rt_max_spec cfg rt n Hn). lia.
        + rewrite Hlen, Hsi. lia.
        + intros Hle. exists z. split; [done |]. subst j. apply Hzv; done. }
    unfold gen_ext.
    destruct ct1; try discriminate; try (rewrite Hkx, Hm; exact Hgen).
    destruct rt; try discriminate; try (rewrite Hkx, Hm; exact Hgen).
    (* All fixed-width *)
    do 2 eexists. split; [reflexivity |]. split.
    - intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx).
      destruct (Hfast env n n0 e1 x Hx) as (y & Hy & _). by eapply fbits_wf.
    - intros env a1 a2 r Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
      destruct (int_arg cfg env ct2 m e2 a2 Hm Ha2) as (j & i & -> & _).
      destruct (Hsem _ _ _ Hs) as (Hpre & ->).
      destruct (Hfast env n n0 e1 x Hx) as (y & Hy & Hyv).
      simpl in Hv. eapply fbits_ok; [exact Hy | by apply Hyv | done].
  Qed.
End ext.

(** ** Zero extension and truncation *)

Lemma bvn_unsigned_small (b : bvn) n : (b.(bvn_n) ≤ n)%N → bv_wrap n (bvn_unsigned b) = bvn_unsigned b.
Proof. intros Hle. apply bv_wrap_small. by apply bvn_unsigned_lt. Qed.

Definition ze_fast (a : N) (e : exp) (n : N) : exp := ucast_int a n e.
Definition ze_body (K : N) (v elen : exp) (m : N) : exp := Sbv_contents v.

Lemma ze_fast_spec (g : bvn → Z → bvn) (pre : bvn → Z → bool) :
  (∀ x i, bvn_unsigned (g x i) = bv_wrap (bvn_n (g x i)) (bvn_unsigned x)) →
  ∀ env a n e1 (x : bv a),
    eval env e1 = Some (Bv a x) →
    ∃ y : bv n, eval env (ze_fast a e1 n) = Some (Bv n y) ∧
      ∀ i, pre (bv_to_bvn x) i = true → bvn_n (g x i) = n → bv_unsigned y = bvn_unsigned (g x i).
Proof.
  intros Hg env a n e1 x Hx. destruct (eval_ucast_int env a n e1 x Hx) as (y & Hy & Huy).
  exists y. split; [done |]. intros i _ Hn. by rewrite Hg, Hn, Huy.
Qed.

Definition gen_zero_extend := gen_ext ze_fast ze_body.

Theorem gen_zero_extend_correct : implements zero_extend_prim gen_zero_extend.
Proof.
  apply (gen_ext_correct PrimBits.zero_extend (λ x m, PrimBits.width x <=? m)).
  - intros x i Hpre. apply Z.leb_le in Hpre. unfold PrimBits.width in Hpre. split; [done | lia].
  - apply (ze_fast_spec PrimBits.zero_extend (λ x m, PrimBits.width x <=? m)).
    intros x i. unfold PrimBits.zero_extend, bvn_unsigned. simpl.
    by rewrite bv_zero_extend_unsigned'.
  - intros env K m v elen l c i Hv Hi.
    exists c. split; [exact (eval_sbv_contents env v K l c Hv) |].
    intros b Hl Hc Hb Hpre Hgk. apply Z.leb_le in Hpre. unfold PrimBits.width in Hpre.
    rewrite Hc. unfold PrimBits.zero_extend. unfold bvn_unsigned at 2. simpl.
    rewrite bv_zero_extend_unsigned'. symmetry. apply bvn_unsigned_small. lia.
  - done.
  - done.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

Definition truncate_body (K : N) (v elen : exp) (m : N) : exp :=
  Binop Bvand (Sbv_contents v) (mask K (len_from_int m elen K)).

Definition gen_truncate := gen_ext ze_fast truncate_body.

Theorem gen_truncate_correct : implements truncate_prim gen_truncate.
Proof.
  apply (gen_ext_correct PrimBits.vector_truncate (λ x m, (0 <=? m) && (m <=? PrimBits.width x))).
  - intros x i Hpre. apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1. split; [done | lia].
  - apply (ze_fast_spec PrimBits.vector_truncate (λ x m, (0 <=? m) && (m <=? PrimBits.width x))).
    intros x i. unfold PrimBits.vector_truncate, bvn_unsigned. simpl.
    by rewrite bv_zero_extend_unsigned'.
  - intros env K m v elen l c i Hv Hi.
    destruct (eval_len_from_int env m elen i K Hi) as (li & Hli & Huli).
    destruct (eval_mask_and env K _ c _ li (eval_sbv_contents env v K l c Hv) Hli) as (z & Hz & Hzv).
    exists z. split; [exact Hz |].
    intros b Hl Hc Hb Hpre Hgk. apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1, H2.
    unfold PrimBits.width in H2. simpl in Hgk.
    rewrite Hzv, Huli, Hc by lia. unfold PrimBits.vector_truncate. unfold bvn_unsigned at 2. simpl.
    rewrite bv_zero_extend_unsigned'.
    rewrite Z.land_ones by lia. unfold bv_wrap, bv_modulus. by rewrite Z2N.id by lia.
  - done.
  - done.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Sign extension *)

Lemma eval_ite_bool env c t f b x y :
  eval env c = Some (Bool b) →
  eval env t = Some (Bool x) →
  eval env f = Some (Bool y) →
  eval env (Ite c t f) = Some (Bool (if b then x else y)).
Proof. intros Hc Ht Hf. simpl. rewrite Hc, Ht, Hf. simpl. by destruct b. Qed.

(** The signed value of a bitvector in terms of its unsigned value. *)
Lemma bv_signed_cases n (x : bv n) :
  n ≠ 0%N →
  bv_signed x = if bv_unsigned x <? 2 ^ (Z.of_N n - 1) then bv_unsigned x else bv_unsigned x - 2 ^ Z.of_N n.
Proof.
  intros Hn. pose proof (bv_unsigned_in_range n x) as Hx.
  unfold bv_signed, bv_swrap, bv_wrap. rewrite bv_half_modulus_pow by done.
  assert (Hm : bv_modulus n = 2 * 2 ^ (Z.of_N n - 1)).
  { unfold bv_modulus. rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
  unfold bv_modulus in *. rewrite Hm in *.
  destruct (Z.ltb_spec (bv_unsigned x) (2 ^ (Z.of_N n - 1))).
  - rewrite Z.mod_small; lia.
  - rewrite <- (Z.mod_unique (bv_unsigned x + 2 ^ (Z.of_N n - 1)) (2 * 2 ^ (Z.of_N n - 1)) 1
               (bv_unsigned x + 2 ^ (Z.of_N n - 1) - 2 * 2 ^ (Z.of_N n - 1))) by lia. lia.
Qed.

Definition se_fast (a : N) (e : exp) (n : N) : exp := cast_int a n e.

Definition se_top (K : N) (v : exp) : exp :=
  let L := Sbv_len v in
  Ite (Eq L (lit (required_width K) 0)) (Bool_lit false)
    (Not (Cmp Bvult (Sbv_contents v)
                    (Binop Bvshl (lit K 1) (ucast_int (required_width K) K (Binop Bvsub L (lit (required_width K) 1)))))).

Definition se_body (K : N) (v elen : exp) (m : N) : exp :=
  Binop Bvadd (Sbv_contents v)
    (Ite (se_top K v) (Binop Bvsub (mask K (len_from_int m elen K)) (mask K (Sbv_len v))) (lit K 0)).

Lemma eval_se_top env K v l (c : bv K) :
  eval env v = Some (Sbv K l c) →
  ∃ t, eval env (se_top K v) = Some (Bool t) ∧
    (bv_unsigned l ≤ Z.of_N K →
     t = negb (bv_unsigned l =? 0) && (2 ^ (bv_unsigned l - 1) <=? bv_unsigned c)).
Proof.
  intros Hv. unfold se_top.
  pose proof (eval_sbv_len env v K l c Hv) as Hl.
  pose proof (eval_sbv_contents env v K l c Hv) as Hc.
  pose proof (eval_binop env Bvsub _ _ _ _ _ Hl (eval_lit_Z env (required_width K) 1)) as Hlm1.
  destruct (eval_ucast_int env _ K _ _ Hlm1) as (a & Ha & Hua).
  pose proof (eval_binop env Bvshl _ _ K _ _ (eval_lit_Z env K 1) Ha) as Hsh.
  pose proof (eval_cmp env Bvult _ _ K _ _ Hc Hsh) as Hcmp.
  eexists. split.
  { exact (eval_ite_bool env _ _ _ _ false _ (eval_eq_zero env _ _ l Hl) (eval_bool_lit env false)
             (eval_not env _ _ Hcmp)). }
  intros Hle. pose proof (bv_unsigned_in_range _ l) as Hlr.
  destruct (Z.eqb_spec (bv_unsigned l) 0) as [H0 | H0].
  { rewrite bool_decide_true; [done |]. by apply bv_unsigned_zero_iff. }
  rewrite bool_decide_false by (intros H%bv_unsigned_zero_iff; done). simpl.
  (* [1 << (l - 1)] is [2 ^ (l - 1)] at width [K] *)
  assert (HK : (1 ≤ K)%N) by lia.
  assert (H2K : ∀ z, 0 ≤ z < Z.of_N K → 0 ≤ 2 ^ z < bv_modulus K).
  { intros z Hz. split; [apply Z.pow_nonneg; lia |]. unfold bv_modulus. apply Z.pow_lt_mono_r; lia. }
  assert (Hlit1 : bv_unsigned (Z_to_bv K 1) = 1).
  { rewrite Z_to_bv_unsigned. apply bv_wrap_small. pose proof (H2K 0 ltac:(lia)). simpl in *. lia. }
  assert (Hsub : bv_unsigned (bv_sub l (Z_to_bv (required_width K) 1)) = bv_unsigned l - 1).
  { rewrite bv_sub_unsigned, Z_to_bv_unsigned, bv_wrap_sub_idemp_r. apply bv_wrap_small. lia. }
  assert (Ha' : bv_unsigned a = bv_unsigned l - 1).
  { rewrite Hua. cbn [SmtExp.eval_binop]. rewrite Hsub. apply bv_wrap_small. pose proof (H2K (bv_unsigned l - 1) ltac:(lia)).
    pose proof (Z.pow_gt_lin_r 2 (bv_unsigned l - 1) ltac:(lia) ltac:(lia)). lia. }
  cbn [SmtExp.eval_binop eval_cmpop]. rewrite bv_shiftl_unsigned, Hlit1, Ha', Z.shiftl_1_l.
  rewrite bv_wrap_small by (apply H2K; lia).
  destruct (Z.ltb_spec (bv_unsigned c) (2 ^ (bv_unsigned l - 1)));
    destruct (Z.leb_spec (2 ^ (bv_unsigned l - 1)) (bv_unsigned c)); simpl; try done; lia.
Qed.

Definition gen_sign_extend := gen_ext se_fast se_body.

Lemma bvn_signed_cases (b : bvn) :
  bv_signed b.(bvn_val) =
    if (b.(bvn_n) =? 0)%N then 0
    else if bvn_unsigned b <? 2 ^ (Z.of_N b.(bvn_n) - 1) then bvn_unsigned b
    else bvn_unsigned b - 2 ^ Z.of_N b.(bvn_n).
Proof.
  destruct b as [n x]. simpl. destruct (N.eqb_spec n 0) as [-> | Hn].
  - apply bv_signed_N_0.
  - by apply bv_signed_cases.
Qed.

Theorem gen_sign_extend_correct : implements sign_extend_prim gen_sign_extend.
Proof.
  apply (gen_ext_correct PrimBits.sign_extend (λ x m, PrimBits.width x <=? m)).
  - intros x i Hpre. apply Z.leb_le in Hpre. unfold PrimBits.width in Hpre. split; [done | lia].
  - intros env a n e1 x Hx. destruct (eval_cast_int env a n e1 x Hx) as (y & Hy & Hsy).
    exists y. split; [done |]. intros i _ Hn.
    unfold PrimBits.sign_extend in *. unfold bvn_unsigned. simpl in *.
    rewrite bv_sign_extend_unsigned, Hn, <- bv_wrap_signed, Hsy. apply bv_wrap_swrap.
  - intros env K m v elen l c i Hv Hi.
    destruct (eval_se_top env K v l c Hv) as (t & Ht & Htv).
    pose proof (eval_sbv_len env v K l c Hv) as Hl.
    pose proof (eval_sbv_contents env v K l c Hv) as Hc.
    destruct (eval_len_from_int env m elen i K Hi) as (li & Hli & Huli).
    destruct (eval_mask env K _ li Hli) as (mi & Hmi & Hmiv).
    destruct (eval_mask env K _ l Hl) as (ml & Hml & Hmlv).
    pose proof (eval_binop env Bvsub _ _ K _ _ Hmi Hml) as Hd.
    pose proof (eval_ite_bv env _ _ _ t K _ _ Ht Hd (eval_lit_Z env K 0)) as Hite.
    pose proof (eval_binop env Bvadd _ _ K _ _ Hc Hite) as Hadd.
    eexists. split; [exact Hadd |].
    intros b Hlb Hcb Hb Hpre Hgk. apply Z.leb_le in Hpre. unfold PrimBits.width in Hpre.
    simpl in Hgk.
    set (L := bvn_n b) in *. set (u := bvn_unsigned b) in *. set (j := bv_signed i) in *.
    assert (Hu : 0 ≤ u < 2 ^ Z.of_N L) by apply bvn_unsigned_bound.
    assert (HjK : j ≤ Z.of_N K) by lia.
    (* The value of the result *)
    transitivity (bv_unsigned (bv_sign_extend (Z.to_N j) (bvn_val b))); [| done].
    rewrite bv_sign_extend_unsigned, bvn_signed_cases. fold L u.
    specialize (Htv ltac:(lia)). rewrite Hlb in Htv. subst t.
    cbn [SmtExp.eval_binop]. rewrite bv_add_unsigned, Hcb.
    assert (H2j : 2 ^ j ≤ bv_modulus K) by (unfold bv_modulus; apply Z.pow_le_mono_r; lia).
    assert (H2L : 2 ^ Z.of_N L ≤ 2 ^ j) by (apply Z.pow_le_mono_r; lia).
    destruct (N.eqb_spec L 0) as [HL0 | HL0].
    + (* An empty bitvector extends to zeros *)
      assert (u = 0) by (rewrite HL0 in Hu; simpl in Hu; lia).
      rewrite HL0. simpl.
      rewrite unsigned_zero. subst u. rewrite H, Z.add_0_r, !bv_wrap_0. done.
    + replace (L =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
      assert (Hh : 2 ^ Z.of_N L = 2 * 2 ^ (Z.of_N L - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
      replace (Z.of_N L =? 0) with false by (symmetry; apply Z.eqb_neq; lia). simpl.
      destruct (Z.leb_spec (2 ^ (Z.of_N L - 1)) u); destruct (Z.ltb_spec u (2 ^ (Z.of_N L - 1))); try lia; simpl.
      * (* Negative: add [2^j - 2^L] *)
        rewrite bv_sub_unsigned, Hmiv, Hmlv, Huli, Hlb by lia.
        rewrite !Z.ones_equiv, bv_wrap_add_idemp_r.
        replace (u + (Z.pred (2 ^ j) - Z.pred (2 ^ Z.of_N L))) with (u - 2 ^ Z.of_N L + 1 * 2 ^ j) by lia.
        rewrite bv_wrap_small by lia.
        unfold bv_wrap, bv_modulus. rewrite Z2N.id by lia.
        apply Z.mod_unique with (-1); lia.
      * (* Non-negative: unchanged *)
        rewrite unsigned_zero, Z.add_0_r. rewrite !bv_wrap_small; [done | | lia].
        unfold bv_modulus. rewrite Z2N.id by lia. lia.
  - done.
  - done.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Truncation keeping the most significant bits *)

Definition tlsb_fast (a : N) (e : exp) (n : N) : exp :=
  if N.eqb n 0 then lit 0 0
  else if N.leb n a then Extract (a - 1) (a - n) a e
  else lit n 0.

Definition tlsb_body (K : N) (v elen : exp) (m : N) : exp :=
  Binop Bvlshr (Sbv_contents v)
    (ucast_int (required_width K) K (Binop Bvsub (Sbv_len v) (len_from_int m elen K))).

Definition gen_truncateLSB := gen_ext tlsb_fast tlsb_body.

Lemma truncateLSB_unsigned (x : bvn) i :
  0 ≤ i ≤ PrimBits.width x →
  bvn_unsigned (PrimBits.vector_truncateLSB x i) = Z.shiftr (bvn_unsigned x) (PrimBits.width x - i).
Proof.
  intros Hi. unfold PrimBits.vector_truncateLSB, PrimBits.subrange, PrimBits.width in *.
  unfold bvn_unsigned at 1. simpl. rewrite bv_extract_unsigned.
  replace (Z.of_N x.(bvn_n) - 1 - (Z.of_N x.(bvn_n) - i) + 1) with i by lia.
  rewrite !Z2N.id by lia. apply bv_wrap_small.
  pose proof (bvn_unsigned_bound x) as Hb. unfold bv_modulus in *.
  rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] |].
  apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
  rewrite <- Z.pow_add_r by lia. rewrite Z2N.id by lia.
  replace (Z.of_N (bvn_n x) - i + i) with (Z.of_N (bvn_n x)) by lia. lia.
Qed.

Theorem gen_truncateLSB_correct : implements truncateLSB_prim gen_truncateLSB.
Proof.
  apply (gen_ext_correct PrimBits.vector_truncateLSB (λ x m, (0 <=? m) && (m <=? PrimBits.width x))).
  - intros x i Hpre. apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1.
    unfold PrimBits.vector_truncateLSB, PrimBits.subrange. simpl. split; [f_equal; lia | lia].
  - intros env a n e1 x Hx. unfold tlsb_fast.
    destruct (N.eqb_spec n 0) as [-> | Hn0].
    { exists (Z_to_bv 0 0). split; [done |]. intros i Hpre Hn.
      rewrite unsigned_zero. destruct (PrimBits.vector_truncateLSB x i) as [k y]. simpl in Hn. subst k.
      unfold bvn_unsigned. simpl. by rewrite bv_unsigned_N_0. }
    destruct (N.leb_spec n a) as [Hle | Hgt].
    + pose proof (eval_extract env e1 (a - 1) (a - n) a x Hx ltac:(lia)) as Ht.
      assert (Hk : (a - 1 - (a - n) + 1 = n)%N) by lia.
      destruct (Bv_cast _ n (bv_extract (a - n) (a - 1 - (a - n) + 1) x) Hk) as (y & Hky & Huy).
      rewrite Hky in Ht. exists y. split; [done |]. intros i Hpre Hn.
      apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1, H2. unfold PrimBits.width in H2. simpl in H2.
      assert (Hin : bvn_n (PrimBits.vector_truncateLSB x i) = Z.to_N i).
      { unfold PrimBits.vector_truncateLSB, PrimBits.subrange. simpl. f_equal. lia. }
      rewrite truncateLSB_unsigned by (unfold PrimBits.width; simpl; lia).
      rewrite Huy, bv_extract_unsigned. unfold PrimBits.width. simpl.
      rewrite Hin in Hn. replace (Z.of_N (a - n)) with (Z.of_N a - i) by lia.
      rewrite Hk. apply bv_wrap_small. split; [apply Z.shiftr_nonneg; apply bv_unsigned_in_range |].
      pose proof (bv_unsigned_in_range a x). unfold bv_modulus in *.
      rewrite Z.shiftr_div_pow2 by lia. apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
      rewrite <- Z.pow_add_r by lia. replace (Z.of_N a - i + Z.of_N n) with (Z.of_N a) by lia.
      unfold bvn_unsigned. simpl. lia.
    + exists (Z_to_bv n 0). split; [done |]. intros i Hpre Hn. exfalso.
      apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1, H2. unfold PrimBits.width in H2. simpl in H2.
      unfold PrimBits.vector_truncateLSB, PrimBits.subrange in Hn. simpl in Hn. lia.
  - intros env K m v elen l c i Hv Hi.
    pose proof (eval_sbv_len env v K l c Hv) as Hl.
    pose proof (eval_sbv_contents env v K l c Hv) as Hc.
    destruct (eval_len_from_int env m elen i K Hi) as (li & Hli & Huli).
    pose proof (eval_binop env Bvsub _ _ _ _ _ Hl Hli) as Hd.
    destruct (eval_ucast_int env _ K _ _ Hd) as (s & Hs & Hus).
    eexists. split; [exact (eval_binop env Bvlshr _ _ K _ _ Hc Hs) |].
    intros b Hlb Hcb Hb Hpre Hgk. apply andb_true_iff in Hpre as [H1 H2]. apply Z.leb_le in H1, H2.
    unfold PrimBits.width in H2.
    rewrite truncateLSB_unsigned by (unfold PrimBits.width; lia). unfold PrimBits.width.
    cbn [SmtExp.eval_binop]. rewrite bv_shiftr_unsigned, Hcb, Hus. cbn [SmtExp.eval_binop].
    rewrite bv_sub_unsigned, Huli, Hlb by lia.
    pose proof (bv_unsigned_in_range _ l) as Hlr. rewrite Hlb in Hlr.
    rewrite (bv_wrap_small (required_width K)) by lia.
    rewrite bv_wrap_small; [done |]. unfold bv_modulus.
    pose proof (Z.pow_gt_lin_r 2 (Z.of_N K) ltac:(lia) ltac:(lia)). lia.
  - done.
  - done.
  - intros x i v H. simpl in H. unfold when in H. case_match; [| discriminate]. by injection H as <-.
Qed.

(** ** Zeros and ones *)

Definition fill_body (ones : bool) (K : N) (e : exp) (m : N) : exp :=
  if ones then mask K (len_from_int m e K) else lit K 0.

Definition gen_fill (ones : bool) : generator := λ cfg cts rt es,
  match cts, es with
  | [ct], [e] =>
      match rt with
      | CT_fbits n => ret (lit n (if ones then -1 else 0))
      | _ =>
          match int_width cfg ct, bits_max cfg rt with
          | Some m, Some K => int_len_result cfg rt K m e (fill_body ones K e m)
          | _, _ => fail "gen_fill"
          end
      end
  | _, _ => fail "gen_fill"
  end.

Definition fill_spec (ones : bool) (i : Z) : bvn := if ones then PrimBits.ones i else PrimBits.zeros i.

Lemma fill_spec_n ones i : bvn_n (fill_spec ones i) = Z.to_N i.
Proof. by destruct ones. Qed.

Lemma fill_spec_unsigned ones i :
  bvn_unsigned (fill_spec ones i) = bv_wrap (Z.to_N i) (if ones then -1 else 0).
Proof.
  destruct ones; unfold fill_spec, PrimBits.ones, PrimBits.zeros, bvn_unsigned; simpl.
  - by rewrite bv_not_unsigned, bv_0_unsigned.
  - by rewrite bv_0_unsigned, bv_wrap_0.
Qed.

Theorem gen_fill_correct p ones :
  p.(prim_args) = [ST_int] →
  p.(prim_ret) = ST_bits →
  (∀ i v, p.(prim_sem) [V_int i] = Some v → 0 ≤ i ∧ v = V_bitvector (fill_spec ones i)) →
  implements p (gen_fill ones).
Proof.
  intros Hargs Hret Hsem.
  eapply implements1; [exact Hargs |].
  intros cfg ct rt e Hcfg H1 Hrt. rewrite Hret in Hrt. apply subtyp_bits_is_bits in Hrt.
  destruct (subtyp_int_width cfg ct H1) as (m & Hm).
  destruct (is_bits_bits_max cfg rt Hrt) as (K & HK).
  assert (Hbody : ∀ env (x : bv m), eval env e = Some (Bv m x) →
    ∃ z : bv K, eval env (fill_body ones K e m) = Some (Bv K z) ∧
      (0 ≤ bv_signed x ≤ Z.of_N K → bv_unsigned z = bv_wrap (Z.to_N (bv_signed x)) (if ones then -1 else 0))).
  { intros env x Hx. destruct ones; unfold fill_body.
    - destruct (eval_len_from_int env m e x K Hx) as (l & Hl & Hul).
      destruct (eval_mask env K _ l Hl) as (z & Hz & Hzv).
      exists z. split; [done |]. intros Hr. rewrite Hzv, Hul by lia.
      rewrite Z.ones_equiv. unfold bv_wrap, bv_modulus. rewrite Z2N.id by lia.
      apply Z.mod_unique with (-1); [| lia].
      left. pose proof (Z.pow_pos_nonneg 2 (bv_signed x) ltac:(lia) ltac:(lia)). lia.
    - exists (Z_to_bv K 0). split; [done |]. intros _. by rewrite unsigned_zero, bv_wrap_0. }
  assert (Hgen :
    ∃ e' cs, int_len_result cfg rt K m e (fill_body ones K e m) = Ok (e', cs) ∧
      (∀ env, has_sort env e (ctyp_sort cfg ct) → result_wf cfg env rt e' cs) ∧
      (∀ env v1 v, arg_ok cfg env ct e v1 → p.(prim_sem) [v1] = Some v → valid rt v →
         result_ok cfg env rt e' cs v)).
  { destruct (int_len_result_total cfg rt K m e (fill_body ones K e m) Hrt) as (e' & cs & Hg & Hwf).
    exists e', cs. split; [done |]. split.
    - intros env Hs. destruct (int_has_sort cfg env ct m e Hm Hs) as (x & Hx).
      destruct (Hbody env x Hx) as (z & Hz & _). eapply Hwf; [exact Hx | by eexists].
    - intros env a v Ha Hs Hv.
      destruct (int_arg cfg env ct m e a Hm Ha) as (i & x & -> & Hx & Hsx & _).
      destruct (Hsem _ _ Hs) as (Hi & ->).
      destruct (Hbody env x Hx) as (z & Hz & Hzv).
      eapply int_len_result_ok; [done | done | | exact Hg | exact Hx | | by eexists | | done].
      + intros n Hn. rewrite HK in Hn. injection Hn as <-. lia.
      + rewrite fill_spec_n, Hsx. lia.
      + intros Hle. rewrite fill_spec_n in Hle. exists z. split; [done |].
        rewrite Hzv, fill_spec_unsigned, Hsx by lia. done. }
  unfold gen_fill. destruct rt; try discriminate; try (rewrite Hm, HK; exact Hgen).
  do 2 eexists. split; [reflexivity |]. split; [intros env _; eapply fbits_wf; apply eval_lit_Z |].
  intros env a v Ha Hs Hv.
  destruct (int_arg cfg env ct m e a Hm Ha) as (i & x & -> & _).
  destruct (Hsem _ _ Hs) as (Hi & ->). simpl in Hv. rewrite fill_spec_n in Hv.
  eapply fbits_ok; [apply eval_lit_Z | | by rewrite fill_spec_n].
  rewrite fill_spec_unsigned, Z_to_bv_unsigned, Hv. done.
Qed.

Definition gen_zeros := gen_fill false.
Definition gen_ones := gen_fill true.

Theorem gen_zeros_correct : implements zeros_prim gen_zeros.
Proof.
  apply gen_fill_correct; [done | done |].
  intros i v H. simpl in H. unfold when in H. destruct (Z.leb_spec 0 i); [| discriminate].
  injection H as <-. split; [lia | done].
Qed.

Theorem gen_ones_correct : implements ones_prim gen_ones.
Proof.
  apply gen_fill_correct; [done | done |].
  intros i v H. simpl in H. unfold when in H. destruct (Z.leb_spec 0 i); [| discriminate].
  injection H as <-. split; [lia | done].
Qed.

(** ** Append *)

Definition append_body (K : N) (v1 v2 : exp) : exp :=
  Sbv_mk (Binop Bvadd (Sbv_len v1) (Sbv_len v2))
         (Binop Bvor (Binop Bvshl (Sbv_contents v1) (ucast_int (required_width K) K (Sbv_len v2)))
                     (Sbv_contents v2)).

Definition gen_append : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] =>
      match ct1, ct2, rt with
      | CT_fbits a, CT_fbits b, CT_fbits n =>
          if N.eqb (a + b) n then ret (Concat e1 e2) else ret (lit n 0)
      | _, _, _ =>
          match bits_max cfg ct1, bits_max cfg ct2 with
          | Some k1, Some k2 =>
              let K := (k1 + k2)%N in
              let* v1 := view cfg ct1 K e1 in
              let* v2 := view cfg ct2 K e2 in
              project cfg K rt (append_body K v1 v2)
          | _, _ => fail "gen_append"
          end
      end
  | _, _ => fail "gen_append"
  end.

Lemma append_unsigned (x y : bvn) :
  bvn_unsigned (PrimBits.append x y) = Z.lor (Z.shiftl (bvn_unsigned x) (Z.of_N y.(bvn_n))) (bvn_unsigned y).
Proof. unfold PrimBits.append, bvn_unsigned. simpl. by rewrite bv_concat_unsigned. Qed.

Lemma eval_append_body env K v1 v2 l1 l2 (c1 c2 : bv K) :
  eval env v1 = Some (Sbv K l1 c1) →
  eval env v2 = Some (Sbv K l2 c2) →
  ∃ l r, eval env (append_body K v1 v2) = Some (Sbv K l r) ∧
    (bv_unsigned l1 + bv_unsigned l2 ≤ Z.of_N K → 0 ≤ bv_unsigned c1 < 2 ^ bv_unsigned l1 →
     bv_unsigned l = bv_unsigned l1 + bv_unsigned l2 ∧
     bv_unsigned r = Z.lor (Z.shiftl (bv_unsigned c1) (bv_unsigned l2)) (bv_unsigned c2)).
Proof.
  intros H1 H2.
  pose proof (eval_sbv_len env v1 K l1 c1 H1) as Hl1.
  pose proof (eval_sbv_len env v2 K l2 c2 H2) as Hl2.
  pose proof (eval_binop env Bvadd _ _ _ _ _ Hl1 Hl2) as Hl.
  destruct (eval_ucast_int env _ K _ _ Hl2) as (a & Ha & Hua).
  pose proof (eval_binop env Bvshl _ _ K _ _ (eval_sbv_contents env v1 K l1 c1 H1) Ha) as Hsh.
  pose proof (eval_binop env Bvor _ _ K _ _ Hsh (eval_sbv_contents env v2 K l2 c2 H2)) as Hor.
  destruct (eval_sbv_mk env _ _ K _ _ _ Hor Hl eq_refl) as (l & Hm & Hul).
  exists l, (SmtExp.eval_binop Bvor (SmtExp.eval_binop Bvshl c1 a) c2). split; [exact Hm |].
  intros Hle Hc1.
  pose proof (bv_unsigned_in_range _ l1). pose proof (bv_unsigned_in_range _ l2).
  assert (HK : Z.of_N K < bv_modulus (required_width K)).
  { unfold required_width, bv_modulus. pose proof (N.size_gt K) as Hs. apply N2Z.inj_lt in Hs.
    rewrite N2Z.inj_pow in Hs. rewrite N2Z.inj_add, Z.pow_add_r by lia. lia. }
  split.
  - rewrite Hul. cbn [SmtExp.eval_binop]. rewrite bv_add_unsigned. apply bv_wrap_small. lia.
  - cbn [SmtExp.eval_binop]. rewrite bv_or_unsigned, bv_shiftl_unsigned, Hua.
    assert (HKm : Z.of_N K < bv_modulus K).
    { unfold bv_modulus. apply Z.pow_gt_lin_r; lia. }
    rewrite (bv_wrap_small K (bv_unsigned l2)) by lia.
    rewrite bv_wrap_small; [done |].
    rewrite Z.shiftl_mul_pow2 by lia. split; [lia |].
    assert (2 ^ bv_unsigned l1 * 2 ^ bv_unsigned l2 ≤ bv_modulus K).
    { rewrite <- Z.pow_add_r by lia. unfold bv_modulus. apply Z.pow_le_mono_r; lia. }
    assert (0 < 2 ^ bv_unsigned l2) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Theorem gen_append_correct_gen p :
  p.(prim_args) = [ST_bits; ST_bits] →
  p.(prim_ret) = ST_bits →
  (∀ x y v, p.(prim_sem) [V_bitvector x; V_bitvector y] = Some v → v = V_bitvector (PrimBits.append x y)) →
  implements p gen_append.
Proof.
  intros Hargs Hret Hsem.
  eapply implements2; [exact Hargs |].
  intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
  apply subtyp_bits_is_bits in H1, H2, Hrt.
  destruct (is_bits_bits_max cfg ct1 H1) as (k1 & Hk1).
  destruct (is_bits_bits_max cfg ct2 H2) as (k2 & Hk2).
  set (K := (k1 + k2)%N).
  assert (Hgen :
    ∃ e cs, (let* v1 := view cfg ct1 K e1 in let* v2 := view cfg ct2 K e2 in
             project cfg K rt (append_body K v1 v2)) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              result_wf cfg env rt e cs) ∧
      (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
         p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
  { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
    destruct (view_total cfg ct2 K e2 H2) as (v2 & Hv2 & _).
    destruct (project_total cfg K rt (append_body K v1 v2) Hrt) as (e & cs & Hp & Hpwf).
    exists e, cs. rewrite Hv1, bind_Ok_nil, Hv2, bind_Ok_nil. split; [done |]. split.
    - intros env Hs1 Hs2. apply Hpwf.
      destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
      destruct (view_sort cfg env ct2 K e2 v2 H2 Hv2 Hs2) as (l2 & c2 & He2).
      destruct (eval_append_body env K v1 v2 l1 l2 c1 c2 He1 He2) as (l & r & Hr & _). by eexists.
    - intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite Hk1 in Hn; injection Hn as <-; lia) Ha1)
        as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
      destruct (view_arg cfg env ct2 K e2 a2 Hcfg H2 ltac:(intros ? Hn; rewrite Hk2 in Hn; injection Hn as <-; lia) Ha2)
        as (v2' & y & l2 & c2 & Hv2' & -> & He2 & Hl2 & Hc2 & Hy).
      rewrite Hv1 in Hv1'. injection Hv1' as <-. rewrite Hv2 in Hv2'. injection Hv2' as <-.
      pose proof (bits_max_bound cfg env ct1 k1 e1 x Hk1 Ha1) as Hb1.
      pose proof (bits_max_bound cfg env ct2 k2 e2 y Hk2 Ha2) as Hb2.
      rewrite (Hsem _ _ _ Hs) in Hv |- *.
      destruct (eval_append_body env K v1 v2 l1 l2 c1 c2 He1 He2) as (l & r & Hr & Hlr).
      destruct Hlr as (Hul & Hur); [lia | rewrite Hc1, Hl1; apply bvn_unsigned_bound |].
      eapply project_ok; [done | done | exact Hp | exact Hr | | | | done].
      + rewrite Hul, Hl1, Hl2. simpl. lia.
      + rewrite Hur, append_unsigned, Hc1, Hc2, Hl2. done.
      + simpl. lia. }
  unfold gen_append.
  destruct ct1; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
  all: destruct ct2; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
  all: destruct rt; try discriminate; try (rewrite Hk1, Hk2; exact Hgen).
  destruct (N.eqb_spec (n + n0) n1) as [<- | Hne].
  - do 2 eexists. split; [reflexivity |]. split.
    + intros env Hs1 Hs2. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx). destruct (has_sort_bv _ _ _ Hs2) as (y & Hy).
      split; [| constructor]. eexists. split; [simpl; rewrite Hx, Hy; reflexivity | done].
    + intros env a1 a2 v Ha1 Ha2 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
      rewrite (Hsem _ _ _ Hs) in Hv |- *.
      eapply fbits_ok; [simpl; rewrite Hx, Hy; reflexivity | | done].
      rewrite append_unsigned. simpl. by rewrite bv_concat_unsigned.
  - do 2 eexists. split; [reflexivity |]. split; [intros env _ _; eapply fbits_wf; apply eval_lit_Z |].
    intros env a1 a2 v Ha1 Ha2 Hs Hv.
    destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->). destruct (fbits_value _ _ _ _ _ Ha2) as (y & Hy & ->).
    rewrite (Hsem _ _ _ Hs) in Hv. simpl in Hv. lia.
Qed.

Theorem gen_append_correct : implements append_prim gen_append.
Proof. apply gen_append_correct_gen; [done | done |]. intros x y v H. simpl in H. by injection H as <-. Qed.

Theorem gen_append_64_correct : implements append_64_prim gen_append.
Proof.
  apply gen_append_correct_gen; [done | done |].
  intros x y v H. simpl in H. unfold when in H. case_match; [by injection H as <- | discriminate].
Qed.
