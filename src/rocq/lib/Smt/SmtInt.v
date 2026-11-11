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

(** * Verified SMT generation for integer primitives

Every integer argument, whatever its [ctyp], is a bitvector of width
[int_width ct] holding its two's complement encoding. [cast_int m n e]
converts such a bitvector from width [m] to width [n], modulo [2^n].

Integer operations use one of three schemes:

- If every argument is a [CT_constant], the result is computed now and
  converted into the return type with [resize].

- If the return type is [CT_fint n] and the operation is a ring
  operation (addition, subtraction, negation, multiplication), it is
  computed directly at width [n]. Arithmetic modulo [2^n] gives the
  right answer, as the return type guarantees the result fits.

- Otherwise every argument is cast to a working width at which the
  operation cannot overflow, the operation is applied, and the result
  is converted into the return type with [resize]. Only that [resize]
  can emit an overflow check, and as [resize] is exact, the checks fire
  exactly when the result does not fit.

Comparisons cast both arguments to the larger width and compare. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import micromega.Lia.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require PrimInt.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtEval.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.
From Sail Require Import Smt.SmtSpec.
From Sail Require Import Smt.SmtResize.

Open Scope Z_scope.
Open Scope gen_scope.

(** ** Arithmetic modulo [2^n] *)

Lemma bv_wrap_signed n (x : bv n) : bv_wrap n (bv_signed x) = bv_unsigned x.
Proof.
  unfold bv_signed, bv_swrap. rewrite bv_wrap_sub_idemp_l.
  replace (bv_unsigned x + bv_half_modulus n - bv_half_modulus n) with (bv_unsigned x) by lia.
  apply bv_wrap_bv_unsigned.
Qed.

Lemma bv_swrap_congr n a b : bv_wrap n a = bv_wrap n b → bv_swrap n a = bv_swrap n b.
Proof.
  intros H. unfold bv_swrap.
  by rewrite <- (bv_wrap_add_idemp_l n a), H, bv_wrap_add_idemp_l.
Qed.

Lemma bv_swrap_0_width z : bv_swrap 0 z = 0.
Proof.
  unfold bv_swrap. rewrite bv_half_modulus_0.
  unfold bv_wrap, bv_modulus. simpl. rewrite Z.mod_1_r. lia.
Qed.

(** ** Casting between widths *)

Definition cast_int (m n : N) (e : exp) : exp :=
  if N.eqb m n then e
  else if N.ltb m n then SignExtend n (n - m) e
  else if N.eqb n 0 then lit 0 0
  else Extract (n - 1) 0 m e.

Lemma eval_cast_int env m n e (x : bv m) :
  eval env e = Some (Bv m x) →
  ∃ y : bv n, eval env (cast_int m n e) = Some (Bv n y) ∧ bv_signed y = bv_swrap n (bv_signed x).
Proof.
  intros He. unfold cast_int.
  destruct (N.eqb_spec m n) as [<- | Hmn].
  { exists x. split; [done |]. by rewrite bv_swrap_bv_signed. }
  destruct (N.ltb_spec m n) as [Hlt | Hge].
  { destruct (eval_sign_extend env e n (n - m) m x He) as (y & Hy & Hsy); [lia |].
    exists y. split; [done |]. rewrite Hsy.
    destruct (decide (m = 0%N)) as [-> | Hm0].
    - by rewrite bv_signed_N_0, bv_swrap_0.
    - symmetry. apply bv_swrap_small.
      pose proof (bv_signed_in_range m x Hm0). pose proof (bv_half_modulus_le_mono m n ltac:(lia)). lia. }
  destruct (N.eqb_spec n 0) as [-> | Hn0].
  { exists (Z_to_bv 0 0). split; [done |]. by rewrite bv_signed_N_0, bv_swrap_0_width. }
  pose proof (eval_extract env e (n - 1) 0 m x He ltac:(lia)) as Ht.
  assert (Hk : (n - 1 - 0 + 1 = n)%N) by lia.
  destruct (Bv_cast _ n (bv_extract 0 (n - 1 - 0 + 1) x) Hk) as (y & Hky & Huy).
  rewrite Hky in Ht. exists y. split; [done |].
  rewrite (bv_signed_width_eq n _ y (bv_extract 0 (n - 1 - 0 + 1) x)) by (done || lia).
  rewrite bv_signed_extract_low by lia. by rewrite Hk.
Qed.

(** Casting to a width that can hold the value preserves it. *)
Lemma eval_cast_int_range env m n e (x : bv m) :
  eval env e = Some (Bv m x) →
  in_signed_range n (bv_signed x) →
  ∃ y : bv n, eval env (cast_int m n e) = Some (Bv n y) ∧ bv_signed y = bv_signed x.
Proof.
  intros He Hr. destruct (eval_cast_int env m n e x He) as (y & Hy & Hs).
  exists y. split; [done |]. rewrite Hs. by apply bv_swrap_small.
Qed.

(** ** Arguments and results *)

(** Every argument of an integer type is a bitvector of its [int_width]. *)
Lemma int_has_sort cfg env ct n e :
  int_width cfg ct = Some n →
  has_sort env e (ctyp_sort cfg ct) →
  ∃ x : bv n, eval env e = Some (Bv n x).
Proof. intros Hn Hs. rewrite (int_width_sort _ _ _ Hn) in Hs. by apply has_sort_bv. Qed.

Lemma fint_arg_ok cfg env w e (z : bv w) r :
  eval env e = Some (Bv w z) →
  bv_signed z = r →
  in_signed_range w r →
  arg_ok cfg env (CT_fint w) e (V_int r).
Proof.
  intros He Hz Hr. eapply int_result; [reflexivity | done | done |].
  by eapply int_fits.
Qed.

Lemma const_arg_ok cfg env r :
  arg_ok cfg env (CT_constant r) (lit (signed_width r) r) (V_int r).
Proof.
  eapply int_result; [reflexivity | apply eval_lit_Z | apply lit_signed, signed_width_in_range |].
  split; [done | exact I].
Qed.

Lemma in_signed_range_signed n (x : bv n) : n ≠ 0%N → in_signed_range n (bv_signed x).
Proof. apply bv_signed_in_range. Qed.

Lemma int_width_is_int cfg ct n : int_width cfg ct = Some n → subtyp ct ST_int.
Proof. destruct ct; simpl; done. Qed.

Lemma subtyp_int_width cfg ct : subtyp ct ST_int → ∃ n, int_width cfg ct = Some n.
Proof. destruct ct; simpl; try done; eauto. Qed.

(** ** Binary operations *)

(** [op] implements [f] at every width [w], modulo [2^w]. *)
Definition op2_spec (f : Z → Z → Z) (op : N → exp → exp → exp) : Prop :=
  ∀ env w e1 e2 (x y : bv w),
    eval env e1 = Some (Bv w x) →
    eval env e2 = Some (Bv w y) →
    ∃ z : bv w, eval env (op w e1 e2) = Some (Bv w z) ∧
                bv_signed z = bv_swrap w (f (bv_signed x) (bv_signed y)).

(** [f] is a ring operation: it is well defined modulo [2^n]. *)
Definition ring2 (f : Z → Z → Z) : Prop :=
  ∀ n a b, bv_swrap n (f (bv_swrap n a) (bv_swrap n b)) = bv_swrap n (f a b).

(** [wfn m1 m2] is a width at which [f] cannot overflow. *)
Definition width2_spec (f : Z → Z → Z) (wfn : N → N → N) : Prop :=
  ∀ m1 m2 a b,
    (m1 ≤ wfn m1 m2)%N ∧ (m2 ≤ wfn m1 m2)%N ∧
    (in_signed_range m1 a → in_signed_range m2 b → in_signed_range (wfn m1 m2) (f a b)).

Section int2.
  Context (f : Z → Z → Z) (op : N → exp → exp → exp) (wfn : N → N → N) (ring : bool).

  Definition gen_int2 : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match int_width cfg ct1, int_width cfg ct2 with
        | Some m1, Some m2 =>
            match ct1, ct2, rt with
            | CT_constant c1, CT_constant c2, _ =>
                let r := f c1 c2 in resize cfg (CT_constant r) rt (lit (signed_width r) r)
            | _, _, CT_fint n =>
                if ring then ret (op n (cast_int m1 n e1) (cast_int m2 n e2))
                else
                  let w := wfn m1 m2 in
                  resize cfg (CT_fint w) rt (op w (cast_int m1 w e1) (cast_int m2 w e2))
            | _, _, _ =>
                let w := wfn m1 m2 in
                resize cfg (CT_fint w) rt (op w (cast_int m1 w e1) (cast_int m2 w e2))
            end
        | _, _ => fail "gen_int2"
        end
    | _, _ => fail "gen_int2"
    end.

  Context (Hop : op2_spec f op) (Hw : width2_spec f wfn) (Hring : ring = true → ring2 f).

  (** The working-width path. *)
  Lemma gen_int2_wide cfg ct1 ct2 rt e1 e2 m1 m2 :
    config_wf cfg →
    int_width cfg ct1 = Some m1 → int_width cfg ct2 = Some m2 → subtyp rt ST_int →
    let w := wfn m1 m2 in
    ∃ e cs, resize cfg (CT_fint w) rt (op w (cast_int m1 w e1) (cast_int m2 w e2)) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              result_wf cfg env rt e cs) ∧
      (∀ env i1 i2,
         arg_ok cfg env ct1 e1 (V_int i1) → arg_ok cfg env ct2 e2 (V_int i2) →
         valid rt (V_int (f i1 i2)) →
         result_ok cfg env rt e cs (V_int (f i1 i2))).
  Proof.
    intros Hcfg Hm1 Hm2 Hrt w.
    destruct (resize_total cfg (CT_fint w) rt ST_int (op w (cast_int m1 w e1) (cast_int m2 w e2)) I Hrt)
      as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1 Hs2. apply Hwf.
      destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs1) as (x & Hx).
      destruct (int_has_sort cfg env ct2 m2 e2 Hm2 Hs2) as (y & Hy).
      destruct (eval_cast_int env m1 w e1 x Hx) as (x' & Hx' & _).
      destruct (eval_cast_int env m2 w e2 y Hy) as (y' & Hy' & _).
      destruct (Hop env w _ _ x' y' Hx' Hy') as (z & Hz & _).
      by eexists.
    - intros env i1 i2 Ha1 Ha2 Hv.
      destruct (int_arg cfg env ct1 m1 e1 _ Hm1 Ha1) as (? & x & [= <-] & Hx & Hsx & _ & Hr1).
      destruct (int_arg cfg env ct2 m2 e2 _ Hm2 Ha2) as (? & y & [= <-] & Hy & Hsy & _ & Hr2).
      destruct (Hw m1 m2 i1 i2) as (Hle1 & Hle2 & Hr).
      destruct (eval_cast_int_range env m1 w e1 x Hx) as (x' & Hx' & Hsx');
        [subst; eapply in_signed_range_mono; [exact Hle1 | done] |].
      destruct (eval_cast_int_range env m2 w e2 y Hy) as (y' & Hy' & Hsy');
        [subst; eapply in_signed_range_mono; [exact Hle2 | done] |].
      destruct (Hop env w _ _ x' y' Hx' Hy') as (z & Hz & Hsz).
      rewrite Hsx', Hsy', Hsx, Hsy in Hsz.
      eapply (resize_ok cfg env (CT_fint w) rt ST_int); [done | done | done | exact Hg | | done].
      eapply fint_arg_ok; [exact Hz | | by apply Hr].
      rewrite Hsz. apply bv_swrap_small. by apply Hr.
  Qed.

  Theorem gen_int2_correct p :
    p.(prim_args) = [ST_int; ST_int] →
    p.(prim_ret) = ST_int →
    (∀ a b v, p.(prim_sem) [V_int a; V_int b] = Some v → v = V_int (f a b)) →
    implements p gen_int2.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    destruct (subtyp_int_width cfg ct1 H1) as (m1 & Hm1).
    destruct (subtyp_int_width cfg ct2 H2) as (m2 & Hm2).
    (* Arguments are integers *)
    assert (Hval : ∀ env v1 v2 v,
      arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 → p.(prim_sem) [v1; v2] = Some v →
      ∃ i1 i2, v1 = V_int i1 ∧ v2 = V_int i2 ∧ v = V_int (f i1 i2)).
    { intros env v1 v2 v Ha1 Ha2 Hs.
      destruct (int_arg cfg env ct1 m1 e1 v1 Hm1 Ha1) as (i1 & ? & -> & _).
      destruct (int_arg cfg env ct2 m2 e2 v2 Hm2 Ha2) as (i2 & ? & -> & _).
      exists i1, i2. eauto. }
    pose proof (gen_int2_wide cfg ct1 ct2 rt e1 e2 m1 m2 Hcfg Hm1 Hm2 Hrt) as Hwide.
    unfold gen_int2. rewrite Hm1, Hm2.
    (* Both constants: fold *)
    assert (Hfold : ∀ c1 c2, ct1 = CT_constant c1 → ct2 = CT_constant c2 →
      ∃ e cs, resize cfg (CT_constant (f c1 c2)) rt (lit (signed_width (f c1 c2)) (f c1 c2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { intros c1 c2 -> ->.
      destruct (resize_total cfg (CT_constant (f c1 c2)) rt ST_int (lit (signed_width (f c1 c2)) (f c1 c2)) I Hrt)
        as (e & cs & Hg & Hwf).
      exists e, cs. split; [done |]. split.
      - intros env _ _. apply Hwf. by eapply has_sort_Bv; [apply eval_lit_Z |].
      - intros env v1 v2 v Ha1 Ha2 Hs Hv.
        destruct (Hval env v1 v2 v Ha1 Ha2 Hs) as (i1 & i2 & -> & -> & ->).
        destruct Ha1 as (? & _ & [[Hc1 _] _]), Ha2 as (? & _ & [[Hc2 _] _]). simpl in Hc1, Hc2. subst.
        eapply (resize_ok cfg env (CT_constant (f c1 c2)) rt ST_int); [done | done | done | exact Hg | | done].
        apply const_arg_ok. }
    (* The working-width path, as a generator result *)
    assert (Hwide' :
      let w := wfn m1 m2 in
      ∃ e cs, resize cfg (CT_fint w) rt (op w (cast_int m1 w e1) (cast_int m2 w e2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { destruct Hwide as (e & cs & Hg & Hwf & Hok). exists e, cs. split; [done |]. split; [done |].
      intros env v1 v2 v Ha1 Ha2 Hs Hv.
      destruct (Hval env v1 v2 v Ha1 Ha2 Hs) as (i1 & i2 & -> & -> & ->). by apply Hok. }
    (* The ring path *)
    assert (Hringp : ∀ n, rt = CT_fint n → ring = true →
      ∃ e cs, ret (op n (cast_int m1 n e1) (cast_int m2 n e2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env rt e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
    { intros n -> Hr. do 2 eexists. split; [reflexivity |]. split.
      - intros env Hs1 Hs2. split; [| constructor].
        destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs1) as (x & Hx).
        destruct (int_has_sort cfg env ct2 m2 e2 Hm2 Hs2) as (y & Hy).
        destruct (eval_cast_int env m1 n e1 x Hx) as (x' & Hx' & _).
        destruct (eval_cast_int env m2 n e2 y Hy) as (y' & Hy' & _).
        destruct (Hop env n _ _ x' y' Hx' Hy') as (z & Hz & _).
        by eexists.
      - intros env v1 v2 v Ha1 Ha2 Hs Hv.
        destruct (Hval env v1 v2 v Ha1 Ha2 Hs) as (i1 & i2 & -> & -> & ->).
        destruct (int_arg cfg env ct1 m1 e1 _ Hm1 Ha1) as (? & x & [= <-] & Hx & Hsx & _).
        destruct (int_arg cfg env ct2 m2 e2 _ Hm2 Ha2) as (? & y & [= <-] & Hy & Hsy & _).
        destruct (eval_cast_int env m1 n e1 x Hx) as (x' & Hx' & Hsx').
        destruct (eval_cast_int env m2 n e2 y Hy) as (y' & Hy' & Hsy').
        destruct (Hop env n _ _ x' y' Hx' Hy') as (z & Hz & Hsz).
        rewrite Hsx', Hsy', Hsx, Hsy, (Hring Hr) in Hsz.
        apply result_ok_no_checks; [| done]. intros _.
        eapply int_result; [reflexivity | exact Hz | | by eapply int_fits].
        rewrite Hsz. by apply bv_swrap_small. }
    destruct ct1, ct2; try discriminate; try (by apply Hfold);
      destruct rt; try contradiction; try exact Hwide';
      destruct ring eqn:Hr; try exact Hwide'; by apply Hringp.
  Qed.
End int2.

(** ** Unary operations *)

Definition op1_spec (f : Z → Z) (op : N → exp → exp) : Prop :=
  ∀ env w e (x : bv w),
    eval env e = Some (Bv w x) →
    ∃ z : bv w, eval env (op w e) = Some (Bv w z) ∧ bv_signed z = bv_swrap w (f (bv_signed x)).

Definition ring1 (f : Z → Z) : Prop :=
  ∀ n a, bv_swrap n (f (bv_swrap n a)) = bv_swrap n (f a).

Definition width1_spec (f : Z → Z) (wfn : N → N) : Prop :=
  ∀ m a, (m ≤ wfn m)%N ∧ (in_signed_range m a → in_signed_range (wfn m) (f a)).

Section int1.
  Context (f : Z → Z) (op : N → exp → exp) (wfn : N → N) (ring : bool).

  Definition gen_int1 : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1], [e1] =>
        match int_width cfg ct1 with
        | Some m =>
            match ct1, rt with
            | CT_constant c, _ =>
                let r := f c in resize cfg (CT_constant r) rt (lit (signed_width r) r)
            | _, CT_fint n =>
                if ring then ret (op n (cast_int m n e1))
                else let w := wfn m in resize cfg (CT_fint w) rt (op w (cast_int m w e1))
            | _, _ =>
                let w := wfn m in resize cfg (CT_fint w) rt (op w (cast_int m w e1))
            end
        | None => fail "gen_int1"
        end
    | _, _ => fail "gen_int1"
    end.

  Context (Hop : op1_spec f op) (Hw : width1_spec f wfn) (Hring : ring = true → ring1 f).

  Theorem gen_int1_correct p :
    p.(prim_args) = [ST_int] →
    p.(prim_ret) = ST_int →
    (∀ a v, p.(prim_sem) [V_int a] = Some v → v = V_int (f a)) →
    implements p gen_int1.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements1; [exact Hargs |].
    intros cfg ct1 rt e1 Hcfg H1 Hrt. rewrite Hret in Hrt.
    destruct (subtyp_int_width cfg ct1 H1) as (m & Hm).
    assert (Hval : ∀ env v1 v, arg_ok cfg env ct1 e1 v1 → p.(prim_sem) [v1] = Some v →
      ∃ i, v1 = V_int i ∧ v = V_int (f i)).
    { intros env v1 v Ha Hs. destruct (int_arg cfg env ct1 m e1 v1 Hm Ha) as (i & ? & -> & _). eauto. }
    unfold gen_int1. rewrite Hm.
    (* The working-width path *)
    assert (Hwide :
      let w := wfn m in
      ∃ e cs, resize cfg (CT_fint w) rt (op w (cast_int m w e1)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
        (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → p.(prim_sem) [v1] = Some v → valid rt v →
           result_ok cfg env rt e cs v)).
    { intros w.
      destruct (resize_total cfg (CT_fint w) rt ST_int (op w (cast_int m w e1)) I Hrt) as (e & cs & Hg & Hwf).
      exists e, cs. split; [done |]. split.
      - intros env Hs. apply Hwf.
        destruct (int_has_sort cfg env ct1 m e1 Hm Hs) as (x & Hx).
        destruct (eval_cast_int env m w e1 x Hx) as (x' & Hx' & _).
        destruct (Hop env w _ x' Hx') as (z & Hz & _). by eexists.
      - intros env v1 v Ha Hs Hv.
        destruct (Hval env v1 v Ha Hs) as (i & -> & ->).
        destruct (int_arg cfg env ct1 m e1 _ Hm Ha) as (? & x & [= <-] & Hx & Hsx & _ & Hr).
        destruct (Hw m i) as (Hle & Hfr).
        destruct (eval_cast_int_range env m w e1 x Hx) as (x' & Hx' & Hsx');
          [subst; eapply in_signed_range_mono; [exact Hle | done] |].
        destruct (Hop env w _ x' Hx') as (z & Hz & Hsz). rewrite Hsx', Hsx in Hsz.
        eapply (resize_ok cfg env (CT_fint w) rt ST_int); [done | done | done | exact Hg | | done].
        eapply fint_arg_ok; [exact Hz | | by apply Hfr].
        rewrite Hsz. apply bv_swrap_small. by apply Hfr. }
    (* The ring path *)
    assert (Hringp : ∀ n, rt = CT_fint n → ring = true →
      ∃ e cs, ret (op n (cast_int m n e1)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
        (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → p.(prim_sem) [v1] = Some v → valid rt v →
           result_ok cfg env rt e cs v)).
    { intros n -> Hr. do 2 eexists. split; [reflexivity |]. split.
      - intros env Hs. split; [| constructor].
        destruct (int_has_sort cfg env ct1 m e1 Hm Hs) as (x & Hx).
        destruct (eval_cast_int env m n e1 x Hx) as (x' & Hx' & _).
        destruct (Hop env n _ x' Hx') as (z & Hz & _). by eexists.
      - intros env v1 v Ha Hs Hv.
        destruct (Hval env v1 v Ha Hs) as (i & -> & ->).
        destruct (int_arg cfg env ct1 m e1 _ Hm Ha) as (? & x & [= <-] & Hx & Hsx & _).
        destruct (eval_cast_int env m n e1 x Hx) as (x' & Hx' & Hsx').
        destruct (Hop env n _ x' Hx') as (z & Hz & Hsz).
        rewrite Hsx', Hsx, (Hring Hr) in Hsz.
        apply result_ok_no_checks; [| done]. intros _.
        eapply int_result; [reflexivity | exact Hz | | by eapply int_fits].
        rewrite Hsz. by apply bv_swrap_small. }
    destruct ct1; try discriminate.
    (* Constant: fold *)
    3: { destruct (resize_total cfg (CT_constant (f c)) rt ST_int (lit (signed_width (f c)) (f c)) I Hrt)
           as (e & cs & Hg & Hwf).
         exists e, cs. split; [done |]. split.
         - intros env _. apply Hwf. by eapply has_sort_Bv; [apply eval_lit_Z |].
         - intros env v1 v Ha Hs Hv.
           destruct (Hval env v1 v Ha Hs) as (i & -> & ->).
           destruct Ha as (? & _ & [[Hc _] _]). simpl in Hc. subst.
           eapply (resize_ok cfg env (CT_constant (f c)) rt ST_int); [done | done | done | exact Hg | | done].
           apply const_arg_ok. }
    all: destruct rt; try contradiction; try exact Hwide; destruct ring eqn:Hr; try exact Hwide; by apply Hringp.
  Qed.
End int1.

(** ** Comparisons *)

Definition cmp_spec (f : Z → Z → bool) (op : exp → exp → exp) : Prop :=
  ∀ env w e1 e2 (x y : bv w),
    eval env e1 = Some (Bv w x) →
    eval env e2 = Some (Bv w y) →
    eval env (op e1 e2) = Some (Bool (f (bv_signed x) (bv_signed y))).

Section int_cmp.
  Context (f : Z → Z → bool) (op : exp → exp → exp).

  Definition gen_int_cmp : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1; ct2], [e1; e2] =>
        match int_width cfg ct1, int_width cfg ct2 with
        | Some m1, Some m2 =>
            match ct1, ct2 with
            | CT_constant c1, CT_constant c2 => ret (Bool_lit (f c1 c2))
            | _, _ => let w := N.max m1 m2 in ret (op (cast_int m1 w e1) (cast_int m2 w e2))
            end
        | _, _ => fail "gen_int_cmp"
        end
    | _, _ => fail "gen_int_cmp"
    end.

  Context (Hop : cmp_spec f op).

  Theorem gen_int_cmp_correct p :
    p.(prim_args) = [ST_int; ST_int] →
    p.(prim_ret) = ST_bool →
    (∀ a b v, p.(prim_sem) [V_int a; V_int b] = Some v → v = V_bool (f a b)) →
    implements p gen_int_cmp.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements2; [exact Hargs |].
    intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
    destruct rt; try contradiction.
    destruct (subtyp_int_width cfg ct1 H1) as (m1 & Hm1).
    destruct (subtyp_int_width cfg ct2 H2) as (m2 & Hm2).
    assert (Hval : ∀ env v1 v2 v,
      arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 → p.(prim_sem) [v1; v2] = Some v →
      ∃ i1 i2, v1 = V_int i1 ∧ v2 = V_int i2 ∧ v = V_bool (f i1 i2)).
    { intros env v1 v2 v Ha1 Ha2 Hs.
      destruct (int_arg cfg env ct1 m1 e1 v1 Hm1 Ha1) as (i1 & ? & -> & _).
      destruct (int_arg cfg env ct2 m2 e2 v2 Hm2 Ha2) as (i2 & ? & -> & _).
      exists i1, i2. eauto. }
    assert (Hbool : ∀ env e b, eval env e = Some (Bool b) →
      ∃ s, eval env e = Some s ∧ repr cfg CT_bool s (V_bool b)).
    { intros env e b He. exists (Bool b). split; [done |]. split; [split; exact I | done]. }
    (* The general path *)
    assert (Hgen : let w := N.max m1 m2 in
      ∃ e cs, ret (op (cast_int m1 w e1) (cast_int m2 w e2)) = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
                result_wf cfg env CT_bool e cs) ∧
        (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
           p.(prim_sem) [v1; v2] = Some v → valid CT_bool v → result_ok cfg env CT_bool e cs v)).
    { intros w. do 2 eexists. split; [reflexivity |]. split.
      - intros env Hs1 Hs2. split; [| constructor].
        destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs1) as (x & Hx).
        destruct (int_has_sort cfg env ct2 m2 e2 Hm2 Hs2) as (y & Hy).
        destruct (eval_cast_int env m1 w e1 x Hx) as (x' & Hx' & _).
        destruct (eval_cast_int env m2 w e2 y Hy) as (y' & Hy' & _).
        eexists. split; [exact (Hop env w _ _ x' y' Hx' Hy') | done].
      - intros env v1 v2 v Ha1 Ha2 Hs Hv.
        destruct (Hval env v1 v2 v Ha1 Ha2 Hs) as (i1 & i2 & -> & -> & ->).
        destruct (int_arg cfg env ct1 m1 e1 _ Hm1 Ha1) as (? & x & [= <-] & Hx & Hsx & _ & Hr1).
        destruct (int_arg cfg env ct2 m2 e2 _ Hm2 Ha2) as (? & y & [= <-] & Hy & Hsy & _ & Hr2).
        destruct (eval_cast_int_range env m1 w e1 x Hx) as (x' & Hx' & Hsx');
          [subst; eapply in_signed_range_mono; [| exact Hr1]; lia |].
        destruct (eval_cast_int_range env m2 w e2 y Hy) as (y' & Hy' & Hsy');
          [subst; eapply in_signed_range_mono; [| exact Hr2]; lia |].
        apply result_ok_no_checks; [| done]. intros _.
        apply Hbool. rewrite (Hop env w _ _ x' y' Hx' Hy'). by rewrite Hsx', Hsy', Hsx, Hsy. }
    unfold gen_int_cmp. rewrite Hm1, Hm2.
    destruct ct1, ct2; try discriminate; try exact Hgen.
    (* Both constants: fold *)
    do 2 eexists. split; [reflexivity |]. split.
    - intros env _ _. split; [by eexists | constructor].
    - intros env v1 v2 v Ha1 Ha2 Hs Hv.
      destruct (Hval env v1 v2 v Ha1 Ha2 Hs) as (i1 & i2 & -> & -> & ->).
      destruct Ha1 as (? & _ & [[Hc1 _] _]), Ha2 as (? & _ & [[Hc2 _] _]). simpl in Hc1, Hc2. subst.
      apply result_ok_no_checks; [| done]. intros _. by apply Hbool.
  Qed.
End int_cmp.

(** ** Arithmetic lemmas for the instances *)

Lemma bv_wrap_swrap n a : bv_wrap n (bv_swrap n a) = bv_wrap n a.
Proof.
  unfold bv_swrap. rewrite bv_wrap_sub_idemp_l.
  by replace (a + bv_half_modulus n - bv_half_modulus n) with a by lia.
Qed.

Lemma bv_half_modulus_succ k : bv_half_modulus (k + 1) = bv_modulus k.
Proof.
  unfold bv_half_modulus, bv_modulus. rewrite N2Z.inj_add, Z.pow_add_r, Z.pow_1_r, Z.div_mul; lia.
Qed.

(** Any value in range at a non-zero width is bounded by half of the next. *)
Lemma in_signed_range_bound n a :
  in_signed_range n a → n ≠ 0%N ∧ - bv_half_modulus n ≤ a < bv_half_modulus n.
Proof.
  intros Hr. split; [| exact Hr]. intros ->. by apply (in_signed_range_0 a).
Qed.

Lemma width_add_spec : width2_spec Z.add (λ m1 m2, N.max m1 m2 + 1)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |].
  intros (Hm1 & Ha)%in_signed_range_bound (Hm2 & Hb)%in_signed_range_bound.
  unfold in_signed_range. rewrite bv_half_modulus_succ.
  pose proof (bv_half_modulus_twice (N.max m1 m2) ltac:(lia)).
  pose proof (bv_half_modulus_le_mono m1 (N.max m1 m2) ltac:(lia)).
  pose proof (bv_half_modulus_le_mono m2 (N.max m1 m2) ltac:(lia)). lia.
Qed.

Lemma width_sub_spec : width2_spec Z.sub (λ m1 m2, N.max m1 m2 + 1)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |].
  intros (Hm1 & Ha)%in_signed_range_bound (Hm2 & Hb)%in_signed_range_bound.
  unfold in_signed_range. rewrite bv_half_modulus_succ.
  pose proof (bv_half_modulus_twice (N.max m1 m2) ltac:(lia)).
  pose proof (bv_half_modulus_le_mono m1 (N.max m1 m2) ltac:(lia)).
  pose proof (bv_half_modulus_le_mono m2 (N.max m1 m2) ltac:(lia)). lia.
Qed.

Lemma width_neg_spec : width1_spec Z.opp (λ m, m + 1)%N.
Proof.
  intros m a. split; [lia |].
  intros (Hm & Ha)%in_signed_range_bound.
  unfold in_signed_range. rewrite bv_half_modulus_succ.
  pose proof (bv_half_modulus_twice m Hm). lia.
Qed.

Lemma ring_add : ring2 Z.add.
Proof. intros n a b. apply bv_swrap_congr. by rewrite <- bv_wrap_add_idemp, !bv_wrap_swrap, bv_wrap_add_idemp. Qed.

Lemma ring_sub : ring2 Z.sub.
Proof. intros n a b. apply bv_swrap_congr. by rewrite <- bv_wrap_sub_idemp, !bv_wrap_swrap, bv_wrap_sub_idemp. Qed.

Lemma ring_neg : ring1 Z.opp.
Proof. intros n a. apply bv_swrap_congr. by rewrite <- bv_wrap_opp_idemp, !bv_wrap_swrap, bv_wrap_opp_idemp. Qed.

(** The signed value of a bitvector with unsigned value [bv_wrap w z]. *)
Lemma bv_signed_of_wrap w (z : bv w) a :
  bv_unsigned z = bv_wrap w a → bv_signed z = bv_swrap w a.
Proof. intros H. unfold bv_signed. rewrite H. apply bv_swrap_wrap. Qed.

Lemma op_add : op2_spec Z.add (λ _, Binop Bvadd).
Proof.
  intros env w e1 e2 x y H1 H2. eexists. split; [exact (eval_binop env Bvadd e1 e2 w x y H1 H2) |].
  simpl. apply bv_signed_of_wrap. rewrite bv_add_unsigned.
  by rewrite <- (bv_wrap_add_idemp w (bv_signed x) (bv_signed y)), !bv_wrap_signed.
Qed.

Lemma op_sub : op2_spec Z.sub (λ _, Binop Bvsub).
Proof.
  intros env w e1 e2 x y H1 H2. eexists. split; [exact (eval_binop env Bvsub e1 e2 w x y H1 H2) |].
  simpl. apply bv_signed_of_wrap. rewrite bv_sub_unsigned.
  by rewrite <- (bv_wrap_sub_idemp w (bv_signed x) (bv_signed y)), !bv_wrap_signed.
Qed.

Lemma op_neg : op1_spec Z.opp (λ _, Unop Bvneg).
Proof.
  intros env w e x H. eexists. split; [exact (eval_unop env Bvneg e w x H) |].
  simpl. apply bv_signed_of_wrap. rewrite bv_opp_unsigned.
  by rewrite <- (bv_wrap_opp_idemp w (bv_signed x)), !bv_wrap_signed.
Qed.

Lemma cmp_eq : cmp_spec Z.eqb Eq.
Proof.
  intros env w e1 e2 x y H1 H2. rewrite (eval_eq_bv env e1 e2 w x y H1 H2). do 2 f_equal.
  case_bool_decide as H; symmetry.
  - apply Z.eqb_eq. apply bv_eq_signed, bv_eq, H.
  - apply Z.eqb_neq. intros Hs. apply H, bv_eq, bv_eq_signed, Hs.
Qed.

Lemma cmp_lt : cmp_spec Z.ltb (Cmp Bvslt).
Proof. intros env w e1 e2 x y H1 H2. by rewrite (eval_cmp env Bvslt e1 e2 w x y H1 H2). Qed.

Lemma cmp_lteq : cmp_spec Z.leb (Cmp Bvsle).
Proof. intros env w e1 e2 x y H1 H2. by rewrite (eval_cmp env Bvsle e1 e2 w x y H1 H2). Qed.

Lemma cmp_gt : cmp_spec Z.gtb (λ e1 e2, Cmp Bvslt e2 e1).
Proof.
  intros env w e1 e2 x y H1 H2. rewrite (eval_cmp env Bvslt e2 e1 w y x H2 H1). simpl.
  by rewrite Z.gtb_ltb.
Qed.

Lemma cmp_gteq : cmp_spec Z.geb (λ e1 e2, Cmp Bvsle e2 e1).
Proof.
  intros env w e1 e2 x y H1 H2. rewrite (eval_cmp env Bvsle e2 e1 w y x H2 H1). simpl.
  by rewrite Z.geb_leb.
Qed.

(** ** The integer primitives *)

Definition gen_add_int := gen_int2 Z.add (λ _, Binop Bvadd) (λ m1 m2, N.max m1 m2 + 1)%N true.
Definition gen_sub_int := gen_int2 Z.sub (λ _, Binop Bvsub) (λ m1 m2, N.max m1 m2 + 1)%N true.
Definition gen_neg_int := gen_int1 Z.opp (λ _, Unop Bvneg) (λ m, m + 1)%N true.
Definition gen_eq_int := gen_int_cmp Z.eqb Eq.
Definition gen_lt := gen_int_cmp Z.ltb (Cmp Bvslt).
Definition gen_lteq := gen_int_cmp Z.leb (Cmp Bvsle).
Definition gen_gt := gen_int_cmp Z.gtb (λ e1 e2, Cmp Bvslt e2 e1).
Definition gen_gteq := gen_int_cmp Z.geb (λ e1 e2, Cmp Bvsle e2 e1).

Ltac sem_tac := intros ? ? ? H; simpl in H; by injection H as <-.
Ltac sem1_tac := intros ? ? H; simpl in H; by injection H as <-.

Theorem gen_add_int_correct : implements add_int_prim gen_add_int.
Proof.
  apply gen_int2_correct; [exact op_add | exact width_add_spec | intros _; exact ring_add | done | done | sem_tac].
Qed.

Theorem gen_sub_int_correct : implements sub_int_prim gen_sub_int.
Proof.
  apply gen_int2_correct; [exact op_sub | exact width_sub_spec | intros _; exact ring_sub | done | done | sem_tac].
Qed.

Theorem gen_neg_int_correct : implements neg_int_prim gen_neg_int.
Proof.
  apply gen_int1_correct; [exact op_neg | exact width_neg_spec | intros _; exact ring_neg | done | done | sem1_tac].
Qed.

Theorem gen_eq_int_correct : implements eq_int_prim gen_eq_int.
Proof. apply gen_int_cmp_correct; [exact cmp_eq | done | done | sem_tac]. Qed.

Theorem gen_lt_correct : implements lt_prim gen_lt.
Proof. apply gen_int_cmp_correct; [exact cmp_lt | done | done | sem_tac]. Qed.

Theorem gen_lteq_correct : implements lteq_prim gen_lteq.
Proof. apply gen_int_cmp_correct; [exact cmp_lteq | done | done | sem_tac]. Qed.

Theorem gen_gt_correct : implements gt_prim gen_gt.
Proof. apply gen_int_cmp_correct; [exact cmp_gt | done | done | sem_tac]. Qed.

Theorem gen_gteq_correct : implements gteq_prim gen_gteq.
Proof. apply gen_int_cmp_correct; [exact cmp_gteq | done | done | sem_tac]. Qed.

(** ** Multiplication, absolute value, maximum and minimum, natural subtraction *)

Lemma bv_half_modulus_pow n : n ≠ 0%N → bv_half_modulus n = 2 ^ (Z.of_N n - 1).
Proof.
  intros Hn. unfold bv_half_modulus, bv_modulus.
  replace (Z.of_N n) with (Z.of_N n - 1 + 1) at 1 by lia.
  rewrite Z.pow_add_r, Z.pow_1_r, Z.div_mul; lia.
Qed.

Lemma width_mul_spec : width2_spec Z.mul (λ m1 m2, m1 + m2)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |].
  intros (Hm1 & Ha)%in_signed_range_bound (Hm2 & Hb)%in_signed_range_bound.
  unfold in_signed_range. rewrite !bv_half_modulus_pow in * by lia.
  assert (2 ^ (Z.of_N (m1 + m2) - 1) = 2 * (2 ^ (Z.of_N m1 - 1) * 2 ^ (Z.of_N m2 - 1))) as ->.
  { rewrite <- Z.pow_add_r by lia. rewrite <- (Z.pow_1_r 2) at 2. rewrite <- Z.pow_add_r by lia.
    f_equal. lia. }
  set (h1 := 2 ^ (Z.of_N m1 - 1)) in *. set (h2 := 2 ^ (Z.of_N m2 - 1)) in *.
  assert (0 < h1) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < h2) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

Lemma ring_mul : ring2 Z.mul.
Proof. intros n a b. apply bv_swrap_congr. by rewrite <- bv_wrap_mul_idemp, !bv_wrap_swrap, bv_wrap_mul_idemp. Qed.

Lemma op_mul : op2_spec Z.mul (λ _, Binop Bvmul).
Proof.
  intros env w e1 e2 x y H1 H2. eexists. split; [exact (eval_binop env Bvmul e1 e2 w x y H1 H2) |].
  simpl. apply bv_signed_of_wrap. rewrite bv_mul_unsigned.
  by rewrite <- (bv_wrap_mul_idemp w (bv_signed x) (bv_signed y)), !bv_wrap_signed.
Qed.

Lemma signed_zero w : bv_signed (Z_to_bv w 0) = 0.
Proof. by rewrite Z_to_bv_signed, bv_swrap_0. Qed.

Definition abs_op (w : N) (e : exp) : exp := Ite (Cmp Bvslt e (lit w 0)) (Unop Bvneg e) e.

Lemma op_abs : op1_spec Z.abs abs_op.
Proof.
  intros env w e x H.
  pose proof (eval_cmp env Bvslt e (lit w 0) w x _ H (eval_lit_Z env w 0)) as Hc.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ w _ _ Hc (eval_unop env Bvneg e w x H) H) |].
  simpl. rewrite signed_zero.
  destruct (Z.ltb_spec (bv_signed x) 0) as [Hlt | Hge].
  - apply bv_signed_of_wrap. rewrite bv_opp_unsigned, Z.abs_neq by lia.
    by rewrite <- (bv_wrap_opp_idemp w (bv_signed x)), bv_wrap_signed.
  - rewrite Z.abs_eq by lia. by rewrite bv_swrap_bv_signed.
Qed.

Lemma width_abs_spec : width1_spec Z.abs (λ m, m + 1)%N.
Proof.
  intros m a. split; [lia |].
  intros (Hm & Ha)%in_signed_range_bound.
  unfold in_signed_range. rewrite bv_half_modulus_succ.
  pose proof (bv_half_modulus_twice m Hm). lia.
Qed.

Definition max_op (w : N) (e1 e2 : exp) : exp := Ite (Cmp Bvslt e1 e2) e2 e1.
Definition min_op (w : N) (e1 e2 : exp) : exp := Ite (Cmp Bvslt e1 e2) e1 e2.

Lemma op_max : op2_spec PrimInt.max_int max_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_cmp env Bvslt e1 e2 w x y H1 H2) as Hc.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ w _ _ Hc H2 H1) |].
  unfold PrimInt.max_int. simpl.
  destruct (Z.ltb_spec (bv_signed x) (bv_signed y)).
  - rewrite Z.max_r by lia. by rewrite bv_swrap_bv_signed.
  - rewrite Z.max_l by lia. by rewrite bv_swrap_bv_signed.
Qed.

Lemma op_min : op2_spec PrimInt.min_int min_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_cmp env Bvslt e1 e2 w x y H1 H2) as Hc.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ w _ _ Hc H1 H2) |].
  unfold PrimInt.min_int. simpl.
  destruct (Z.ltb_spec (bv_signed x) (bv_signed y)).
  - rewrite Z.min_l by lia. by rewrite bv_swrap_bv_signed.
  - rewrite Z.min_r by lia. by rewrite bv_swrap_bv_signed.
Qed.

Lemma width_max_spec : width2_spec PrimInt.max_int (λ m1 m2, N.max m1 m2).
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  unfold PrimInt.max_int. destruct (Z.max_spec a b) as [[_ ->] | [_ ->]];
    eapply in_signed_range_mono; [| exact Hb | | exact Ha]; lia.
Qed.

Lemma width_min_spec : width2_spec PrimInt.min_int (λ m1 m2, N.max m1 m2).
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  unfold PrimInt.min_int. destruct (Z.min_spec a b) as [[_ ->] | [_ ->]];
    eapply in_signed_range_mono; [| exact Ha | | exact Hb]; lia.
Qed.

(** [sub_nat x y = max 0 (x - y)], computed as [if y < x then x - y else 0]. *)
Definition sub_nat_op (w : N) (e1 e2 : exp) : exp :=
  Ite (Cmp Bvslt e2 e1) (Binop Bvsub e1 e2) (lit w 0).

Lemma op_sub_nat : op2_spec PrimInt.sub_nat sub_nat_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_cmp env Bvslt e2 e1 w y x H2 H1) as Hc.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ w _ _ Hc (eval_binop env Bvsub e1 e2 w x y H1 H2) (eval_lit_Z env w 0)) |].
  unfold PrimInt.sub_nat. simpl.
  destruct (Z.ltb_spec (bv_signed y) (bv_signed x)).
  - rewrite Z.max_r by lia. apply bv_signed_of_wrap. rewrite bv_sub_unsigned.
    by rewrite <- (bv_wrap_sub_idemp w (bv_signed x) (bv_signed y)), !bv_wrap_signed.
  - rewrite Z.max_l by lia. by rewrite signed_zero, bv_swrap_0.
Qed.

Lemma width_sub_nat_spec : width2_spec PrimInt.sub_nat (λ m1 m2, N.max m1 m2 + 1)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  unfold PrimInt.sub_nat. destruct (Z.max_spec 0 (a - b)) as [[_ ->] | [_ ->]].
  - by apply width_sub_spec.
  - unfold in_signed_range. rewrite bv_half_modulus_succ.
    pose proof (bv_modulus_le_mono 0 (N.max m1 m2) ltac:(lia)). rewrite bv_modulus_0 in *. lia.
Qed.

Definition gen_mult_int := gen_int2 Z.mul (λ _, Binop Bvmul) (λ m1 m2, m1 + m2)%N true.
Definition gen_abs_int := gen_int1 Z.abs abs_op (λ m, m + 1)%N false.
Definition gen_max_int := gen_int2 PrimInt.max_int max_op (λ m1 m2, N.max m1 m2) false.
Definition gen_min_int := gen_int2 PrimInt.min_int min_op (λ m1 m2, N.max m1 m2) false.
Definition gen_sub_nat := gen_int2 PrimInt.sub_nat sub_nat_op (λ m1 m2, N.max m1 m2 + 1)%N false.

(** Specifications with a precondition: the result is [f a b] whenever defined. *)
Ltac sem_pre_tac := intros ? ? ? H; simpl in H; unfold when in H; case_match; [by injection H as <- | discriminate].

Theorem gen_mult_int_correct : implements mult_int_prim gen_mult_int.
Proof.
  apply gen_int2_correct; [exact op_mul | exact width_mul_spec | intros _; exact ring_mul | done | done | sem_tac].
Qed.

Theorem gen_abs_int_correct : implements abs_int_prim gen_abs_int.
Proof. apply gen_int1_correct; [exact op_abs | exact width_abs_spec | done | done | done | sem1_tac]. Qed.

Theorem gen_max_int_correct : implements max_int_prim gen_max_int.
Proof. apply gen_int2_correct; [exact op_max | exact width_max_spec | done | done | done | sem_tac]. Qed.

Theorem gen_min_int_correct : implements min_int_prim gen_min_int.
Proof. apply gen_int2_correct; [exact op_min | exact width_min_spec | done | done | done | sem_tac]. Qed.

Theorem gen_sub_nat_correct : implements sub_nat_prim gen_sub_nat.
Proof. apply gen_int2_correct; [exact op_sub_nat | exact width_sub_nat_spec | done | done | done | sem_pre_tac]. Qed.

(** ** Division *)

(** *** Integer facts *)

Lemma rem_0_r a : Z.rem a 0 = a.
Proof. by destruct a. Qed.

Lemma quot_0_r a : Z.quot a 0 = 0.
Proof. by destruct a. Qed.

Lemma rem_props a b :
  Z.abs (Z.rem a b) ≤ Z.abs a ∧ (0 ≤ a → 0 ≤ Z.rem a b) ∧ (a ≤ 0 → Z.rem a b ≤ 0).
Proof.
  destruct (Z.eq_dec b 0) as [-> | Hb].
  { rewrite rem_0_r. lia. }
  split; [| split; [by apply Z.rem_nonneg | by apply Z.rem_nonpos]].
  rewrite <- Z.rem_abs by done. apply Z.rem_le; lia.
Qed.

Lemma quot_abs_le a b : Z.abs (Z.quot a b) ≤ Z.abs a.
Proof.
  destruct (Z.eq_dec b 0) as [-> | Hb].
  { rewrite quot_0_r. lia. }
  rewrite <- Z.quot_abs by done.
  pose proof (Z.quot_rem' (Z.abs a) (Z.abs b)).
  pose proof (Z.quot_pos (Z.abs a) (Z.abs b) ltac:(lia) ltac:(lia)).
  pose proof (Z.rem_nonneg (Z.abs a) (Z.abs b) ltac:(lia) ltac:(lia)).
  nia.
Qed.

Lemma ediv_abs_le a b : Z.abs (PrimInt.ediv_int a b) ≤ Z.abs a.
Proof.
  unfold PrimInt.ediv_int.
  destruct (Z.eq_dec b 0) as [-> | Hb]; [simpl; lia |].
  pose proof (Z.div_mod a (Z.abs b) ltac:(lia)).
  pose proof (Z.mod_pos_bound a (Z.abs b) ltac:(lia)).
  set (q := a / Z.abs b) in *. set (r := a mod Z.abs b) in *.
  assert (Z.abs q ≤ Z.abs a) by nia.
  destruct (Z.sgn_spec b) as [[? ->] | [[? ->] | [? ->]]]; lia.
Qed.

(** Euclidean division in terms of truncating division. *)
Lemma ediv_quot a b :
  b ≠ 0 →
  PrimInt.ediv_int a b =
    if Z.rem a b <? 0 then (if 0 <? b then Z.quot a b - 1 else Z.quot a b + 1) else Z.quot a b.
Proof.
  intros Hb. unfold PrimInt.ediv_int.
  pose proof (Z.quot_rem' a b). pose proof (Z.rem_bound_abs a b Hb).
  set (t := Z.quot a b) in *. set (r := Z.rem a b) in *.
  destruct (Z.ltb_spec r 0) as [Hr | Hr]; destruct (Z.ltb_spec 0 b) as [Hbp | Hbn].
  - rewrite Z.sgn_pos, Z.abs_eq by lia. rewrite Z.mul_1_l.
    symmetry; apply Z.div_unique with (r + b); lia.
  - rewrite Z.sgn_neg, Z.abs_neq by lia.
    assert (a / - b = - t - 1) as -> by (symmetry; apply Z.div_unique with (r - b); lia). lia.
  - rewrite Z.sgn_pos, Z.abs_eq by lia. rewrite Z.mul_1_l.
    symmetry; apply Z.div_unique with r; lia.
  - rewrite Z.sgn_neg, Z.abs_neq by lia.
    assert (a / - b = - t) as -> by (symmetry; apply Z.div_unique with r; lia). lia.
Qed.

(** Euclidean modulus in terms of the truncating remainder. *)
Lemma emod_rem a b :
  PrimInt.emod_int a b =
    if Z.rem a b <? 0 then (if b <? 0 then Z.rem a b - b else Z.rem a b + b) else Z.rem a b.
Proof.
  unfold PrimInt.emod_int.
  destruct (Z.eq_dec b 0) as [-> | Hb].
  { rewrite rem_0_r, Z.mod_0_r. simpl. destruct (Z.ltb_spec a 0); lia. }
  pose proof (Z.quot_rem' a b). pose proof (Z.rem_bound_abs a b Hb).
  set (t := Z.quot a b) in *. set (r := Z.rem a b) in *.
  destruct (Z.ltb_spec r 0) as [Hr | Hr]; destruct (Z.ltb_spec b 0) as [Hbn | Hbp].
  - rewrite Z.abs_neq by lia. symmetry; apply Z.mod_unique with (- t - 1); lia.
  - rewrite Z.abs_eq by lia. symmetry; apply Z.mod_unique with (t - 1); lia.
  - rewrite Z.abs_neq by lia. symmetry; apply Z.mod_unique with (- t); lia.
  - rewrite Z.abs_eq by lia. symmetry; apply Z.mod_unique with t; lia.
Qed.

(** *** SMT operations *)

Lemma bv_unsigned_zero_iff n (y : bv n) : bv_unsigned y = 0 ↔ bv_signed y = 0.
Proof.
  split.
  - intros H. unfold bv_signed. rewrite H. apply bv_swrap_0.
  - intros H. rewrite <- bv_wrap_signed, H. apply bv_wrap_0.
Qed.

Lemma smt_sdiv_nonzero n (x y : bv n) : bv_signed y ≠ 0 → smt_sdiv x y = bv_quots x y.
Proof.
  intros Hy. unfold smt_sdiv.
  destruct (Z.eqb_spec (bv_unsigned y) 0) as [H%bv_unsigned_zero_iff | _]; [done |]. done.
Qed.

Lemma unsigned_zero w : bv_unsigned (Z_to_bv w 0) = 0.
Proof. by rewrite Z_to_bv_unsigned, bv_wrap_0. Qed.

(** The remainder is exact: it is no larger than the dividend. *)
Lemma rem_signed_exact w (x y : bv w) :
  bv_swrap w (Z.rem (bv_signed x) (bv_signed y)) = Z.rem (bv_signed x) (bv_signed y).
Proof.
  destruct (decide (w = 0%N)) as [-> | Hw].
  { by rewrite !bv_signed_N_0, bv_swrap_0. }
  apply bv_swrap_small. pose proof (bv_signed_in_range w x Hw).
  pose proof (rem_props (bv_signed x) (bv_signed y)). lia.
Qed.

Lemma eval_eq_zero env e w (y : bv w) :
  eval env e = Some (Bv w y) →
  eval env (Eq e (lit w 0)) = Some (Bool (bool_decide (bv_signed y = 0))).
Proof.
  intros He. rewrite (eval_eq_bv env e (lit w 0) w y _ He (eval_lit_Z env w 0)), unsigned_zero.
  do 2 f_equal. apply bool_decide_ext, bv_unsigned_zero_iff.
Qed.

Definition tdiv_op (w : N) (e1 e2 : exp) : exp :=
  Ite (Eq e2 (lit w 0)) (lit w 0) (Binop Bvsdiv e1 e2).

Definition tmod_op (w : N) (e1 e2 : exp) : exp := Binop Bvsrem e1 e2.

Definition ediv_op (w : N) (e1 e2 : exp) : exp :=
  let q := Binop Bvsdiv e1 e2 in
  let r := Binop Bvsrem e1 e2 in
  Ite (Eq e2 (lit w 0)) (lit w 0)
    (Ite (Cmp Bvslt r (lit w 0))
       (Ite (Cmp Bvslt (lit w 0) e2) (Binop Bvsub q (lit w 1)) (Binop Bvadd q (lit w 1)))
       q).

Definition emod_op (w : N) (e1 e2 : exp) : exp :=
  let r := Binop Bvsrem e1 e2 in
  Ite (Cmp Bvslt r (lit w 0))
    (Ite (Cmp Bvslt e2 (lit w 0)) (Binop Bvsub r e2) (Binop Bvadd r e2))
    r.

Lemma op_tdiv : op2_spec PrimInt.tdiv_int tdiv_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_eq_zero env e2 w y H2) as Hz.
  pose proof (eval_binop env Bvsdiv e1 e2 w x y H1 H2) as Hd.
  eexists. split; [exact (eval_ite_bv env _ _ _ _ w _ _ Hz (eval_lit_Z env w 0) Hd) |].
  unfold PrimInt.tdiv_int. case_bool_decide as Hy.
  - by rewrite Hy, quot_0_r, signed_zero, bv_swrap_0.
  - simpl. rewrite smt_sdiv_nonzero by done. by rewrite bv_quots_signed.
Qed.

Lemma op_tmod : op2_spec PrimInt.tmod_int tmod_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  eexists. split; [exact (eval_binop env Bvsrem e1 e2 w x y H1 H2) |].
  simpl. by rewrite bv_rems_signed.
Qed.

Lemma op_ediv : op2_spec PrimInt.ediv_int ediv_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_eq_zero env e2 w y H2) as Hz.
  pose proof (eval_binop env Bvsdiv e1 e2 w x y H1 H2) as Hq.
  pose proof (eval_binop env Bvsrem e1 e2 w x y H1 H2) as Hr.
  pose proof (eval_cmp env Bvslt _ _ w _ _ Hr (eval_lit_Z env w 0)) as Hc1.
  pose proof (eval_cmp env Bvslt _ _ w _ _ (eval_lit_Z env w 0) H2) as Hc2.
  pose proof (eval_binop env Bvsub _ _ w _ _ Hq (eval_lit_Z env w 1)) as Hsub.
  pose proof (eval_binop env Bvadd _ _ w _ _ Hq (eval_lit_Z env w 1)) as Hadd.
  eexists. split.
  { exact (eval_ite_bv env _ _ _ _ w _ _ Hz (eval_lit_Z env w 0)
             (eval_ite_bv env _ _ _ _ w _ _ Hc1 (eval_ite_bv env _ _ _ _ w _ _ Hc2 Hsub Hadd) Hq)). }
  case_bool_decide as Hy.
  { unfold PrimInt.ediv_int. by rewrite Hy, signed_zero, bv_swrap_0. }
  rewrite ediv_quot by done. simpl.
  rewrite smt_sdiv_nonzero by done.
  rewrite bv_rems_signed, rem_signed_exact, signed_zero.
  destruct (Z.ltb (Z.rem _ _) 0), (Z.ltb 0 (bv_signed y)).
  - apply bv_signed_of_wrap. rewrite bv_sub_unsigned, bv_quots_unsigned, Z_to_bv_unsigned.
    by rewrite bv_wrap_sub_idemp.
  - apply bv_signed_of_wrap. rewrite bv_add_unsigned, bv_quots_unsigned, Z_to_bv_unsigned.
    by rewrite bv_wrap_add_idemp.
  - by rewrite bv_quots_signed.
  - by rewrite bv_quots_signed.
Qed.

Lemma op_emod : op2_spec PrimInt.emod_int emod_op.
Proof.
  intros env w e1 e2 x y H1 H2.
  pose proof (eval_binop env Bvsrem e1 e2 w x y H1 H2) as Hr.
  pose proof (eval_cmp env Bvslt _ _ w _ _ Hr (eval_lit_Z env w 0)) as Hc1.
  pose proof (eval_cmp env Bvslt _ _ w _ _ H2 (eval_lit_Z env w 0)) as Hc2.
  pose proof (eval_binop env Bvsub _ _ w _ _ Hr H2) as Hsub.
  pose proof (eval_binop env Bvadd _ _ w _ _ Hr H2) as Hadd.
  eexists. split.
  { exact (eval_ite_bv env _ _ _ _ w _ _ Hc1 (eval_ite_bv env _ _ _ _ w _ _ Hc2 Hsub Hadd) Hr). }
  rewrite emod_rem. simpl.
  rewrite bv_rems_signed, rem_signed_exact, signed_zero.
  destruct (Z.ltb (Z.rem _ _) 0), (Z.ltb (bv_signed y) 0).
  - apply bv_signed_of_wrap. rewrite bv_sub_unsigned, bv_rems_unsigned.
    by rewrite bv_wrap_sub_idemp_l, <- (bv_wrap_sub_idemp_r w _ (bv_signed y)), bv_wrap_signed.
  - apply bv_signed_of_wrap. rewrite bv_add_unsigned, bv_rems_unsigned.
    by rewrite bv_wrap_add_idemp_l, <- (bv_wrap_add_idemp_r w _ (bv_signed y)), bv_wrap_signed.
  - by rewrite bv_rems_signed, rem_signed_exact.
  - by rewrite bv_rems_signed, rem_signed_exact.
Qed.

(** *** Working widths *)

(** A value no larger in magnitude than one that fits in [m] bits fits in [m + 1]. *)
Lemma in_signed_range_abs_succ m k a :
  (m ≤ k)%N → in_signed_range m a → ∀ q, Z.abs q ≤ Z.abs a → in_signed_range (k + 1) q.
Proof.
  intros Hle (Hm & Ha)%in_signed_range_bound q Hq.
  unfold in_signed_range. rewrite bv_half_modulus_succ.
  pose proof (bv_half_modulus_twice k ltac:(lia)).
  pose proof (bv_half_modulus_le_mono m k Hle). lia.
Qed.

Lemma in_signed_range_rem m a b : in_signed_range m a → in_signed_range m (Z.rem a b).
Proof. unfold in_signed_range. pose proof (rem_props a b). lia. Qed.

Lemma width_tdiv_spec : width2_spec PrimInt.tdiv_int (λ m1 m2, N.max m1 m2 + 1)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  eapply in_signed_range_abs_succ; [| exact Ha | apply quot_abs_le]. lia.
Qed.

Lemma width_ediv_spec : width2_spec PrimInt.ediv_int (λ m1 m2, N.max m1 m2 + 1)%N.
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  eapply in_signed_range_abs_succ; [| exact Ha | apply ediv_abs_le]. lia.
Qed.

Lemma width_tmod_spec : width2_spec PrimInt.tmod_int (λ m1 m2, N.max m1 m2).
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  eapply in_signed_range_mono; [| apply in_signed_range_rem, Ha]. lia.
Qed.

Lemma width_emod_spec : width2_spec PrimInt.emod_int (λ m1 m2, N.max m1 m2).
Proof.
  intros m1 m2 a b. split; [lia |]. split; [lia |]. intros Ha Hb.
  unfold PrimInt.emod_int.
  destruct (Z.eq_dec b 0) as [-> | Hb0].
  { rewrite Z.mod_0_r. eapply in_signed_range_mono; [| exact Ha]. lia. }
  destruct (in_signed_range_bound m2 b Hb) as (Hm2 & Hbr).
  pose proof (Z.mod_pos_bound a (Z.abs b) ltac:(lia)).
  eapply (in_signed_range_mono m2); [lia |].
  unfold in_signed_range. lia.
Qed.

(** *** The division primitives *)

Definition gen_tdiv_int := gen_int2 PrimInt.tdiv_int tdiv_op (λ m1 m2, N.max m1 m2 + 1)%N false.
Definition gen_tmod_int := gen_int2 PrimInt.tmod_int tmod_op (λ m1 m2, N.max m1 m2) false.
Definition gen_ediv_int := gen_int2 PrimInt.ediv_int ediv_op (λ m1 m2, N.max m1 m2 + 1)%N false.
Definition gen_emod_int := gen_int2 PrimInt.emod_int emod_op (λ m1 m2, N.max m1 m2) false.

Theorem gen_tdiv_int_correct : implements tdiv_int_prim gen_tdiv_int.
Proof. apply gen_int2_correct; [exact op_tdiv | exact width_tdiv_spec | done | done | done | sem_tac]. Qed.

Theorem gen_tmod_int_correct : implements tmod_int_prim gen_tmod_int.
Proof. apply gen_int2_correct; [exact op_tmod | exact width_tmod_spec | done | done | done | sem_tac]. Qed.

Theorem gen_ediv_int_correct : implements ediv_int_prim gen_ediv_int.
Proof. apply gen_int2_correct; [exact op_ediv | exact width_ediv_spec | done | done | done | sem_tac]. Qed.

Theorem gen_emod_int_correct : implements emod_int_prim gen_emod_int.
Proof. apply gen_int2_correct; [exact op_emod | exact width_emod_spec | done | done | done | sem_tac]. Qed.

(** ** Shifts and powers of two

No working width can hold every result of a left shift, so the shift
amount is clamped. For [shl_int x s] into a type of width [n], shifting by
[s > n] gives a result that fits only when [x = 0], as does shifting by
[n], so clamping [s] to [n] gives a value that fits exactly when the real
result fits, and is equal to it when it does. For [shr_int], clamping the
amount to the width of [x] does not change the result. *)

(** *** Clamping a shift amount *)

(** [clamp m e B K] is [min(e, B)] at width [K], where [e] has width [m],
    whenever [e] is non-negative. *)
Definition clamp (m : N) (e : exp) (B : Z) (K : N) : exp :=
  let J := N.max m (signed_width B) in
  Ite (Cmp Bvsle (lit J B) (cast_int m J e)) (lit K B) (cast_int m K e).

Lemma lit_unsigned_range n z : in_signed_range n z → 0 ≤ z → bv_unsigned (Z_to_bv n z) = z.
Proof.
  intros (Hn & Hz)%in_signed_range_bound H0. apply lit_unsigned.
  pose proof (bv_half_modulus_twice n Hn). lia.
Qed.

Lemma eval_clamp env m e (s : bv m) B K :
  eval env e = Some (Bv m s) →
  in_signed_range K B → 0 ≤ B →
  ∃ z : bv K, eval env (clamp m e B K) = Some (Bv K z) ∧
    (0 ≤ bv_signed s → bv_unsigned z = Z.min (bv_signed s) B).
Proof.
  intros He HB HB0. unfold clamp. set (J := N.max m (signed_width B)).
  destruct (decide (m = 0%N)) as [-> | Hm].
  - (* A zero-width amount is 0 *)
    destruct (eval_cast_int env 0 J e s He) as (s' & Hs' & Hss').
    destruct (eval_cast_int env 0 K e s He) as (s'' & Hs'' & Hss'').
    pose proof (eval_cmp env Bvsle _ _ J _ _ (eval_lit_Z env J B) Hs') as Hc.
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hc (eval_lit_Z env K B) Hs'') |].
    intros _. rewrite bv_signed_N_0 in *. simpl.
    rewrite Hss', bv_swrap_0, lit_signed by (eapply in_signed_range_mono; [| apply signed_width_in_range]; lia).
    destruct (Z.leb_spec B 0).
    + assert (B = 0) as -> by lia. by rewrite unsigned_zero.
    + rewrite <- bv_wrap_signed, Hss'', bv_swrap_0, bv_wrap_0. lia.
  - destruct (eval_cast_int_range env m J e s He) as (s' & Hs' & Hss');
      [eapply in_signed_range_mono; [| by apply in_signed_range_signed]; lia |].
    pose proof (eval_cmp env Bvsle _ _ J _ _ (eval_lit_Z env J B) Hs') as Hc.
    destruct (eval_cast_int env m K e s He) as (s'' & Hs'' & Hss'').
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Hc (eval_lit_Z env K B) Hs'') |].
    intros Hs0. simpl.
    rewrite Hss', lit_signed by (eapply in_signed_range_mono; [| apply signed_width_in_range]; lia).
    destruct (Z.leb_spec B (bv_signed s)).
    + rewrite Z.min_r by lia. by apply lit_unsigned_range.
    + rewrite Z.min_l by lia.
      assert (Hr : in_signed_range K (bv_signed s)).
      { destruct (in_signed_range_bound K B HB) as (HK & HBr). unfold in_signed_range. lia. }
      rewrite <- bv_wrap_signed, Hss'', bv_swrap_small by apply Hr.
      apply bv_wrap_small. destruct (in_signed_range_bound K _ Hr) as (HK & Hr').
      pose proof (bv_half_modulus_twice K HK). lia.
Qed.

(** *** Left shifts *)

Definition shl_core (m1 : N) (e1 : exp) (m2 : N) (e2 : exp) (n : N) : exp :=
  let K := (m1 + n + 1)%N in
  Binop Bvshl (cast_int m1 K e1) (clamp m2 e2 (Z.of_N n) K).

Lemma half_modulus_shl m1 n : bv_half_modulus (m1 + n + 1) = bv_modulus m1 * 2 ^ Z.of_N n.
Proof.
  unfold bv_half_modulus, bv_modulus.
  replace (Z.of_N (m1 + n + 1)) with (Z.of_N m1 + Z.of_N n + 1) by lia.
  rewrite !Z.pow_add_r, Z.pow_1_r, Z.div_mul by lia. lia.
Qed.

Lemma eval_shl_core env m1 e1 (x : bv m1) m2 e2 (s : bv m2) n :
  eval env e1 = Some (Bv m1 x) →
  eval env e2 = Some (Bv m2 s) →
  ∃ y : bv (m1 + n + 1), eval env (shl_core m1 e1 m2 e2 n) = Some (Bv _ y) ∧
    (0 ≤ bv_signed s → bv_signed y = bv_signed x * 2 ^ Z.min (bv_signed s) (Z.of_N n)).
Proof.
  intros H1 H2. unfold shl_core. set (K := (m1 + n + 1)%N).
  assert (HnK : in_signed_range K (Z.of_N n)).
  { unfold in_signed_range. subst K. rewrite half_modulus_shl.
    pose proof (Z.pow_gt_lin_r 2 (Z.of_N n) ltac:(lia) ltac:(lia)).
    assert (1 ≤ bv_modulus m1) by (unfold bv_modulus; pose proof (Z.pow_pos_nonneg 2 (Z.of_N m1)); lia). nia. }
  destruct (eval_clamp env m2 e2 s (Z.of_N n) K H2 HnK ltac:(lia)) as (c & Hc & Hcv).
  destruct (eval_cast_int env m1 K e1 x H1) as (x' & Hx' & Hsx').
  eexists. split; [exact (eval_binop env Bvshl _ _ K _ _ Hx' Hc) |].
  intros Hs0. specialize (Hcv Hs0). simpl. rewrite bv_shiftl_signed, Hcv.
  set (k := Z.min (bv_signed s) (Z.of_N n)).
  assert (Hk : 0 ≤ k ≤ Z.of_N n) by lia.
  (* The signed value of x fits in K bits, so the cast preserves it *)
  assert (Hsx : bv_signed x' = bv_signed x).
  { rewrite Hsx'. destruct (decide (m1 = 0%N)) as [-> | Hm1].
    - by rewrite bv_signed_N_0, bv_swrap_0.
    - apply bv_swrap_small. pose proof (bv_signed_in_range m1 x Hm1).
      pose proof (bv_half_modulus_le_mono m1 K ltac:(lia)). lia. }
  (* The result is in range at width K *)
  assert (Hr : - bv_half_modulus K ≤ bv_signed x * 2 ^ k < bv_half_modulus K).
  { subst K. rewrite half_modulus_shl.
    assert (2 ^ k ≤ 2 ^ Z.of_N n) by (apply Z.pow_le_mono_r; lia).
    assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    destruct (decide (m1 = 0%N)) as [-> | Hm1].
    - rewrite bv_signed_N_0, bv_modulus_0. lia.
    - pose proof (bv_signed_in_range m1 x Hm1). pose proof (bv_half_modulus_twice m1 Hm1). nia. }
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite <- (bv_swrap_small K (bv_signed x * 2 ^ k)) by exact Hr.
  apply bv_swrap_congr. rewrite <- Hsx.
  by rewrite <- (bv_wrap_mul_idemp_l K (bv_signed x')), bv_wrap_signed.
Qed.

(** *** Right shifts *)

Definition shr_core (m1 : N) (e1 : exp) (m2 : N) (e2 : exp) : exp :=
  let K := (m1 + 1)%N in
  Binop Bvashr (cast_int m1 K e1) (clamp m2 e2 (Z.of_N m1) K).

(** Shifting right by at least the width gives 0 or -1. *)
Lemma shiftr_clamp m x s :
  in_signed_range m x → 0 ≤ s → Z.shiftr x s = Z.shiftr x (Z.min s (Z.of_N m)).
Proof.
  intros (Hm & Hx)%in_signed_range_bound Hs.
  rewrite !Z.shiftr_div_pow2 by lia.
  destruct (Z.le_ge_cases s (Z.of_N m)) as [Hle | Hge]; [by rewrite Z.min_l |].
  rewrite Z.min_r by lia.
  rewrite bv_half_modulus_pow in Hx by done.
  assert (2 ^ Z.of_N m = 2 * 2 ^ (Z.of_N m - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (2 ^ Z.of_N m ≤ 2 ^ s) by (apply Z.pow_le_mono_r; lia).
  destruct (Z.le_gt_cases 0 x).
  - rewrite !Z.div_small; lia.
  - rewrite <- (Z.div_unique x (2 ^ s) (-1) (x + 2 ^ s)) by lia.
    rewrite <- (Z.div_unique x (2 ^ Z.of_N m) (-1) (x + 2 ^ Z.of_N m)) by lia. done.
Qed.

Lemma shiftr_range m x c : in_signed_range m x → 0 ≤ c → in_signed_range m (Z.shiftr x c).
Proof.
  intros (Hm & Hx)%in_signed_range_bound Hc. unfold in_signed_range.
  rewrite Z.shiftr_div_pow2 by done.
  assert (0 < 2 ^ c) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod x (2 ^ c) ltac:(lia)). pose proof (Z.mod_pos_bound x (2 ^ c) ltac:(lia)).
  nia.
Qed.

Lemma eval_shr_core env m1 e1 (x : bv m1) m2 e2 (s : bv m2) :
  eval env e1 = Some (Bv m1 x) →
  eval env e2 = Some (Bv m2 s) →
  ∃ y : bv (m1 + 1), eval env (shr_core m1 e1 m2 e2) = Some (Bv _ y) ∧
    (0 ≤ bv_signed s → bv_signed y = Z.shiftr (bv_signed x) (bv_signed s)).
Proof.
  intros H1 H2. unfold shr_core. set (K := (m1 + 1)%N).
  assert (HnK : in_signed_range K (Z.of_N m1)).
  { unfold in_signed_range. subst K. rewrite bv_half_modulus_succ. unfold bv_modulus.
    pose proof (Z.pow_gt_lin_r 2 (Z.of_N m1) ltac:(lia) ltac:(lia)). lia. }
  destruct (eval_clamp env m2 e2 s (Z.of_N m1) K H2 HnK ltac:(lia)) as (c & Hc & Hcv).
  destruct (eval_cast_int env m1 K e1 x H1) as (x' & Hx' & Hsx').
  eexists. split; [exact (eval_binop env Bvashr _ _ K _ _ Hx' Hc) |].
  intros Hs0. specialize (Hcv Hs0). simpl. rewrite bv_ashiftr_signed, Hcv.
  destruct (decide (m1 = 0%N)) as [-> | Hm1].
  { rewrite Hsx', !bv_signed_N_0, bv_swrap_0, !Z.shiftr_0_l. apply bv_swrap_0. }
  pose proof (in_signed_range_signed m1 x Hm1) as Hxr.
  assert (Hsx : bv_signed x' = bv_signed x).
  { rewrite Hsx'. apply bv_swrap_small. eapply in_signed_range_mono; [| exact Hxr]. lia. }
  rewrite Hsx, <- shiftr_clamp by done.
  apply bv_swrap_small. eapply (in_signed_range_mono m1); [subst K; lia | apply shiftr_range; [done | lia]].
Qed.

(** *** Generators *)

Lemma result_ok_transfer cfg env rt e cs a b :
  result_ok cfg env rt e cs a → ¬ fits cfg rt a → ¬ fits cfg rt b → result_ok cfg env rt e cs b.
Proof.
  intros (Hwf & Hs & _) Ha Hb. split; [done |]. split.
  - intros Hp. destruct (Hs Hp) as (s & _ & Hr). exfalso. by eapply Ha, repr_fits.
  - intros Hf. contradiction.
Qed.

Lemma big_not_in_range n a c : a ≠ 0 → Z.of_N n ≤ c → ¬ in_signed_range n (a * 2 ^ c).
Proof.
  intros Ha Hc (Hn & Hr)%in_signed_range_bound.
  rewrite bv_half_modulus_pow in Hr by done.
  assert (2 * 2 ^ (Z.of_N n - 1) ≤ 2 ^ c) by (rewrite <- Z.pow_succ_r by lia; apply Z.pow_le_mono_r; lia).
  assert (0 < 2 ^ (Z.of_N n - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z_lt_le_dec a 0); nia.
Qed.

Lemma may_overflow_int_lint cfg ct n : int_width cfg ct = Some n → may_overflow ct = true → ct = CT_lint.
Proof. destruct ct; simpl; congruence. Qed.

(** The result of a clamped left shift, whose value is [i * 2 ^ min c n],
    correctly implements the shift [i * 2 ^ c]. *)
Lemma shl_result cfg env rt K e' e cs n i c (y : bv K) :
  config_wf cfg →
  subtyp rt ST_int →
  int_width cfg rt = Some n →
  K ≠ 0%N →
  resize cfg (CT_fint K) rt e' = Ok (e, cs) →
  eval env e' = Some (Bv K y) →
  0 ≤ c →
  bv_signed y = i * 2 ^ Z.min c (Z.of_N n) →
  valid rt (V_int (i * 2 ^ c)) →
  result_ok cfg env rt e cs (V_int (i * 2 ^ c)).
Proof.
  intros Hcfg Hrt Hn HK Hg He Hc Hy Hv.
  assert (Hy_ok : arg_ok cfg env (CT_fint K) e' (V_int (bv_signed y))).
  { eapply fint_arg_ok; [exact He | done | by apply in_signed_range_signed]. }
  destruct (decide (c ≤ Z.of_N n ∨ i = 0)) as [Hsmall | Hbig].
  - assert (bv_signed y = i * 2 ^ c) as Heq.
    { rewrite Hy. destruct Hsmall as [Hle | ->]; [by rewrite Z.min_l | lia]. }
    rewrite <- Heq in Hv |- *.
    by eapply (resize_ok cfg env (CT_fint K) rt ST_int).
  - assert (Hnf : ∀ c', Z.of_N n ≤ c' → ¬ fits cfg rt (V_int (i * 2 ^ c'))).
    { intros c' Hc' Hf. eapply big_not_in_range; [| exact Hc' | eapply int_fits_range; [exact Hn | exact Hf]]. lia. }
    destruct (may_overflow rt) eqn:Ho.
    + pose proof (may_overflow_int_lint cfg rt n Hn Ho) as ->.
      eapply result_ok_transfer; [| | apply Hnf; lia].
      * by eapply (resize_ok cfg env (CT_fint K) CT_lint ST_int).
      * rewrite Hy, Z.min_r by lia. apply Hnf. lia.
    + exfalso. eapply (big_not_in_range n i c); [lia | lia |].
      by eapply int_valid_range.
Qed.

Definition gen_shl_int : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] =>
      match int_width cfg ct1, int_width cfg ct2, int_width cfg rt with
      | Some m1, Some m2, Some n =>
          match ct1, ct2 with
          | CT_constant c1, CT_constant c2 =>
              let r := Z.shiftl c1 c2 in resize cfg (CT_constant r) rt (lit (signed_width r) r)
          | _, _ => resize cfg (CT_fint (m1 + n + 1)) rt (shl_core m1 e1 m2 e2 n)
          end
      | _, _, _ => fail "gen_shl_int"
      end
  | _, _ => fail "gen_shl_int"
  end.

Definition gen_shr_int : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] =>
      match int_width cfg ct1, int_width cfg ct2 with
      | Some m1, Some m2 =>
          match ct1, ct2 with
          | CT_constant c1, CT_constant c2 =>
              let r := Z.shiftr c1 c2 in resize cfg (CT_constant r) rt (lit (signed_width r) r)
          | _, _ => resize cfg (CT_fint (m1 + 1)) rt (shr_core m1 e1 m2 e2)
          end
      | _, _ => fail "gen_shr_int"
      end
  | _, _ => fail "gen_shr_int"
  end.

Definition pow2_body (m1 : N) (e1 : exp) (n : N) : exp :=
  Ite (Cmp Bvslt e1 (lit m1 0)) (lit (2 + n + 1) 0) (shl_core 2 (lit 2 1) m1 e1 n).

Definition gen_pow2 : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1], [e1] =>
      match int_width cfg ct1, int_width cfg rt with
      | Some m1, Some n =>
          match ct1 with
          | CT_constant c => let r := PrimInt.pow2 c in resize cfg (CT_constant r) rt (lit (signed_width r) r)
          | _ => resize cfg (CT_fint (2 + n + 1)) rt (pow2_body m1 e1 n)
          end
      | _, _ => fail "gen_pow2"
      end
  | _, _ => fail "gen_pow2"
  end.

(** Constant folding, for any operation. *)
Lemma fold_ok cfg env rt r e cs :
  config_wf cfg → subtyp rt ST_int →
  resize cfg (CT_constant r) rt (lit (signed_width r) r) = Ok (e, cs) →
  valid rt (V_int r) →
  result_ok cfg env rt e cs (V_int r).
Proof.
  intros Hcfg Hrt Hg Hv.
  eapply (resize_ok cfg env (CT_constant r) rt ST_int); [done | done | done | exact Hg | | done].
  apply const_arg_ok.
Qed.

Lemma fold_total cfg rt r :
  subtyp rt ST_int →
  ∃ e cs, resize cfg (CT_constant r) rt (lit (signed_width r) r) = Ok (e, cs) ∧
    ∀ env, result_wf cfg env rt e cs.
Proof.
  intros Hrt. destruct (resize_total cfg (CT_constant r) rt ST_int (lit (signed_width r) r) I Hrt)
    as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. intros env. apply Hwf. by eapply has_sort_Bv; [apply eval_lit_Z |].
Qed.

Lemma const_value cfg env c e v : arg_ok cfg env (CT_constant c) e v → v = V_int c.
Proof. intros (s & _ & [[Hv _] Henc]). destruct v; simpl in *; try contradiction. by subst. Qed.

Theorem gen_shl_int_correct_gen p :
  p.(prim_args) = [ST_int; ST_int] → p.(prim_ret) = ST_int →
  (∀ a b v, p.(prim_sem) [V_int a; V_int b] = Some v → 0 ≤ b ∧ v = V_int (Z.shiftl a b)) →
  implements p gen_shl_int.
Proof.
  intros Hargs Hret Hsem.
  eapply implements2; [exact Hargs |].
  intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
  destruct (subtyp_int_width cfg ct1 H1) as (m1 & Hm1).
  destruct (subtyp_int_width cfg ct2 H2) as (m2 & Hm2).
  destruct (subtyp_int_width cfg rt Hrt) as (n & Hn).
  unfold gen_shl_int. rewrite Hm1, Hm2, Hn.
  (* The general path *)
  assert (Hgen :
    ∃ e cs, resize cfg (CT_fint (m1 + n + 1)) rt (shl_core m1 e1 m2 e2 n) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              result_wf cfg env rt e cs) ∧
      (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
         p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
  { destruct (resize_total cfg (CT_fint (m1 + n + 1)) rt ST_int (shl_core m1 e1 m2 e2 n) I Hrt)
      as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1 Hs2. apply Hwf.
      destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs1) as (x & Hx).
      destruct (int_has_sort cfg env ct2 m2 e2 Hm2 Hs2) as (s & Hs).
      destruct (eval_shl_core env m1 e1 x m2 e2 s n Hx Hs) as (y & Hy & _). by eexists.
    - intros env v1 v2 v Ha1 Ha2 Hs Hv.
      destruct (int_arg cfg env ct1 m1 e1 v1 Hm1 Ha1) as (i1 & x & -> & Hx & Hsx & _).
      destruct (int_arg cfg env ct2 m2 e2 v2 Hm2 Ha2) as (i2 & s & -> & Hs' & Hss & _).
      destruct (Hsem _ _ _ Hs) as (Hi2 & ->).
      destruct (eval_shl_core env m1 e1 x m2 e2 s n Hx Hs') as (y & Hy & Hyv).
      rewrite Z.shiftl_mul_pow2 in Hv |- * by done.
      eapply (shl_result cfg env rt (m1 + n + 1)); [done | done | exact Hn | lia | exact Hg | exact Hy | done | | done].
      rewrite Hyv by lia. by rewrite Hsx, Hss. }
  destruct ct1, ct2; try discriminate; try exact Hgen.
  (* Both constants: fold *)
  destruct (fold_total cfg rt (Z.shiftl c c0) Hrt) as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. split; [intros env _ _; apply Hwf |].
  intros env v1 v2 v Ha1 Ha2 Hs Hv.
  rewrite (const_value _ _ _ _ _ Ha1), (const_value _ _ _ _ _ Ha2) in Hs.
  destruct (Hsem _ _ _ Hs) as (_ & ->). by eapply fold_ok.
Qed.

Theorem gen_shr_int_correct_gen p :
  p.(prim_args) = [ST_int; ST_int] → p.(prim_ret) = ST_int →
  (∀ a b v, p.(prim_sem) [V_int a; V_int b] = Some v → 0 ≤ b ∧ v = V_int (Z.shiftr a b)) →
  implements p gen_shr_int.
Proof.
  intros Hargs Hret Hsem.
  eapply implements2; [exact Hargs |].
  intros cfg ct1 ct2 rt e1 e2 Hcfg H1 H2 Hrt. rewrite Hret in Hrt.
  destruct (subtyp_int_width cfg ct1 H1) as (m1 & Hm1).
  destruct (subtyp_int_width cfg ct2 H2) as (m2 & Hm2).
  unfold gen_shr_int. rewrite Hm1, Hm2.
  assert (Hgen :
    ∃ e cs, resize cfg (CT_fint (m1 + 1)) rt (shr_core m1 e1 m2 e2) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              result_wf cfg env rt e cs) ∧
      (∀ env v1 v2 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 →
         p.(prim_sem) [v1; v2] = Some v → valid rt v → result_ok cfg env rt e cs v)).
  { destruct (resize_total cfg (CT_fint (m1 + 1)) rt ST_int (shr_core m1 e1 m2 e2) I Hrt)
      as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1 Hs2. apply Hwf.
      destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs1) as (x & Hx).
      destruct (int_has_sort cfg env ct2 m2 e2 Hm2 Hs2) as (s & Hs).
      destruct (eval_shr_core env m1 e1 x m2 e2 s Hx Hs) as (y & Hy & _). by eexists.
    - intros env v1 v2 v Ha1 Ha2 Hs Hv.
      destruct (int_arg cfg env ct1 m1 e1 v1 Hm1 Ha1) as (i1 & x & -> & Hx & Hsx & _).
      destruct (int_arg cfg env ct2 m2 e2 v2 Hm2 Ha2) as (i2 & s & -> & Hs' & Hss & _).
      destruct (Hsem _ _ _ Hs) as (Hi2 & ->).
      destruct (eval_shr_core env m1 e1 x m2 e2 s Hx Hs') as (y & Hy & Hyv).
      eapply (resize_ok cfg env (CT_fint (m1 + 1)) rt ST_int); [done | done | done | exact Hg | | done].
      eapply fint_arg_ok; [exact Hy | | ].
      + rewrite Hyv by lia. by rewrite Hsx, Hss.
      + rewrite <- Hsx, <- Hss, <- Hyv by lia. apply in_signed_range_signed. lia. }
  destruct ct1, ct2; try discriminate; try exact Hgen.
  destruct (fold_total cfg rt (Z.shiftr c c0) Hrt) as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. split; [intros env _ _; apply Hwf |].
  intros env v1 v2 v Ha1 Ha2 Hs Hv.
  rewrite (const_value _ _ _ _ _ Ha1), (const_value _ _ _ _ _ Ha2) in Hs.
  destruct (Hsem _ _ _ Hs) as (_ & ->). by eapply fold_ok.
Qed.

Theorem gen_pow2_correct : implements pow2_prim gen_pow2.
Proof.
  eapply implements1; [reflexivity |].
  intros cfg ct1 rt e1 Hcfg H1 Hrt.
  destruct (subtyp_int_width cfg ct1 H1) as (m1 & Hm1).
  destruct (subtyp_int_width cfg rt Hrt) as (n & Hn).
  unfold gen_pow2. rewrite Hm1, Hn.
  (* The body evaluates to a bitvector, and to [2 ^ min x n] for non-negative [x] *)
  assert (Hbody : ∀ env (x : bv m1), eval env e1 = Some (Bv m1 x) →
    ∃ y : bv (2 + n + 1), eval env (pow2_body m1 e1 n) = Some (Bv _ y) ∧
      bv_signed y = if bv_signed x <? 0 then 0 else 1 * 2 ^ Z.min (bv_signed x) (Z.of_N n)).
  { intros env x Hx.
    pose proof (eval_cmp env Bvslt e1 (lit m1 0) m1 x _ Hx (eval_lit_Z env m1 0)) as Hc.
    destruct (eval_shl_core env 2 (lit 2 1) (Z_to_bv 2 1) m1 e1 x n (eval_lit_Z env 2 1) Hx)
      as (y & Hy & Hyv).
    eexists. split; [exact (eval_ite_bv env _ _ _ _ _ _ _ Hc (eval_lit_Z env _ 0) Hy) |].
    simpl. rewrite signed_zero.
    destruct (Z.ltb_spec (bv_signed x) 0); [by rewrite signed_zero |].
    rewrite Hyv by lia. by vm_compute (bv_signed (Z_to_bv 2 1)). }
  assert (Hgen :
    ∃ e cs, resize cfg (CT_fint (2 + n + 1)) rt (pow2_body m1 e1 n) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
      (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → prim_sem pow2_prim [v1] = Some v → valid rt v →
         result_ok cfg env rt e cs v)).
  { destruct (resize_total cfg (CT_fint (2 + n + 1)) rt ST_int (pow2_body m1 e1 n) I Hrt)
      as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs. apply Hwf.
      destruct (int_has_sort cfg env ct1 m1 e1 Hm1 Hs) as (x & Hx).
      destruct (Hbody env x Hx) as (y & Hy & _). by eexists.
    - intros env v1 v Ha Hs Hv.
      destruct (int_arg cfg env ct1 m1 e1 v1 Hm1 Ha) as (i & x & -> & Hx & Hsx & _).
      simpl in Hs. injection Hs as <-. unfold PrimInt.pow2 in *.
      destruct (Hbody env x Hx) as (y & Hy & Hyv). rewrite Hsx in Hyv.
      destruct (Z.ltb_spec i 0) as [Hneg | Hnn].
      + rewrite Z.pow_neg_r in Hv |- * by done.
        eapply (resize_ok cfg env (CT_fint (2 + n + 1)) rt ST_int); [done | done | done | exact Hg | | done].
        eapply fint_arg_ok; [exact Hy | done |]. rewrite <- Hyv. apply in_signed_range_signed. lia.
      + replace (2 ^ i) with (1 * 2 ^ i) in Hv |- * by lia.
        eapply (shl_result cfg env rt (2 + n + 1)); [done | done | exact Hn | lia | exact Hg | exact Hy | done | done | done]. }
  destruct ct1; try discriminate; try exact Hgen.
  destruct (fold_total cfg rt (PrimInt.pow2 c) Hrt) as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. split; [intros env _; apply Hwf |].
  intros env v1 v Ha Hs Hv.
  rewrite (const_value _ _ _ _ _ Ha) in Hs. simpl in Hs. injection Hs as <-. by eapply fold_ok.
Qed.

Ltac shift_sem_tac := intros ? ? ? H; simpl in H; unfold when in H; case_match; [| discriminate];
  injection H as <-; split; [lia | done].

Theorem gen_shl_int_correct : implements shl_int_prim gen_shl_int.
Proof. apply gen_shl_int_correct_gen; [done | done | shift_sem_tac]. Qed.

Theorem gen_shl_mach_int_correct : implements shl_mach_int_prim gen_shl_int.
Proof. apply gen_shl_int_correct_gen; [done | done | shift_sem_tac]. Qed.

Theorem gen_shr_int_correct : implements shr_int_prim gen_shr_int.
Proof. apply gen_shr_int_correct_gen; [done | done | shift_sem_tac]. Qed.

Theorem gen_shr_mach_int_correct : implements shr_mach_int_prim gen_shr_int.
Proof. apply gen_shr_int_correct_gen; [done | done | shift_sem_tac]. Qed.
