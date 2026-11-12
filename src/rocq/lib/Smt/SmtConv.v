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

(** * Verified SMT generation for conversions between bitvectors and integers

[sail_unsigned] zero-extends the contents of the bitvector by one bit, so
that the result is a non-negative signed integer. [sail_signed]
sign-extends the contents from the length [L] of the bitvector to the
view width [K]; for a fixed-width bitvector the bitvector itself is
already the signed integer. In both cases the integer is then resized
into the return type, which emits the overflow check for [CT_lint]. *)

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
From Sail Require Import Smt.SmtShift.

Open Scope Z_scope.
Open Scope gen_scope.

(** ** Unsigned *)

Definition gen_unsigned : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1], [e1] =>
      match bits_max cfg ct1 with
      | Some K =>
          let* v1 := view cfg ct1 K e1 in
          resize cfg (CT_fint (K + 1)) rt (uint_of K (Sbv_contents v1))
      | None => fail "gen_unsigned"
      end
  | _, _ => fail "gen_unsigned"
  end.

Theorem gen_unsigned_correct : implements unsigned_prim gen_unsigned.
Proof.
  eapply implements1; [reflexivity |].
  intros cfg ct1 rt e1 Hcfg H1 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in H1.
  destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
  unfold gen_unsigned. rewrite HK.
  destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
  destruct (resize_total cfg (CT_fint (K + 1)) rt ST_int (uint_of K (Sbv_contents v1)) I Hrt)
    as (e & cs & Hg & Hwf).
  exists e, cs. rewrite Hv1, bind_Ok_nil, Hg. split; [done |]. split.
  - intros env Hs1. apply Hwf.
    destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
    destruct (eval_uint_of env K _ c1 (eval_sbv_contents env v1 K l1 c1 He1)) as (a & Ha & _).
    eexists. split; [exact Ha | done].
  - intros env a1 v Ha1 Hs Hv.
    destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
      as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
    rewrite Hv1 in Hv1'. injection Hv1' as <-.
    simpl in Hs. injection Hs as <-.
    destruct (eval_uint_of env K _ c1 (eval_sbv_contents env v1 K l1 c1 He1)) as (a & Ha & Hsa).
    eapply (resize_ok cfg env (CT_fint (K + 1)) rt ST_int); [done | done | done | exact Hg | | done].
    assert (Hua : bv_signed a = PrimBits.uint x) by (rewrite Hsa, Hc1; done).
    eapply fint_arg_ok; [exact Ha | exact Hua |].
    rewrite <- Hua. apply in_signed_range_signed. lia.
Qed.

(** ** Signed *)

Definition gen_signed : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1], [e1] =>
      match ct1 with
      | CT_fbits n => resize cfg (CT_fint n) rt e1
      | _ =>
          match bits_max cfg ct1 with
          | Some K =>
              let* v1 := view cfg ct1 K e1 in
              resize cfg (CT_fint K) rt (sext_K K (Sbv_len v1) (Sbv_contents v1))
          | None => fail "gen_signed"
          end
      end
  | _, _ => fail "gen_signed"
  end.

Theorem gen_signed_correct : implements signed_prim gen_signed.
Proof.
  eapply implements1; [reflexivity |].
  intros cfg ct1 rt e1 Hcfg H1 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in H1.
  destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
  assert (Hgen :
    ∃ e cs, (let* v1 := view cfg ct1 K e1 in
             resize cfg (CT_fint K) rt (sext_K K (Sbv_len v1) (Sbv_contents v1))) = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
      (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → prim_sem signed_prim [v1] = Some v → valid rt v →
         result_ok cfg env rt e cs v)).
  { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
    destruct (resize_total cfg (CT_fint K) rt ST_int (sext_K K (Sbv_len v1) (Sbv_contents v1)) I Hrt)
      as (e & cs & Hg & Hwf).
    exists e, cs. rewrite Hv1, bind_Ok_nil, Hg. split; [done |]. split.
    - intros env Hs1. apply Hwf.
      destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
      destruct (eval_sext_K env K _ _ l1 c1 (eval_sbv_len env v1 K l1 c1 He1) (eval_sbv_contents env v1 K l1 c1 He1))
        as (s & Hs & _).
      eexists. split; [exact Hs | done].
    - intros env a1 v Ha1 Hs Hv.
      destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
        as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
      rewrite Hv1 in Hv1'. injection Hv1' as <-.
      simpl in Hs. destruct (0 <? PrimBits.width x) eqn:Hw; simpl in Hs; [| discriminate].
      injection Hs as <-. apply Z.ltb_lt in Hw. unfold PrimBits.width in Hw.
      destruct (eval_sext_K env K _ _ l1 c1 (eval_sbv_len env v1 K l1 c1 He1) (eval_sbv_contents env v1 K l1 c1 He1))
        as (s & Hs & Hsv).
      assert (Hss : bv_signed s = PrimBits.sint x).
      { rewrite (Hsv (bvn_n x)) by (try done; rewrite Hc1; apply bvn_unsigned_bound).
        unfold PrimBits.sint. by rewrite signed_of_bvn, Hc1. }
      eapply (resize_ok cfg env (CT_fint K) rt ST_int); [done | done | done | exact Hg | | done].
      eapply fint_arg_ok; [exact Hs | exact Hss |].
      rewrite <- Hss. apply in_signed_range_signed. lia. }
  unfold gen_signed.
  destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
  destruct (resize_total cfg (CT_fint n) rt ST_int e1 I Hrt) as (e & cs & Hg & Hwf).
  exists e, cs. split; [done |]. split; [intros env Hs1; apply Hwf; exact Hs1 |].
  intros env a1 v Ha1 Hs Hv.
  destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
  simpl in Hs. destruct (0 <? PrimBits.width (bv_to_bvn x)) eqn:Hw; simpl in Hs; [| discriminate].
  injection Hs as <-. apply Z.ltb_lt in Hw. unfold PrimBits.width in Hw. simpl in Hw.
  eapply (resize_ok cfg env (CT_fint n) rt ST_int); [done | done | done | exact Hg | | done].
  apply (fint_arg_ok cfg env n e1 x); [exact Hx | done |]. apply (in_signed_range_signed n x). lia.
Qed.
