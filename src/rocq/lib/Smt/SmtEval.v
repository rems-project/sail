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

(** * Lemmas about [eval]

Lemmas for evaluating each SMT operation. The widths of SMT terms are
often only propositionally equal to the widths we want (e.g. [hi - lo + 1]
rather than [n]), so the lemmas avoid casts: results are stated as
existentials over a bitvector of the required width, together with its
unsigned or signed value. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import micromega.Lia.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import OptionUtil.
From Sail Require Import Smt.SmtExp.

Open Scope Z_scope.

From Stdlib Require Import Eqdep_dec.

Lemma Bv_inj n (x y : bv n) : Bv n x = Bv n y → x = y.
Proof. intros H. injection H. apply inj_pair2_eq_dec, N.eq_dec. Qed.

Lemma Sbv_inj n (l1 l2 : bv (required_width n)) (x y : bv n) :
  Sbv n l1 x = Sbv n l2 y → l1 = l2 ∧ x = y.
Proof.
  intros H. injection H. intros H1 H2.
  split; by apply inj_pair2_eq_dec in H1, H2; try apply N.eq_dec.
Qed.

Lemma as_bv_Some n v y : as_bv n v = Some y ↔ v = Bv n y.
Proof.
  destruct v as [| m x |]; simpl; try (split; discriminate).
  unfold bvn_to_bv. simpl.
  destruct (decide (m = n)) as [-> | Hne].
  - simpl. split; [by intros [= ->] | by intros ->%Bv_inj].
  - split; [discriminate | intros [= ->]; done].
Qed.

Lemma bvn_to_bv_self n (x : bv n) : bvn_to_bv n x = Some x.
Proof. exact (proj2 (as_bv_Some n (Bv n x) x) eq_refl). Qed.

(** [as_bv] (which [simpl] unfolds to [bvn_to_bv]) succeeds whenever the
widths are (propositionally) equal. *)
Lemma as_bv_width n m (x : bv m) :
  m = n → ∃ y, bvn_to_bv n x = Some y ∧ bv_unsigned y = bv_unsigned x.
Proof. intros <-. exists x. split; [apply bvn_to_bv_self | done]. Qed.

Lemma bv_signed_width_eq n m (x : bv n) (y : bv m) :
  n = m → bv_unsigned x = bv_unsigned y → bv_signed x = bv_signed y.
Proof. intros <- H. unfold bv_signed. by rewrite H. Qed.

Section eval.
  Context (ρ : env).

  Lemma eval_lit n x : eval ρ (Bitvec_lit n x) = Some (Bv n x).
  Proof. done. Qed.

  Lemma eval_bool_lit b : eval ρ (Bool_lit b) = Some (Bool b).
  Proof. done. Qed.

  Lemma eval_not e b : eval ρ e = Some (Bool b) → eval ρ (Not e) = Some (Bool (negb b)).
  Proof. simpl. by intros ->. Qed.

  Lemma eval_eq_bv e1 e2 n (x y : bv n) :
    eval ρ e1 = Some (Bv n x) →
    eval ρ e2 = Some (Bv n y) →
    eval ρ (Eq e1 e2) = Some (Bool (bool_decide (bv_unsigned x = bv_unsigned y))).
  Proof. simpl. intros -> ->. simpl. by rewrite decide_True. Qed.

  Lemma eval_cmp op e1 e2 n (x y : bv n) :
    eval ρ e1 = Some (Bv n x) →
    eval ρ e2 = Some (Bv n y) →
    eval ρ (Cmp op e1 e2) = Some (Bool (eval_cmpop op x y)).
  Proof.
    simpl. intros -> ->. simpl.
    by rewrite bvn_to_bv_self.
  Qed.

  Lemma eval_binop op e1 e2 n (x y : bv n) :
    eval ρ e1 = Some (Bv n x) →
    eval ρ e2 = Some (Bv n y) →
    eval ρ (Binop op e1 e2) = Some (Bv n (eval_binop op x y)).
  Proof.
    simpl. intros -> ->. simpl.
    by rewrite bvn_to_bv_self.
  Qed.

  Lemma eval_zero_extend e w k m (x : bv m) :
    eval ρ e = Some (Bv m x) →
    (m + k = w)%N →
    ∃ y : bv w, eval ρ (ZeroExtend w k e) = Some (Bv w y) ∧ bv_unsigned y = bv_unsigned x.
  Proof.
    intros He Hw. simpl. rewrite He. simpl.
    destruct (as_bv_width (w - k) m x) as (y & -> & Hy); [lia |]. simpl.
    rewrite decide_True by lia. eexists. split; [done |].
    rewrite bv_zero_extend_unsigned by lia. done.
  Qed.

  Lemma eval_sign_extend e w k m (x : bv m) :
    eval ρ e = Some (Bv m x) →
    (m + k = w)%N →
    ∃ y : bv w, eval ρ (SignExtend w k e) = Some (Bv w y) ∧ bv_signed y = bv_signed x.
  Proof.
    intros He Hw. simpl. rewrite He. simpl.
    destruct (as_bv_width (w - k) m x) as (y & -> & Hy); [lia |]. simpl.
    rewrite decide_True by lia. eexists. split; [done |].
    rewrite bv_sign_extend_signed by lia. apply bv_signed_width_eq; [lia | done].
  Qed.

  Lemma eval_extract e hi lo w (x : bv w) :
    eval ρ e = Some (Bv w x) →
    (lo ≤ hi < w)%N →
    eval ρ (Extract hi lo w e) = Some (Bv (hi - lo + 1) (bv_extract lo (hi - lo + 1) x)).
  Proof.
    intros He Hw. simpl. rewrite He. simpl.
    rewrite bvn_to_bv_self. simpl.
    by rewrite decide_True.
  Qed.

  Lemma eval_sbv_contents e n l (x : bv n) :
    eval ρ e = Some (Sbv n l x) → eval ρ (Sbv_contents e) = Some (Bv n x).
  Proof. simpl. by intros ->. Qed.

  Lemma eval_sbv_len e n l (x : bv n) :
    eval ρ e = Some (Sbv n l x) → eval ρ (Sbv_len e) = Some (Bv (required_width n) l).
  Proof. simpl. by intros ->. Qed.

  Lemma eval_sbv_mk len c n m (l : bv m) (x : bv n) :
    eval ρ c = Some (Bv n x) →
    eval ρ len = Some (Bv m l) →
    m = required_width n →
    ∃ l', eval ρ (Sbv_mk len c) = Some (Sbv n l' x) ∧ bv_unsigned l' = bv_unsigned l.
  Proof.
    intros Hc Hl Hm. simpl. rewrite Hc, Hl. simpl.
    destruct (as_bv_width (required_width n) m l) as (l' & -> & Hl'); [done |].
    by eexists.
  Qed.
  Lemma eval_ite_bv c t f b n (x y : bv n) :
    eval ρ c = Some (Bool b) →
    eval ρ t = Some (Bv n x) →
    eval ρ f = Some (Bv n y) →
    eval ρ (Ite c t f) = Some (Bv n (if b then x else y)).
  Proof.
    intros Hc Ht Hf. simpl. rewrite Hc, Ht, Hf. simpl.
    rewrite decide_True by done. by destruct b.
  Qed.

  Lemma eval_unop op e n (x : bv n) :
    eval ρ e = Some (Bv n x) → eval ρ (Unop op e) = Some (Bv n (eval_unop op x)).
  Proof. simpl. by intros ->. Qed.
End eval.
