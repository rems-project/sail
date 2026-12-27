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

(** * A verified peephole optimiser for SMT terms

The generators are written to be correct for every combination of
types, so for common cases they produce terms with redundant
operations, such as masking with all ones or extracting every bit. We
remove these with [opt], which refines the semantics of terms:
whenever [e] evaluates to [s], so does [opt e].

[opt] also removes [Sbv_mk] when it is immediately taken apart, so
that intermediate variable-width bitvectors, which have no SMT-LIB
representation, are not left in the output.

[optimize g] runs [opt] on the result of a generator [g], and
preserves [implements]. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import micromega.Lia.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Stdlib Require Import Eqdep_dec.
From Sail Require Import OptionUtil.
From Sail Require Import Ast.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtEval.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.

Open Scope Z_scope.

(** ** Rewrite rules *)

(** [is_ones b] holds when every bit of [b] is set. *)
Definition is_ones {n} (b : bv n) : bool := Z.eqb (bv_unsigned b) (Z.ones (Z.of_N n)).

(** [covers m hi lo] holds when bits [hi] down to [lo] of [m] are set. *)
Definition covers (m : Z) (hi lo : N) : bool :=
  let l := Z.of_N (hi - lo + 1) in
  Z.eqb (Z.land (Z.shiftr m (Z.of_N lo)) (Z.ones l)) (Z.ones l).

(** Rewrite rules applied at the root of a term. *)
Definition step (e : exp) : exp :=
  match e with
  | Sbv_len (Sbv_mk l _) => l
  | Sbv_contents (Sbv_mk _ c) => c
  | Eq (Sbv_mk l1 c1) (Sbv_mk l2 c2) => And (Eq l1 l2) (Eq c1 c2)
  | Ite (Bool_lit b) t f => if b then t else f
  | Binop Bvand e1 (Bitvec_lit _ m) => if is_ones m then e1 else e
  | Binop Bvand (Bitvec_lit _ m) e2 => if is_ones m then e2 else e
  | Extract hi lo w e1 =>
      if N.eqb lo 0 && N.eqb (hi + 1) w then e1
      else
        match e1 with
        | Binop Bvand e2 (Bitvec_lit _ m) =>
            if covers (bv_unsigned m) hi lo then Extract hi lo w e2 else e
        | Binop Bvlshr e2 (Bitvec_lit _ k) =>
            if Z.of_N hi + bv_unsigned k <? Z.of_N w then
              Extract (hi + Z.to_N (bv_unsigned k)) (lo + Z.to_N (bv_unsigned k)) w e2
            else e
        | ZeroExtend w' k e2 | SignExtend w' k e2 =>
            if N.eqb w' w && N.ltb hi (w - k) then Extract hi lo (w - k) e2 else e
        | _ => e
        end
  | SignExtend w k (ZeroExtend w' k' e1) =>
      if N.ltb 0 k' && N.eqb w' (w - k) then ZeroExtend w (k + k') e1 else e
  | _ => e
  end.

(** Terms without variables. *)
Fixpoint closed (e : exp) : bool :=
  match e with
  | Var _ => false
  | Bool_lit _ | Bitvec_lit _ _ => true
  | Not e | Unop _ e | Extract _ _ _ e | ZeroExtend _ _ e | SignExtend _ _ e
  | Sbv_len e | Sbv_contents e => closed e
  | And e1 e2 | Or e1 e2 | Eq e1 e2 | Binop _ e1 e2 | Cmp _ e1 e2 | Concat e1 e2
  | Sbv_mk e1 e2 => closed e1 && closed e2
  | Ite c t f => closed c && closed t && closed f
  end.

(** Whether every shift in [e] is by a literal amount at most the
width. Evaluating a shift computes [Z.shiftl] with the full amount,
which the extracted code cannot do for large amounts, so we do not fold
such terms. Shifting by exactly the width is common, e.g. in the mask
for a full-length bitvector. *)
Fixpoint small_shifts (e : exp) : bool :=
  match e with
  | Var _ | Bool_lit _ | Bitvec_lit _ _ => true
  | Binop (Bvshl | Bvlshr | Bvashr) e1 e2 =>
      small_shifts e1 &&
      match e2 with
      | Bitvec_lit n k => Z.leb (bv_unsigned k) (Z.of_N n)
      | _ => false
      end
  | Not e | Unop _ e | Extract _ _ _ e | ZeroExtend _ _ e | SignExtend _ _ e
  | Sbv_len e | Sbv_contents e => small_shifts e
  | And e1 e2 | Or e1 e2 | Eq e1 e2 | Binop _ e1 e2 | Cmp _ e1 e2 | Concat e1 e2
  | Sbv_mk e1 e2 => small_shifts e1 && small_shifts e2
  | Ite c t f => small_shifts c && small_shifts t && small_shifts f
  end.

(** Constant folding: a closed boolean or bitvector term is replaced by
its value. *)
Definition fold (e : exp) : exp :=
  match e with
  | Bool_lit _ | Bitvec_lit _ _ | Var _ => e
  | _ =>
      if closed e && small_shifts e then
        match eval [] e with
        | Some (Bool b) => Bool_lit b
        | Some (Bv n x) => Bitvec_lit n x
        | _ => e
        end
      else e
  end.

(** Rules can enable each other at the root, e.g. removing a mask
under an [Extract] exposes a shift, so we apply them (and constant
folding) a few times. *)
Fixpoint steps (fuel : nat) (e : exp) : exp :=
  match fuel with
  | O => e
  | S fuel => steps fuel (step (fold e))
  end.

Fixpoint opt (e : exp) : exp :=
  steps 4
    match e with
    | Bool_lit _ | Bitvec_lit _ _ | Var _ => e
    | Not e => Not (opt e)
    | And e1 e2 => And (opt e1) (opt e2)
    | Or e1 e2 => Or (opt e1) (opt e2)
    | Eq e1 e2 => Eq (opt e1) (opt e2)
    | Ite c t f => Ite (opt c) (opt t) (opt f)
    | Unop op e => Unop op (opt e)
    | Binop op e1 e2 => Binop op (opt e1) (opt e2)
    | Cmp op e1 e2 => Cmp op (opt e1) (opt e2)
    | Concat e1 e2 => Concat (opt e1) (opt e2)
    | Extract hi lo w e => Extract hi lo w (opt e)
    | ZeroExtend w k e => ZeroExtend w k (opt e)
    | SignExtend w k e => SignExtend w k (opt e)
    | Sbv_mk l c => Sbv_mk (opt l) (opt c)
    | Sbv_len e => Sbv_len (opt e)
    | Sbv_contents e => Sbv_contents (opt e)
    end.

(** ** Soundness *)

Lemma Bv_inj' n m (x : bv n) (y : bv m) : Bv n x = Bv m y → n = m ∧ bv_unsigned x = bv_unsigned y.
Proof.
  intros H. injection H as -> H. apply inj_pair2_eq_dec in H; [by subst | apply N.eq_dec].
Qed.

Section sound.
  Context (env : env).

  Local Ltac evals :=
    cbn [eval option_bind] in *.

  Lemma step_sbv_len l c s : eval env (Sbv_len (Sbv_mk l c)) = Some s → eval env l = Some s.
  Proof.
    evals. destruct (eval env c) as [[| n x |] |]; try discriminate.
    destruct (eval env l) as [v |]; evals; try discriminate.
    destruct (as_bv (required_width n) v) eqn:E; evals; try discriminate.
    intros [= <-]. apply as_bv_Some in E. by subst.
  Qed.

  Lemma step_sbv_contents l c s : eval env (Sbv_contents (Sbv_mk l c)) = Some s → eval env c = Some s.
  Proof.
    evals. destruct (eval env c) as [[| n x |] |]; try discriminate.
    destruct (eval env l) as [v |]; evals; try discriminate.
    destruct (as_bv (required_width n) v) eqn:E; evals; try discriminate.
    by intros [= <-].
  Qed.

  Lemma eval_sbv_mk_inv l c s :
    eval env (Sbv_mk l c) = Some s →
    ∃ n l' x, s = Sbv n l' x ∧ eval env l = Some (Bv (required_width n) l') ∧ eval env c = Some (Bv n x).
  Proof.
    evals. destruct (eval env c) as [[| n x |] |]; try discriminate.
    destruct (eval env l) as [v |]; evals; try discriminate.
    destruct (as_bv (required_width n) v) eqn:E; evals; try discriminate.
    intros [= <-]. apply as_bv_Some in E. subst. eauto 10.
  Qed.

  Lemma step_sbv_eq l1 c1 l2 c2 s :
    eval env (Eq (Sbv_mk l1 c1) (Sbv_mk l2 c2)) = Some s →
    eval env (And (Eq l1 l2) (Eq c1 c2)) = Some s.
  Proof.
    remember (Sbv_mk l1 c1) as a1 eqn:Ea1. remember (Sbv_mk l2 c2) as a2 eqn:Ea2.
    intros H. cbn [eval option_bind] in H.
    destruct (eval env a1) as [v1 |] eqn:E1; [| discriminate].
    destruct (eval env a2) as [v2 |] eqn:E2; [| discriminate].
    subst a1 a2. revert H. cbn [eval option_bind].
    apply eval_sbv_mk_inv in E1 as (n1 & m1 & x1 & -> & Hl1 & Hc1).
    apply eval_sbv_mk_inv in E2 as (n2 & m2 & x2 & -> & Hl2 & Hc2).
    rewrite Hl1, Hl2, Hc1, Hc2. simpl.
    destruct (decide (n1 = n2)) as [<- |]; [| discriminate].
    rewrite !decide_True by done. done.
  Qed.

  Lemma step_ite_lit b t f s :
    eval env (Ite (Bool_lit b) t f) = Some s → eval env (if b then t else f) = Some s.
  Proof.
    intros H. cbn [eval option_bind] in H.
    destruct (eval env t) as [v1 |] eqn:E1; cbn [option_bind] in H; [| discriminate].
    destruct (eval env f) as [v2 |] eqn:E2; cbn [option_bind] in H; [| discriminate].
    case_decide; [| discriminate]. destruct b; by injection H as <-.
  Qed.

  Lemma eval_binop_inv op e1 e2 s :
    eval env (Binop op e1 e2) = Some s →
    ∃ n (x y : bv n), s = Bv n (SmtExp.eval_binop op x y) ∧ eval env e1 = Some (Bv n x) ∧ eval env e2 = Some (Bv n y).
  Proof.
    evals. destruct (eval env e1) as [[| n x |] |]; try discriminate.
    destruct (eval env e2) as [v |]; evals; try discriminate.
    destruct (as_bv n v) eqn:E; evals; try discriminate.
    intros [= <-]. apply as_bv_Some in E. subst. eauto 10.
  Qed.

  Lemma is_ones_and n (x : bv n) m : Z.eqb m (Z.ones (Z.of_N n)) = true → Z.land (bv_unsigned x) m = bv_unsigned x.
  Proof.
    intros ->%Z.eqb_eq. rewrite Z.land_ones by lia.
    pose proof (bv_unsigned_in_range n x) as Hr. unfold bv_modulus in Hr.
    apply Z.mod_small. lia.
  Qed.

  Lemma step_and_r e1 n m s :
    is_ones m = true →
    eval env (Binop Bvand e1 (Bitvec_lit n m)) = Some s → eval env e1 = Some s.
  Proof.
    intros Hm (n' & x & y & -> & H1 & H2)%eval_binop_inv.
    simpl in H2. assert (Hb : Bv n m = Bv n' y) by congruence. apply Bv_inj' in Hb as [-> Hy].
    rewrite H1. do 2 f_equal. apply bv_eq. simpl.
    rewrite bv_and_unsigned, <- Hy. symmetry. by apply is_ones_and.
  Qed.

  Lemma step_and_l e2 n m s :
    is_ones m = true →
    eval env (Binop Bvand (Bitvec_lit n m) e2) = Some s → eval env e2 = Some s.
  Proof.
    intros Hm (n' & x & y & -> & H1 & H2)%eval_binop_inv.
    simpl in H1. assert (Hb : Bv n m = Bv n' x) by congruence. apply Bv_inj' in Hb as [-> Hx].
    rewrite H2. do 2 f_equal. apply bv_eq. simpl.
    rewrite bv_and_unsigned, <- Hx, Z.land_comm. symmetry. by apply is_ones_and.
  Qed.
  Lemma Bv_eq_unsigned n m (x : bv n) (y : bv m) : n = m → bv_unsigned x = bv_unsigned y → Bv n x = Bv m y.
  Proof. intros <- H. f_equal. by apply bv_eq. Qed.

  Lemma eval_extract_inv hi lo w e s :
    eval env (Extract hi lo w e) = Some s →
    ∃ x : bv w, eval env e = Some (Bv w x) ∧ (lo ≤ hi < w)%N ∧
      s = Bv (hi - lo + 1) (bv_extract lo (hi - lo + 1) x).
  Proof.
    evals. destruct (eval env e) as [v |]; evals; [| discriminate].
    destruct (as_bv w v) as [x |] eqn:E; evals; [| discriminate].
    case_decide; [| discriminate]. intros [= <-].
    apply as_bv_Some in E. subst. eauto.
  Qed.

  Lemma step_extract_full hi lo w e s :
    (N.eqb lo 0 && N.eqb (hi + 1) w) = true →
    eval env (Extract hi lo w e) = Some s → eval env e = Some s.
  Proof.
    intros Hc (x & He & Hr & ->)%eval_extract_inv.
    apply andb_true_iff in Hc as [?%N.eqb_eq ?%N.eqb_eq]. subst.
    rewrite He. f_equal. apply Bv_eq_unsigned; [lia |].
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    replace (hi - 0 + 1)%N with (hi + 1)%N by lia.
    symmetry. apply bv_wrap_small, bv_unsigned_in_range.
  Qed.

  Lemma covers_spec m hi lo i :
    covers m hi lo = true → 0 ≤ i < Z.of_N (hi - lo + 1) → Z.testbit m (i + Z.of_N lo) = true.
  Proof.
    unfold covers. intros H%Z.eqb_eq Hi.
    apply (f_equal (λ z, Z.testbit z i)) in H.
    rewrite Z.land_spec, Z.shiftr_spec, Z.testbit_ones in H by lia.
    rewrite (proj2 (Z.leb_le 0 i)), (proj2 (Z.ltb_lt i _)) in H by lia.
    simpl in H. rewrite andb_true_r in H. exact H.
  Qed.

  Lemma step_extract_and hi lo w e n m s :
    covers (bv_unsigned m) hi lo = true →
    eval env (Extract hi lo w (Binop Bvand e (Bitvec_lit n m))) = Some s →
    eval env (Extract hi lo w e) = Some s.
  Proof.
    intros Hc (z & Hz & Hr & ->)%eval_extract_inv.
    apply eval_binop_inv in Hz as (n' & x & y & Hb & Hx & Hy).
    apply Bv_inj' in Hb as [<- Hzu].
    simpl in Hy. assert (Hm : Bv n m = Bv w y) by congruence. apply Bv_inj' in Hm as [_ Hmu].
    rewrite (eval_extract env e hi lo w x Hx Hr). f_equal. f_equal. apply bv_eq.
    rewrite !bv_extract_unsigned, Hzu. simpl. rewrite bv_and_unsigned, <- Hmu.
    apply Z.bits_inj'. intros i Hi.
    destruct (decide (i < Z.of_N (hi - lo + 1))).
    - rewrite !bv_wrap_spec_low, !Z.shiftr_spec, Z.land_spec by lia.
      rewrite (covers_spec (bv_unsigned m) hi lo i Hc) by lia. by rewrite andb_true_r.
    - rewrite !bv_wrap_spec_high by lia. done.
  Qed.

  Lemma step_extract_lshr hi lo w e n k s :
    (Z.of_N hi + bv_unsigned k <? Z.of_N w) = true →
    eval env (Extract hi lo w (Binop Bvlshr e (Bitvec_lit n k))) = Some s →
    eval env (Extract (hi + Z.to_N (bv_unsigned k)) (lo + Z.to_N (bv_unsigned k)) w e) = Some s.
  Proof.
    intros Hc%Z.ltb_lt (z & Hz & Hr & ->)%eval_extract_inv.
    apply eval_binop_inv in Hz as (n' & x & y & Hb & Hx & Hy).
    apply Bv_inj' in Hb as [<- Hzu].
    simpl in Hy. assert (Hk : Bv n k = Bv w y) by congruence. apply Bv_inj' in Hk as [_ Hku].
    pose proof (bv_unsigned_in_range n k) as Hkr.
    rewrite (eval_extract env e _ _ w x Hx) by lia. f_equal.
    apply Bv_eq_unsigned; [lia |].
    rewrite !bv_extract_unsigned, Hzu. simpl. rewrite bv_shiftr_unsigned, <- Hku, Z.shiftr_shiftr by lia.
    replace (hi + Z.to_N (bv_unsigned k) - (lo + Z.to_N (bv_unsigned k)) + 1)%N with (hi - lo + 1)%N by lia.
    do 2 f_equal. lia.
  Qed.

  Lemma eval_zero_extend_inv w k e s :
    eval env (ZeroExtend w k e) = Some s →
    ∃ x : bv (w - k), eval env e = Some (Bv (w - k) x) ∧ (k ≤ w)%N ∧ s = Bv w (bv_zero_extend w x).
  Proof.
    evals. destruct (eval env e) as [v |]; evals; [| discriminate].
    destruct (as_bv (w - k) v) as [x |] eqn:E; evals; [| discriminate].
    case_decide; [| discriminate]. intros [= <-].
    apply as_bv_Some in E. subst. eauto.
  Qed.

  Lemma step_extract_zext hi lo w w' k e s :
    (N.eqb w' w && N.ltb hi (w - k)) = true →
    eval env (Extract hi lo w (ZeroExtend w' k e)) = Some s →
    eval env (Extract hi lo (w - k) e) = Some s.
  Proof.
    intros Hc (z & Hz & Hr & ->)%eval_extract_inv.
    apply andb_true_iff in Hc as [->%N.eqb_eq Hhi%N.ltb_lt].
    apply eval_zero_extend_inv in Hz as (x & Hx & Hk & Hb).
    apply Bv_inj' in Hb as [_ Hzu].
    rewrite (eval_extract env e hi lo (w - k) x Hx) by lia. do 2 f_equal. apply bv_eq.
    rewrite !bv_extract_unsigned, Hzu, bv_zero_extend_unsigned by lia. done.
  Qed.

  Lemma eval_sign_extend_inv w k e s :
    eval env (SignExtend w k e) = Some s →
    ∃ x : bv (w - k), eval env e = Some (Bv (w - k) x) ∧ (k ≤ w)%N ∧ s = Bv w (bv_sign_extend w x).
  Proof.
    evals. destruct (eval env e) as [v |]; evals; [| discriminate].
    destruct (as_bv (w - k) v) as [x |] eqn:E; evals; [| discriminate].
    case_decide; [| discriminate]. intros [= <-].
    apply as_bv_Some in E. subst. eauto.
  Qed.

  Lemma testbit_signed n (x : bv n) j : 0 ≤ j < Z.of_N n → Z.testbit (bv_signed x) j = Z.testbit (bv_unsigned x) j.
  Proof.
    intros Hj. unfold bv_signed. rewrite bv_swrap_spec by lia.
    case_bool_decide; [done |]. f_equal. lia.
  Qed.

  Lemma step_extract_sext hi lo w w' k e s :
    (N.eqb w' w && N.ltb hi (w - k)) = true →
    eval env (Extract hi lo w (SignExtend w' k e)) = Some s →
    eval env (Extract hi lo (w - k) e) = Some s.
  Proof.
    intros Hc (z & Hz & Hr & ->)%eval_extract_inv.
    apply andb_true_iff in Hc as [->%N.eqb_eq Hhi%N.ltb_lt].
    apply eval_sign_extend_inv in Hz as (x & Hx & Hk & Hb).
    apply Bv_inj' in Hb as [_ Hzu].
    rewrite (eval_extract env e hi lo (w - k) x Hx) by lia. do 2 f_equal. apply bv_eq.
    rewrite !bv_extract_unsigned, Hzu, bv_sign_extend_unsigned.
    apply Z.bits_inj'. intros i Hi.
    destruct (decide (i < Z.of_N (hi - lo + 1))).
    - rewrite !bv_wrap_spec_low, !Z.shiftr_spec, bv_wrap_spec_low, testbit_signed by lia. done.
    - rewrite !bv_wrap_spec_high by lia. done.
  Qed.

  Lemma step_sext_zext w k w' k' e s :
    (N.ltb 0 k' && N.eqb w' (w - k)) = true →
    eval env (SignExtend w k (ZeroExtend w' k' e)) = Some s →
    eval env (ZeroExtend w (k + k') e) = Some s.
  Proof.
    intros [Hk'%N.ltb_lt ->%N.eqb_eq]%andb_true_iff H.
    remember (ZeroExtend (w - k) k' e) as z eqn:Ez.
    cbn [eval option_bind] in H.
    destruct (eval env z) as [v |] eqn:Ev; cbn [option_bind] in H; [| discriminate].
    destruct (as_bv (w - k) v) as [y |] eqn:Ey; cbn [option_bind] in H; [| discriminate].
    case_decide as Hkw; [| discriminate]. injection H as <-. subst z.
    apply as_bv_Some in Ey as ->.
    apply eval_zero_extend_inv in Ev as (x & Hx & Hk & Hb).
    cbn [eval option_bind].
    replace (w - (k + k'))%N with (w - k - k')%N by lia. rewrite Hx. cbn [option_bind].
    rewrite (proj2 (as_bv_Some _ _ x) eq_refl). cbn [option_bind]. rewrite decide_True by lia.
    do 2 f_equal. apply Bv_inj' in Hb as [_ Hyu]. apply bv_eq.
    rewrite bv_sign_extend_unsigned, bv_zero_extend_unsigned by lia.
    (* The top bit of [y] is zero, so its signed value is its unsigned value *)
    assert (Hs : bv_signed y = bv_unsigned x).
    { unfold bv_signed. rewrite Hyu, bv_zero_extend_unsigned by lia.
      pose proof (bv_unsigned_in_range _ x) as Hr.
      assert (bv_modulus (w - k - k') ≤ bv_half_modulus (w - k)).
      { pose proof (bv_half_modulus_twice (w - k) ltac:(lia)).
        pose proof (bv_modulus_le_mono (w - k - k' + 1) (w - k) ltac:(lia)).
        rewrite bv_modulus_add in *. change (bv_modulus 1) with 2 in *. lia. }
      apply bv_swrap_small. lia. }
    rewrite Hs. symmetry. apply bv_wrap_small.
    pose proof (bv_unsigned_in_range _ x). pose proof (bv_modulus_le_mono (w - k - k') w). lia.
  Qed.

  Lemma eval_closed e env' : closed e = true → eval env e = eval env' e.
  Proof.
    induction e; simpl; intros Hc; try discriminate;
      repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
      repeat match goal with IH : closed ?e = true → _, H : closed ?e = true |- _ =>
        rewrite (IH H); clear IH end;
      done.
  Qed.

  Lemma fold_sound e s : eval env e = Some s → eval env (fold e) = Some s.
  Proof.
    intros H. unfold fold. destruct e; try exact H.
    all: destruct (closed _) eqn:Hc; [| exact H]; destruct (small_shifts _); [| exact H].
    all: cbn [andb]; rewrite <- (eval_closed _ [] Hc), H; destruct s; done.
  Qed.

  Lemma step_sound e s : eval env e = Some s → eval env (step e) = Some s.
  Proof.
    intros H. unfold step.
    repeat case_match; subst; try exact H.
    all: first
      [ by apply (step_ite_lit _ _ _ _ H)
      | eapply step_sbv_len; exact H
      | eapply step_sbv_contents; exact H
      | eapply step_sbv_eq; exact H
      | eapply step_and_l; [eassumption | exact H]
      | eapply step_and_r; [eassumption | exact H]
      | eapply step_extract_full; [eassumption | exact H]
      | eapply step_extract_and; [eassumption | exact H]
      | eapply step_extract_lshr; [eassumption | exact H]
      | eapply step_extract_zext; [eassumption | exact H]
      | eapply step_extract_sext; [eassumption | exact H]
      | eapply step_sext_zext; [eassumption | exact H] ].
    (* A few cases leave unconstrained existentials of type [exp]
       behind; any term will do. *)
    Unshelve. all: exact (Bool_lit true).
  Qed.

  Lemma steps_sound fuel e s : eval env e = Some s → eval env (steps fuel e) = Some s.
  Proof. revert e. induction fuel; intros e H; simpl; [done |]. by apply IHfuel, step_sound, fold_sound. Qed.

  (** [H] is false when a subterm does not evaluate. *)
  Local Ltac stuck H :=
    exfalso; revert H; unfold option_bind;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    intros ?; discriminate.

  Local Ltac opt_child :=
    match goal with
    | IH : ∀ s, eval env ?e = Some s → eval env (opt ?e) = Some s, H : context [eval env ?e] |- _ =>
        let E := fresh "E" in
        destruct (eval env e) eqn:E in H; [rewrite (IH _ E) | stuck H];
        clear IH
    end.

  Lemma opt_sound e s : eval env e = Some s → eval env (opt e) = Some s.
  Proof.
    revert s. induction e; intros s H; cbn [opt]; apply steps_sound;
      cbn [eval] in H |- *; repeat opt_child; try exact H.
  Qed.
End sound.

(** ** Optimising generators *)

Definition optimize (g : generator) : generator := λ chk cts rt es,
  match g chk cts rt es with
  | Ok (e, cs) => Ok (opt e, List.map opt cs)
  | Error msg => Error msg
  end.

Lemma has_sort_opt env e srt : has_sort env e srt → has_sort env (opt e) srt.
Proof. intros (s & He & Hs). exists s. split; [by apply opt_sound | done]. Qed.

Lemma optimize_correct p g : implements p g → implements p (optimize g).
Proof.
  intros Hg chk cts rt es Hcts Hrt Hlen.
  destruct (Hg chk cts rt es Hcts Hrt Hlen) as (e & cs & He & Hwf & Hok).
  exists (opt e), (List.map opt cs). unfold optimize. rewrite He. split; [done |]. split.
  - intros env Hs. destruct (Hwf env Hs) as [He' Hcs]. split; [by apply has_sort_opt |].
    apply Forall_fmap. eapply Forall_impl; [| exact Hcs]. intros c. apply has_sort_opt.
  - intros env vs v Ha Hsem Hv. destruct (Hok env vs v Ha Hsem Hv) as (Hcwf & Hsound & Hexact).
    (* Every check evaluates, so it evaluates to the same boolean after [opt] *)
    assert (Hpass : checks_pass env (List.map opt cs) ↔ checks_pass env cs).
    { unfold checks_pass. rewrite Forall_fmap. split; intros Hp.
      - unfold checks_wf in Hcwf. rewrite Forall_forall in Hp, Hcwf |- *. intros c Hin.
        destruct (Hcwf c Hin) as (b & Hb). specialize (Hp c Hin). simpl in Hp.
        rewrite (opt_sound env c _ Hb) in Hp. by rewrite Hb, Hp.
      - eapply Forall_impl; [| exact Hp]. intros c Hc. by apply opt_sound. }
    split; [| split].
    + unfold checks_wf. apply Forall_fmap. eapply Forall_impl; [| exact Hcwf].
      intros c (b & Hb). exists b. by apply opt_sound.
    + intros Hp%Hpass. destruct (Hsound Hp) as (s & Hs & Hr). exists s. split; [by apply opt_sound | done].
    + intros Hf. apply Hpass. by apply Hexact.
Qed.
