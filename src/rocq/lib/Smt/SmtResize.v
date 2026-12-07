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

(** * Converting between Jib types

[resize cfg from to e] converts the SMT expression [e], which represents
a value at type [from], into one representing the same value at type [to],
where [from] and [to] are lowerings of the same Sail type. It generalises
[signed_size], [unsigned_size] and [smt_conversion] in [smt_gen.ml].

[resize] always succeeds for two lowerings of the same Sail type. An
overflow check is emitted only when the target is [CT_lint] or
[CT_lbits], and it fires exactly when the value does not fit. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import micromega.Lia.
From stdpp Require Import base.
From stdpp Require Import list.
From stdpp Require Import bitvector.definitions.

From Sail Require Import Ast.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtEval.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.

Open Scope Z_scope.
Open Scope gen_scope.

(** Types whose values may not fit, so conversions into them need an
    overflow check. *)
Definition may_overflow (ct : ctyp) : bool :=
  match ct with
  | CT_lint | CT_lbits => true
  | _ => false
  end.

(** The width of the SMT bitvector representing an integer type. *)
Definition int_width (cfg : config) (ct : ctyp) : option N :=
  match ct with
  | CT_lint => Some cfg.(cfg_lint_width)
  | CT_fint n => Some n
  | CT_constant c => Some (signed_width c)
  | _ => None
  end.

(** The maximum length of a variable-width bitvector type. *)
Definition var_width (cfg : config) (ct : ctyp) : option N :=
  match ct with
  | CT_lbits => Some cfg.(cfg_lbits_width)
  | CT_sbits n => Some n
  | _ => None
  end.

Definition lit (n : N) (z : Z) : exp := Bitvec_lit n (Z_to_bv n z).

Lemma eval_lit_Z env n z : eval env (lit n z) = Some (Bv n (Z_to_bv n z)).
Proof. done. Qed.

Definition overflow_if (b : bool) (c : exp) : gen unit :=
  if b then check c else ret tt.

Section resize.
  Context (cfg : config).

  (** Convert a constant [c] into an integer of width [n] at type [to]. *)
  Definition resize_int_const (to : ctyp) (n : N) (c : Z) : gen exp :=
    if in_signed_range_b n c then ret (lit n c)
    else overflow_if (may_overflow to) (Bool_lit true);; ret (lit n 0).

  (** Convert [e], an integer of width [m], into width [n] at type [to]. *)
  Definition resize_int_var (to : ctyp) (m n : N) (e : exp) : gen exp :=
    if N.eqb m n then ret e
    else if N.ltb m n then ret (SignExtend n (n - m) e)
    else if N.eqb n 0 then ret (lit 0 0)
    else
      let t := Extract (n - 1) 0 m e in
      (* The truncation is lossless exactly when sign-extending it back gives the original *)
      overflow_if (may_overflow to) (Not (Eq e (SignExtend m (m - n) t)));;
      ret t.

  Definition resize_int (from to : ctyp) (e : exp) : gen exp :=
    match int_width cfg from, int_width cfg to with
    | Some m, Some n =>
        match to, from with
        | CT_constant c, _ => ret (lit n c)
        | _, CT_constant c => resize_int_const to n c
        | _, _ => resize_int_var to m n e
        end
    | _, _ => fail "resize_int"
    end.

  (** From [CT_fbits m] into a variable-width type of maximum length [w]. *)
  Definition resize_fbits_var (to : ctyp) (m w : N) (e : exp) : gen exp :=
    if N.leb m w then
      ret (Sbv_mk (lit (required_width w) (Z.of_N m)) (ZeroExtend w (w - m) e))
    else
      overflow_if (may_overflow to) (Bool_lit true);;
      ret (Sbv_mk (lit (required_width w) 0) (lit w 0)).

  (** From a variable-width type of maximum length [w] into [CT_fbits n]. *)
  Definition resize_var_fbits (w n : N) (e : exp) : gen exp :=
    if N.eqb n 0 then ret (lit 0 0)
    else if N.leb n w then ret (Extract (n - 1) 0 w (Sbv_contents e))
    else ret (ZeroExtend n (n - w) (Sbv_contents e)).

  (** Between variable-width types of maximum lengths [w1] and [w2]. *)
  Definition resize_var_var (to : ctyp) (w1 w2 : N) (e : exp) : gen exp :=
    let iw1 := required_width w1 in
    let iw2 := required_width w2 in
    if N.eqb w1 w2 then ret e
    else if N.ltb w1 w2 then
      ret (Sbv_mk (ZeroExtend iw2 (iw2 - iw1) (Sbv_len e))
                  (ZeroExtend w2 (w2 - w1) (Sbv_contents e)))
    else
      overflow_if (may_overflow to) (Cmp Bvult (lit iw1 (Z.of_N w2)) (Sbv_len e));;
      ret (Sbv_mk (Extract (iw2 - 1) 0 iw1 (Sbv_len e))
                  (if N.eqb w2 0 then lit 0 0 else Extract (w2 - 1) 0 w1 (Sbv_contents e))).

  Definition resize_bits (from to : ctyp) (e : exp) : gen exp :=
    match from, to with
    (* Widths that differ are impossible for a valid value, but we still
       need a result of the right sort. *)
    | CT_fbits m, CT_fbits n => if N.eqb m n then ret e else ret (lit n 0)
    | CT_fbits m, _ =>
        match var_width cfg to with
        | Some w => resize_fbits_var to m w e
        | None => fail "resize_bits"
        end
    | _, CT_fbits n =>
        match var_width cfg from with
        | Some w => resize_var_fbits w n e
        | None => fail "resize_bits"
        end
    | _, _ =>
        match var_width cfg from, var_width cfg to with
        | Some w1, Some w2 => resize_var_var to w1 w2 e
        | _, _ => fail "resize_bits"
        end
    end.

  Definition resize (from to : ctyp) (e : exp) : gen exp :=
    match from, to with
    | CT_bool, CT_bool => ret e
    | _, _ =>
        if is_bits from && is_bits to then resize_bits from to e
        else resize_int from to e
    end.
End resize.

(** ** Arithmetic lemmas *)

Lemma bv_swrap_swrap n m z : (n ≤ m)%N → bv_swrap n (bv_swrap m z) = bv_swrap n z.
Proof.
  intros Hle.
  assert (∃ c, bv_swrap m z = z + c * bv_modulus n) as [c ->].
  { unfold bv_swrap, bv_wrap.
    exists (- 2 ^ Z.of_N (m - n) * ((z + bv_half_modulus m) / bv_modulus m)).
    rewrite Z.mod_eq by (unfold bv_modulus; apply Z.pow_nonzero; lia).
    assert (bv_modulus m = 2 ^ Z.of_N (m - n) * bv_modulus n) as ->.
    { unfold bv_modulus. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    lia. }
  unfold bv_swrap. f_equal.
  replace (z + c * bv_modulus n + bv_half_modulus n) with (z + bv_half_modulus n + c * bv_modulus n) by lia.
  apply bv_wrap_add_modulus.
Qed.

Lemma bv_swrap_id_iff n i : n ≠ 0%N → bv_swrap n i = i ↔ in_signed_range n i.
Proof.
  intros Hn. split.
  - intros <-. by apply bv_swrap_in_range.
  - apply bv_swrap_small.
Qed.

Lemma in_signed_range_mono n m i : (n ≤ m)%N → in_signed_range n i → in_signed_range m i.
Proof.
  unfold in_signed_range. intros Hle Hi.
  pose proof (bv_half_modulus_le_mono n m Hle). lia.
Qed.

Lemma in_signed_range_0 i : ¬ in_signed_range 0 i.
Proof. unfold in_signed_range. rewrite bv_half_modulus_0. lia. Qed.

Lemma required_width_bound n m : (n ≤ m)%N → 0 ≤ Z.of_N n < bv_modulus (required_width m).
Proof.
  intros Hle. unfold bv_modulus, required_width.
  pose proof (N.size_gt m) as H. apply N2Z.inj_lt in H. rewrite N2Z.inj_pow in H.
  rewrite N2Z.inj_add, Z.pow_add_r by lia. lia.
Qed.

Lemma required_width_mono n m : (n ≤ m)%N → (required_width n ≤ required_width m)%N.
Proof.
  intros Hle. unfold required_width.
  destruct (decide (n = 0%N)) as [-> | Hn]; [simpl; lia |].
  rewrite !N.size_log2 by lia. pose proof (N.log2_le_mono n m Hle). lia.
Qed.

Lemma bv_signed_extract_low m n (x : bv m) :
  (n ≤ m)%N → bv_signed (bv_extract 0 n x) = bv_swrap n (bv_signed x).
Proof.
  intros Hle. unfold bv_signed at 1.
  rewrite bv_extract_unsigned, Z.shiftr_0_r, bv_swrap_wrap.
  unfold bv_signed. by rewrite bv_swrap_swrap.
Qed.

Lemma bvn_unsigned_bound (b : bvn) : 0 ≤ bvn_unsigned b < bv_modulus b.(bvn_n).
Proof. apply bv_unsigned_in_range. Qed.

(** ** Representations of integers *)

Lemma int_arg cfg env ct n e v :
  int_width cfg ct = Some n →
  arg_ok cfg env ct e v →
  ∃ i (x : bv n), v = V_int i ∧ eval env e = Some (Bv n x) ∧ bv_signed x = i ∧
                  fits cfg ct v ∧ in_signed_range n i.
Proof.
  intros Hw (s & He & [Hf Henc]).
  destruct ct; simpl in Hw; try discriminate; injection Hw as <-;
    destruct s as [| n' x |], v; simpl in Henc; try contradiction;
    destruct Henc as [-> <-]; exists (bv_signed x), x; (split; [done |]); (split; [done |]);
    (split; [done |]); (split; [done |]); destruct Hf as [Hv Hf]; simpl in Hv, Hf.
  - done.
  - done.
  - rewrite Hv. apply signed_width_in_range.
Qed.

Lemma int_fits cfg ct n i :
  int_width cfg ct = Some n → valid ct (V_int i) → in_signed_range n i → fits cfg ct (V_int i).
Proof. intros Hw Hv Hr. destruct ct; simpl in *; try discriminate; injection Hw as <-; done. Qed.

Lemma int_fits_range cfg ct n i :
  int_width cfg ct = Some n → fits cfg ct (V_int i) → in_signed_range n i.
Proof.
  intros Hw [Hv Hf]. destruct ct; simpl in *; try discriminate; injection Hw as <-; try done.
  rewrite Hv. apply signed_width_in_range.
Qed.

Lemma int_result cfg env ct n e (y : bv n) i :
  int_width cfg ct = Some n →
  eval env e = Some (Bv n y) →
  bv_signed y = i →
  fits cfg ct (V_int i) →
  ∃ s, eval env e = Some s ∧ repr cfg ct s (V_int i).
Proof.
  intros Hw He Hy Hf. exists (Bv n y). split; [done |]. split; [done |].
  destruct ct; simpl in *; try discriminate; injection Hw as <-; done.
Qed.

Lemma result_ok_checks_wf cfg env rt e cs v :
  result_ok cfg env rt e cs v → checks_wf env cs.
Proof. by intros []. Qed.

(** A single check [c], which evaluates to [b]. *)
Lemma result_ok_one_check cfg env rt e c b v :
  eval env c = Some (Bool b) →
  (b = false ↔ fits cfg rt v) →
  (b = false → ∃ s, eval env e = Some s ∧ repr cfg rt s v) →
  result_ok cfg env rt e [c] v.
Proof.
  intros Hc Hb Hs. split; [| split].
  - constructor; [by eexists | constructor].
  - intros Hp. inversion Hp as [| ? ? Hc' _]; subst. rewrite Hc in Hc'.
    injection Hc' as ->. by apply Hs.
  - intros Hf. constructor; [| constructor]. rewrite Hc. f_equal. f_equal. by apply Hb.
Qed.

Lemma result_ok_impossible cfg env rt e v :
  ¬ fits cfg rt v →
  result_ok cfg env rt e [Bool_lit true] v.
Proof.
  intros Hnf. eapply result_ok_one_check; [reflexivity | | discriminate].
  split; [discriminate | done].
Qed.

Lemma Bv_cast n' n (x : bv n') :
  n' = n → ∃ y : bv n, Bv n' x = Bv n y ∧ bv_unsigned y = bv_unsigned x.
Proof. intros <-. by exists x. Qed.

Lemma int_width_valid_nonzero cfg ct n i :
  config_wf cfg → int_width cfg ct = Some n → valid ct (V_int i) → n ≠ 0%N.
Proof.
  intros [Hl _] Hw Hv. destruct ct; simpl in *; try discriminate; injection Hw as <-; try lia.
  - intros ->. by apply (in_signed_range_0 i).
  - unfold signed_width. lia.
Qed.

Lemma int_valid_range cfg ct n i :
  may_overflow ct = false → int_width cfg ct = Some n → valid ct (V_int i) → in_signed_range n i.
Proof.
  intros Ho Hw Hv. destruct ct; simpl in *; try discriminate; injection Hw as <-; try done.
  rewrite Hv. apply signed_width_in_range.
Qed.

Lemma lit_signed n c : in_signed_range n c → bv_signed (Z_to_bv n c) = c.
Proof. intros Hr. rewrite Z_to_bv_signed. by apply bv_swrap_small. Qed.

Lemma resize_int_const_correct cfg env to n c :
  int_width cfg to = Some n →
  valid to (V_int c) →
  ∃ e' cs, resize_int_const to n c = Ok (e', cs) ∧ result_ok cfg env to e' cs (V_int c).
Proof.
  intros Hn Hv. unfold resize_int_const.
  destruct (in_signed_range_b n c) eqn:Hr.
  - apply in_signed_range_b_spec in Hr.
    do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    eapply int_result; [done | apply eval_lit_Z | by apply lit_signed |].
    by eapply int_fits.
  - assert (¬ in_signed_range n c) as Hnr.
    { intros H%in_signed_range_b_spec. congruence. }
    destruct (may_overflow to) eqn:Ho.
    + do 2 eexists. split; [reflexivity |].
      apply result_ok_impossible. intros Hf. apply Hnr. by eapply int_fits_range.
    + exfalso. apply Hnr. by eapply int_valid_range.
Qed.

Lemma resize_int_var_correct cfg env to e m n (x : bv m) i :
  config_wf cfg →
  int_width cfg to = Some n →
  eval env e = Some (Bv m x) →
  bv_signed x = i →
  in_signed_range m i →
  valid to (V_int i) →
  ∃ e' cs, resize_int_var to m n e = Ok (e', cs) ∧ result_ok cfg env to e' cs (V_int i).
Proof.
  intros Hcfg Hn He Hx Hri Hv. unfold resize_int_var.
  destruct (N.eqb_spec m n) as [<- | Hmn].
  { do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    eapply int_result; [done.. |]. by eapply int_fits. }
  destruct (N.ltb_spec m n) as [Hlt | Hge].
  { do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    destruct (eval_sign_extend env e n (n - m) m x He) as (y & Hy & Hsy); [lia |].
    eapply int_result; [done | done | by rewrite Hsy |].
    eapply int_fits; [done.. |]. eapply in_signed_range_mono; [| done]. lia. }
  pose proof (int_width_valid_nonzero cfg to n i Hcfg Hn Hv) as Hn0.
  rewrite (proj2 (N.eqb_neq n 0) Hn0).
  (* The truncation [t] has signed value [bv_swrap n i] *)
  set (k := (n - 1 - 0 + 1)%N).
  assert (Hk : k = n) by (subst k; lia).
  pose proof (eval_extract env e (n - 1) 0 m x He ltac:(lia)) as Ht. fold k in Ht.
  destruct (Bv_cast k n (bv_extract 0 k x) Hk) as (y & Hky & Huy). rewrite Hky in Ht.
  assert (Hsy : bv_signed y = bv_swrap n i).
  { rewrite (bv_signed_width_eq n k y (bv_extract 0 k x)) by (done || lia).
    rewrite bv_signed_extract_low by lia. by rewrite Hk, Hx. }
  destruct (may_overflow to) eqn:Ho; simpl.
  - (* Checked: the check fires exactly when [i] does not fit in [n] bits *)
    destruct (eval_sign_extend env _ m (m - n) n y Ht) as (z & Hz & Hsz); [lia |].
    pose proof (eval_eq_bv env e _ m x z He Hz) as Heq.
    pose proof (eval_not env _ _ Heq) as Hc.
    do 2 eexists. split; [reflexivity |].
    eapply result_ok_one_check; [exact Hc | |].
    + rewrite negb_false_iff, bool_decide_eq_true.
      rewrite <- bv_eq, bv_eq_signed, Hsz, Hsy, Hx.
      split.
      * intros Hi. eapply int_fits; [done | done |]. apply bv_swrap_id_iff; [done | done].
      * intros Hf. symmetry. apply bv_swrap_id_iff; [done |]. by eapply int_fits_range.
    + rewrite negb_false_iff, bool_decide_eq_true.
      rewrite <- bv_eq, bv_eq_signed, Hsz, Hsy, Hx. intros Hi.
      eapply int_result; [done | done | rewrite Hsy; by symmetry |].
      eapply int_fits; [done | done |]. apply bv_swrap_id_iff; [done | by symmetry].
  - (* Unchecked: the Sail type guarantees that [i] fits *)
    pose proof (int_valid_range cfg to n i Ho Hn Hv) as Hr.
    do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    eapply int_result; [done | done | rewrite Hsy; by apply bv_swrap_small |].
    by eapply int_fits.
Qed.

Theorem resize_int_correct cfg env from to e v :
  config_wf cfg →
  is_Some (int_width cfg from) → is_Some (int_width cfg to) →
  arg_ok cfg env from e v →
  valid to v →
  ∃ e' cs, resize_int cfg from to e = Ok (e', cs) ∧ result_ok cfg env to e' cs v.
Proof.
  intros Hcfg [m Hm] [n Hn] Ha Hv.
  destruct (int_arg cfg env from m e v Hm Ha) as (i & x & -> & He & Hx & Hfrom & Hri).
  unfold resize_int. rewrite Hm, Hn.
  destruct to; try discriminate.
  (* Target is a constant *)
  3: { simpl in Hn, Hv. injection Hn as <-. subst.
       do 2 eexists. split; [reflexivity |].
       apply result_ok_no_checks; [| done]. intros _.
       eapply int_result; [done | apply eval_lit_Z | apply lit_signed, signed_width_in_range |].
       done. }
  all: destruct from; try discriminate.
  all: try (eapply resize_int_var_correct; done).
  (* Source is a constant *)
  all: destruct Hfrom as [Hc _]; simpl in Hc; subst; by apply resize_int_const_correct.
Qed.

(** ** Representations of bitvectors *)

Lemma fbits_arg cfg env m e v :
  arg_ok cfg env (CT_fbits m) e v →
  ∃ x : bv m, eval env e = Some (Bv m x) ∧ v = V_bitvector x.
Proof.
  intros (s & He & [_ Henc]). destruct s as [| n x |], v; simpl in Henc; try contradiction.
  destruct Henc as [-> <-]. by exists x.
Qed.

Lemma var_arg cfg env ct w e v :
  var_width cfg ct = Some w →
  arg_ok cfg env ct e v →
  ∃ b l (x : bv w), v = V_bitvector b ∧ eval env e = Some (Sbv w l x) ∧
    bv_unsigned l = Z.of_N b.(bvn_n) ∧ bv_unsigned x = bvn_unsigned b ∧ (b.(bvn_n) ≤ w)%N.
Proof.
  intros Hw (s & He & [[Hv Hf] Henc]).
  destruct ct; simpl in Hw; try discriminate; injection Hw as <-;
    destruct s as [| | n0 l x], v; simpl in Henc; try contradiction;
    destruct Henc as (-> & Hl & Hx); simpl in Hv, Hf; eauto 10.
Qed.

Lemma var_result cfg env ct w e n l (x : bv n) b :
  var_width cfg ct = Some w →
  n = w →
  eval env e = Some (Sbv n l x) →
  bv_unsigned l = Z.of_N b.(bvn_n) →
  bv_unsigned x = bvn_unsigned b →
  valid ct (V_bitvector b) →
  (b.(bvn_n) ≤ w)%N →
  ∃ s, eval env e = Some s ∧ repr cfg ct s (V_bitvector b).
Proof.
  intros Hw -> He Hl Hx Hv Hle. eexists. split; [done |].
  destruct ct; simpl in Hw; try discriminate; injection Hw as <-; repeat split; done.
Qed.

Lemma var_fits cfg ct w b :
  var_width cfg ct = Some w →
  fits cfg ct (V_bitvector b) → (b.(bvn_n) ≤ w)%N.
Proof. intros Hw [Hv Hf]. destruct ct; simpl in *; try discriminate; injection Hw as <-; done. Qed.

Lemma var_fits_intro cfg ct w b :
  var_width cfg ct = Some w →
  valid ct (V_bitvector b) → (b.(bvn_n) ≤ w)%N → fits cfg ct (V_bitvector b).
Proof. intros Hw Hv Hle. destruct ct; simpl in *; try discriminate; injection Hw as <-; done. Qed.

(** For a variable-width type that cannot overflow, [valid] bounds the length. *)
Lemma var_valid_bound cfg ct w b :
  var_width cfg ct = Some w → may_overflow ct = false →
  valid ct (V_bitvector b) → (b.(bvn_n) ≤ w)%N.
Proof. intros Hw Ho Hv. destruct ct; simpl in *; try discriminate; injection Hw as <-; done. Qed.

Lemma bv_modulus_le_mono n m : (n ≤ m)%N → bv_modulus n ≤ bv_modulus m.
Proof. intros Hle. unfold bv_modulus. apply Z.pow_le_mono_r; lia. Qed.

Lemma bvn_unsigned_lt (b : bvn) w : (b.(bvn_n) ≤ w)%N → 0 ≤ bvn_unsigned b < bv_modulus w.
Proof.
  intros Hle. pose proof (bvn_unsigned_bound b). pose proof (bv_modulus_le_mono _ _ Hle). lia.
Qed.

Lemma bvn_unsigned_width0 (b : bvn) : b.(bvn_n) = 0%N → bvn_unsigned b = 0.
Proof.
  intros H. pose proof (bvn_unsigned_bound b) as Hb. rewrite H, bv_modulus_0 in Hb. lia.
Qed.

Lemma lit_unsigned n z : 0 ≤ z < bv_modulus n → bv_unsigned (Z_to_bv n z) = z.
Proof. intros. rewrite Z_to_bv_unsigned. by apply bv_wrap_small. Qed.

Lemma fbits_result cfg env n e (y : bv n) b :
  eval env e = Some (Bv n y) →
  bv_unsigned y = bvn_unsigned b →
  b.(bvn_n) = n →
  ∃ s, eval env e = Some s ∧ repr cfg (CT_fbits n) s (V_bitvector b).
Proof.
  intros He Hy Hn. eexists. split; [done |]. split; [done |]. split; [done |].
  apply bvn_eq. done.
Qed.

Lemma resize_fbits_var_correct cfg env to e m w (x : bv m) :
  var_width cfg to = Some w →
  eval env e = Some (Bv m x) →
  valid to (V_bitvector x) →
  ∃ e' cs, resize_fbits_var to m w e = Ok (e', cs) ∧ result_ok cfg env to e' cs (V_bitvector x).
Proof.
  intros Hw He Hv. unfold resize_fbits_var.
  destruct (N.leb_spec m w) as [Hle | Hgt].
  - do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    destruct (eval_zero_extend env e w (w - m) m x He) as (y & Hy & Huy); [lia |].
    destruct (eval_sbv_mk env _ _ w _ _ y Hy (eval_lit_Z env (required_width w) (Z.of_N m)) eq_refl) as (l & Hl & Hul).
    eapply var_result; [done | done | exact Hl | | done | done | done].
    rewrite Hul. apply lit_unsigned, required_width_bound. done.
  - destruct (may_overflow to) eqn:Ho.
    + do 2 eexists. split; [reflexivity |].
      apply result_ok_impossible. intros Hf. eapply var_fits in Hf; [| done]. simpl in Hf. lia.
    + exfalso. eapply var_valid_bound in Hv; [| done | done]. simpl in Hv. lia.
Qed.

Lemma resize_var_fbits_correct cfg env e w n l (c : bv w) b :
  eval env e = Some (Sbv w l c) →
  bv_unsigned c = bvn_unsigned b →
  b.(bvn_n) = n →
  ∃ e' cs, resize_var_fbits w n e = Ok (e', cs) ∧ result_ok cfg env (CT_fbits n) e' cs (V_bitvector b).
Proof.
  intros He Hc Hn. unfold resize_var_fbits.
  pose proof (eval_sbv_contents env e w l c He) as Hct.
  pose proof (bvn_unsigned_bound b) as Hb. rewrite Hn in Hb.
  destruct (N.eqb_spec n 0) as [-> | Hn0].
  { do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [intros _ | by simpl].
    eapply fbits_result; [apply eval_lit_Z | | done].
    rewrite bvn_unsigned_width0 by done. apply lit_unsigned. rewrite bv_modulus_0. lia. }
  destruct (N.leb_spec n w) as [Hle | Hgt].
  - do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [intros _ | by simpl].
    pose proof (eval_extract env _ (n - 1) 0 w c Hct ltac:(lia)) as Ht.
    assert (Hk : (n - 1 - 0 + 1 = n)%N) by lia.
    destruct (Bv_cast _ n (bv_extract 0 (n - 1 - 0 + 1) c) Hk) as (y & Hky & Huy).
    rewrite Hky in Ht. eapply fbits_result; [exact Ht | | done].
    rewrite Huy, bv_extract_unsigned, Z.shiftr_0_r, Hk, bv_wrap_small; [done | lia].
  - do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [intros _ | by simpl].
    destruct (eval_zero_extend env _ n (n - w) w c Hct) as (y & Hy & Huy); [lia |].
    eapply fbits_result; [exact Hy | | done]. by rewrite Huy.
Qed.

Lemma resize_var_var_correct cfg env to e w1 w2 l (c : bv w1) b :
  var_width cfg to = Some w2 →
  eval env e = Some (Sbv w1 l c) →
  bv_unsigned l = Z.of_N b.(bvn_n) →
  bv_unsigned c = bvn_unsigned b →
  (b.(bvn_n) ≤ w1)%N →
  valid to (V_bitvector b) →
  ∃ e' cs, resize_var_var to w1 w2 e = Ok (e', cs) ∧ result_ok cfg env to e' cs (V_bitvector b).
Proof.
  intros Hw He Hl Hc Hle1 Hv. unfold resize_var_var.
  pose proof (eval_sbv_len env e w1 l c He) as Hlen.
  pose proof (eval_sbv_contents env e w1 l c He) as Hct.
  destruct (N.eqb_spec w1 w2) as [<- | Hne].
  { do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _. by eapply var_result. }
  destruct (N.ltb_spec w1 w2) as [Hlt | Hge].
  { do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _.
    pose proof (required_width_mono w1 w2 ltac:(lia)) as Hrw.
    destruct (eval_zero_extend env _ (required_width w2) (required_width w2 - required_width w1) _ l Hlen)
      as (l' & Hl' & Hul'); [lia |].
    destruct (eval_zero_extend env _ w2 (w2 - w1) w1 c Hct) as (c' & Hc' & Huc'); [lia |].
    destruct (eval_sbv_mk env _ _ w2 _ _ c' Hc' Hl' eq_refl) as (l'' & Hl'' & Hul'').
    eapply var_result; [done | done | exact Hl'' | | | done | lia]; congruence. }
  (* Narrowing: the result is correct whenever the length fits in [w2] *)
  assert (Hsound : (b.(bvn_n) ≤ w2)%N →
    ∃ s, eval env (Sbv_mk (Extract (required_width w2 - 1) 0 (required_width w1) (Sbv_len e))
                          (if N.eqb w2 0 then lit 0 0 else Extract (w2 - 1) 0 w1 (Sbv_contents e))) = Some s ∧
         repr cfg to s (V_bitvector b)).
  { intros Hle2.
    pose proof (eval_extract env _ (required_width w2 - 1) 0 (required_width w1) l Hlen) as Hl'.
    pose proof (required_width_mono w2 w1 Hge) as Hrw.
    specialize (Hl' ltac:(unfold required_width in *; lia)).
    assert (Hul' : bv_unsigned (bv_extract 0 (required_width w2 - 1 - 0 + 1) l) = Z.of_N b.(bvn_n)).
    { rewrite bv_extract_unsigned, Z.shiftr_0_r, Hl.
      replace (required_width w2 - 1 - 0 + 1)%N with (required_width w2) by (unfold required_width; lia).
      apply bv_wrap_small, required_width_bound. done. }
    destruct (N.eqb_spec w2 0) as [-> | Hw0].
    - destruct (eval_sbv_mk env _ _ 0 _ _ _ (eval_lit_Z env 0 0) Hl'
                  ltac:(unfold required_width; simpl; lia)) as (l'' & Hl'' & Hul'').
      eapply (var_result cfg env to 0); [done | done | exact Hl'' | congruence | | done | done].
      rewrite bvn_unsigned_width0 by lia. apply lit_unsigned. rewrite bv_modulus_0. lia.
    - pose proof (eval_extract env _ (w2 - 1) 0 w1 c Hct ltac:(lia)) as Hc'.
      destruct (eval_sbv_mk env _ _ _ _ _ _ Hc' Hl' ltac:(replace (w2 - 1 - 0 + 1)%N with w2 by lia; unfold required_width; lia))
        as (l'' & Hl'' & Hul'').
      eapply (var_result cfg env to w2 _ (w2 - 1 - 0 + 1) _ _ b Hw ltac:(lia) Hl''); [congruence | | done | done].
      + rewrite bv_extract_unsigned, Z.shiftr_0_r, Hc.
        replace (w2 - 1 - 0 + 1)%N with w2 by lia. apply bv_wrap_small, bvn_unsigned_lt. done. }
  destruct (may_overflow to) eqn:Ho; simpl.
  - (* Checked: the check fires exactly when the length exceeds [w2] *)
    pose proof (eval_cmp env Bvult _ _ _ _ _ (eval_lit_Z env (required_width w1) (Z.of_N w2)) Hlen) as Hcmp.
    do 2 eexists. split; [reflexivity |].
    eapply result_ok_one_check; [exact Hcmp | |].
    + simpl. rewrite lit_unsigned by (apply required_width_bound; lia). rewrite Hl, Z.ltb_ge.
      split.
      * intros ?. eapply var_fits_intro; [done | done | lia].
      * intros Hf. eapply var_fits in Hf; [| done]. lia.
    + simpl. rewrite lit_unsigned by (apply required_width_bound; lia). rewrite Hl, Z.ltb_ge.
      intros ?. apply Hsound. lia.
  - (* Unchecked: the Sail type guarantees the length fits *)
    do 2 eexists. split; [reflexivity |].
    apply result_ok_no_checks; [| done]. intros _. apply Hsound.
    by eapply var_valid_bound.
Qed.

Theorem resize_bits_correct cfg env from to e v :
  config_wf cfg →
  is_bits from = true → is_bits to = true →
  arg_ok cfg env from e v →
  valid to v →
  ∃ e' cs, resize_bits cfg from to e = Ok (e', cs) ∧ result_ok cfg env to e' cs v.
Proof.
  intros Hcfg Hf Ht Ha Hv.
  destruct from; try discriminate.
  (* From a variable-width bitvector *)
  1: destruct (var_arg cfg env CT_lbits _ e v eq_refl Ha) as (b & l & c & -> & He & Hl & Hc & Hle).
  2: destruct (var_arg cfg env (CT_sbits n) n e v eq_refl Ha) as (b & l & c & -> & He & Hl & Hc & Hle).
  1, 2: destruct to; try discriminate; unfold resize_bits; simpl;
    [by eapply resize_var_var_correct | by eapply resize_var_var_correct | by eapply resize_var_fbits_correct].
  (* From a fixed-width bitvector *)
  destruct (fbits_arg cfg env _ e v Ha) as (x & He & ->).
  destruct to; try discriminate; unfold resize_bits; simpl.
  1, 2: by eapply resize_fbits_var_correct.
  simpl in Hv. subst. rewrite N.eqb_refl. do 2 eexists. split; [reflexivity |].
  apply result_ok_no_checks; [| done]. intros _.
  by eapply fbits_result.
Qed.

Lemma resize_bits_eq cfg from to e :
  is_bits from = true → is_bits to = true → resize cfg from to e = resize_bits cfg from to e.
Proof. destruct from, to; simpl; done. Qed.

Lemma resize_int_eq cfg from to e :
  is_Some (int_width cfg from) → is_Some (int_width cfg to) →
  resize cfg from to e = resize_int cfg from to e.
Proof. intros [? Hf] [? Ht]. destruct from, to; simpl in *; done. Qed.

Theorem resize_correct cfg env from to t e v :
  config_wf cfg →
  subtyp from t → subtyp to t →
  arg_ok cfg env from e v →
  valid to v →
  ∃ e' cs, resize cfg from to e = Ok (e', cs) ∧ result_ok cfg env to e' cs v.
Proof.
  intros Hcfg Hf Ht Ha Hv.
  destruct t; destruct from; simpl in Hf; try contradiction; destruct to; simpl in Ht; try contradiction.
  all: try (rewrite resize_int_eq by (simpl; eauto); apply resize_int_correct; simpl; eauto).
  all: try (rewrite resize_bits_eq by done; apply resize_bits_correct; done).
  (* bool *)
  destruct Ha as (s & He & Hr). do 2 eexists. split; [reflexivity |].
  apply result_ok_no_checks; [| done]. intros _. by exists s.
Qed.

(** No overflow checks are emitted unless the target type can overflow. *)
Lemma resize_no_checks cfg from to e e' cs :
  may_overflow to = false →
  resize cfg from to e = Ok (e', cs) →
  cs = [].
Proof.
  intros Ho H.
  destruct from, to; simpl in Ho; try discriminate;
    unfold resize, resize_bits, resize_int, resize_int_const, resize_int_var,
      resize_fbits_var, resize_var_fbits, resize_var_var, overflow_if, ret, fail, bind in H; simpl in H;
    repeat (case_match; simpl in H; try discriminate); congruence.
Qed.

(** ** Totality

[resize] succeeds for any two lowerings of the same Sail type, and its
result and checks are well-sorted whenever its input is, whatever the
value of the input. *)

Lemma has_sort_bv env e n : has_sort env e (SBitVec n) → ∃ x : bv n, eval env e = Some (Bv n x).
Proof. intros ([| n' x |] & He & Hs); simpl in Hs; try discriminate. injection Hs as ->. eauto. Qed.

Lemma has_sort_sbv env e n : has_sort env e (SSbv n) → ∃ l (x : bv n), eval env e = Some (Sbv n l x).
Proof. intros ([| | n' l x] & He & Hs); simpl in Hs; try discriminate. injection Hs as ->. eauto. Qed.

Lemma has_sort_Bv env e n m (x : bv m) : eval env e = Some (Bv m x) → m = n → has_sort env e (SBitVec n).
Proof. intros He <-. by eexists. Qed.

Lemma has_sort_Sbv env e n m l (x : bv m) : eval env e = Some (Sbv m l x) → m = n → has_sort env e (SSbv n).
Proof. intros He <-. by eexists. Qed.

Lemma has_sort_Bool env e b : eval env e = Some (Bool b) → has_sort env e SBool.
Proof. intros He. by eexists. Qed.

Lemma int_width_sort cfg ct n : int_width cfg ct = Some n → ctyp_sort cfg ct = SBitVec n.
Proof. destruct ct; simpl; intros [=]; by subst. Qed.

Lemma var_width_sort cfg ct w : var_width cfg ct = Some w → ctyp_sort cfg ct = SSbv w.
Proof. destruct ct; simpl; intros [=]; by subst. Qed.

Lemma Forall_check_one env c : has_sort env c SBool → Forall (λ c, has_sort env c SBool) [c].
Proof. intros. by constructor. Qed.

Lemma resize_int_const_wf env to n c e' cs :
  resize_int_const to n c = Ok (e', cs) →
  has_sort env e' (SBitVec n) ∧ Forall (λ c, has_sort env c SBool) cs.
Proof.
  unfold resize_int_const, overflow_if.
  destruct (in_signed_range_b n c), (may_overflow to); simpl; intros [= <- <-];
    (split; [by eapply has_sort_Bv; [apply eval_lit_Z |] |]); repeat constructor; by eexists.
Qed.

Lemma resize_int_var_wf env to m n e (x : bv m) e' cs :
  eval env e = Some (Bv m x) →
  resize_int_var to m n e = Ok (e', cs) →
  has_sort env e' (SBitVec n) ∧ Forall (λ c, has_sort env c SBool) cs.
Proof.
  intros He. unfold resize_int_var.
  destruct (N.eqb_spec m n) as [<- | Hmn]; simpl.
  { intros [= <- <-]. split; [by eapply has_sort_Bv | constructor]. }
  destruct (N.ltb_spec m n) as [Hlt | Hge]; simpl.
  { intros [= <- <-]. split; [| constructor].
    destruct (eval_sign_extend env e n (n - m) m x He) as (y & Hy & _); [lia |].
    by eapply has_sort_Bv. }
  destruct (N.eqb_spec n 0) as [-> | Hn0]; simpl.
  { intros [= <- <-]. split; [by eapply has_sort_Bv; [apply eval_lit_Z |] | constructor]. }
  pose proof (eval_extract env e (n - 1) 0 m x He ltac:(lia)) as Ht.
  assert (Hc : has_sort env (Not (Eq e (SignExtend m (m - n) (Extract (n - 1) 0 m e)))) SBool).
  { destruct (eval_sign_extend env _ m (m - n) _ _ Ht) as (z & Hz & _); [lia |].
    eapply has_sort_Bool, eval_not, eval_eq_bv; [exact He | exact Hz]. }
  unfold overflow_if. destruct (may_overflow to); simpl; intros [= <- <-];
    (split; [eapply has_sort_Bv; [exact Ht | lia] |]); repeat constructor; done.
Qed.

Lemma resize_fbits_var_wf env to m w e (x : bv m) e' cs :
  eval env e = Some (Bv m x) →
  resize_fbits_var to m w e = Ok (e', cs) →
  has_sort env e' (SSbv w) ∧ Forall (λ c, has_sort env c SBool) cs.
Proof.
  intros He. unfold resize_fbits_var, overflow_if.
  destruct (N.leb_spec m w) as [Hle | Hgt]; simpl.
  - intros [= <- <-]. split; [| constructor].
    destruct (eval_zero_extend env e w (w - m) m x He) as (y & Hy & _); [lia |].
    destruct (eval_sbv_mk env _ _ w _ _ y Hy (eval_lit_Z env (required_width w) (Z.of_N m)) eq_refl)
      as (l & Hl & _).
    by eapply has_sort_Sbv.
  - assert (Hr : has_sort env (Sbv_mk (lit (required_width w) 0) (lit w 0)) (SSbv w)).
    { destruct (eval_sbv_mk env _ _ w _ _ _ (eval_lit_Z env w 0) (eval_lit_Z env (required_width w) 0) eq_refl)
        as (l & Hl & _).
      by eapply has_sort_Sbv. }
    destruct (may_overflow to); simpl; intros [= <- <-]; (split; [done |]); repeat constructor.
    by eexists.
Qed.

Lemma resize_var_fbits_wf env w n e l (c : bv w) e' cs :
  eval env e = Some (Sbv w l c) →
  resize_var_fbits w n e = Ok (e', cs) →
  has_sort env e' (SBitVec n) ∧ Forall (λ c, has_sort env c SBool) cs.
Proof.
  intros He. unfold resize_var_fbits.
  pose proof (eval_sbv_contents env e w l c He) as Hct.
  destruct (N.eqb_spec n 0) as [-> | Hn0]; simpl.
  { intros [= <- <-]. split; [by eapply has_sort_Bv; [apply eval_lit_Z |] | constructor]. }
  destruct (N.leb_spec n w) as [Hle | Hgt]; simpl; intros [= <- <-]; (split; [| constructor]).
  - eapply has_sort_Bv; [exact (eval_extract env _ (n - 1) 0 w c Hct ltac:(lia)) | lia].
  - destruct (eval_zero_extend env _ n (n - w) w c Hct) as (y & Hy & _); [lia |].
    by eapply has_sort_Bv.
Qed.

Lemma resize_var_var_wf env to w1 w2 e l (c : bv w1) e' cs :
  eval env e = Some (Sbv w1 l c) →
  resize_var_var to w1 w2 e = Ok (e', cs) →
  has_sort env e' (SSbv w2) ∧ Forall (λ c, has_sort env c SBool) cs.
Proof.
  intros He. unfold resize_var_var.
  pose proof (eval_sbv_len env e w1 l c He) as Hlen.
  pose proof (eval_sbv_contents env e w1 l c He) as Hct.
  destruct (N.eqb_spec w1 w2) as [<- | Hne]; simpl.
  { intros [= <- <-]. split; [by eapply has_sort_Sbv | constructor]. }
  destruct (N.ltb_spec w1 w2) as [Hlt | Hge]; simpl.
  { intros [= <- <-]. split; [| constructor].
    pose proof (required_width_mono w1 w2 ltac:(lia)) as Hrw.
    destruct (eval_zero_extend env _ (required_width w2) (required_width w2 - required_width w1) _ l Hlen)
      as (l' & Hl' & _); [lia |].
    destruct (eval_zero_extend env _ w2 (w2 - w1) w1 c Hct) as (c' & Hc' & _); [lia |].
    destruct (eval_sbv_mk env _ _ w2 _ _ c' Hc' Hl' eq_refl) as (l'' & Hl'' & _).
    by eapply has_sort_Sbv. }
  pose proof (required_width_mono w2 w1 Hge) as Hrw.
  pose proof (eval_extract env _ (required_width w2 - 1) 0 (required_width w1) l Hlen
                ltac:(unfold required_width in *; lia)) as Hl'.
  assert (Hr : has_sort env (Sbv_mk (Extract (required_width w2 - 1) 0 (required_width w1) (Sbv_len e))
                                    (if N.eqb w2 0 then lit 0 0 else Extract (w2 - 1) 0 w1 (Sbv_contents e)))
                        (SSbv w2)).
  { destruct (N.eqb_spec w2 0) as [-> | Hw0].
    - destruct (eval_sbv_mk env _ _ 0 _ _ _ (eval_lit_Z env 0 0) Hl'
                  ltac:(unfold required_width; simpl; lia)) as (l'' & Hl'' & _).
      by eapply has_sort_Sbv.
    - pose proof (eval_extract env _ (w2 - 1) 0 w1 c Hct ltac:(lia)) as Hc'.
      destruct (eval_sbv_mk env _ _ _ _ _ _ Hc' Hl'
                  ltac:(replace (w2 - 1 - 0 + 1)%N with w2 by lia; unfold required_width; lia))
        as (l'' & Hl'' & _).
      eapply has_sort_Sbv; [exact Hl'' | lia]. }
  unfold overflow_if. destruct (may_overflow to); simpl; intros [= <- <-]; (split; [done |]);
    repeat constructor.
  eapply has_sort_Bool, eval_cmp; [apply eval_lit_Z | exact Hlen].
Qed.

Lemma resize_Ok cfg from to t e :
  subtyp from t → subtyp to t → ∃ e' cs, resize cfg from to e = Ok (e', cs).
Proof.
  intros Hf Ht.
  destruct t; destruct from; simpl in Hf; try contradiction; destruct to; simpl in Ht; try contradiction;
    unfold resize, resize_bits, resize_int, resize_int_const, resize_int_var,
      resize_fbits_var, resize_var_fbits, resize_var_var, overflow_if; simpl;
    repeat case_match; simpl; eauto.
Qed.

Lemma resize_wf cfg env from to t e e' cs :
  subtyp from t → subtyp to t →
  resize cfg from to e = Ok (e', cs) →
  has_sort env e (ctyp_sort cfg from) →
  result_wf cfg env to e' cs.
Proof.
  intros Hf Ht.
  destruct t; destruct from; simpl in Hf; try contradiction; destruct to; simpl in Ht; try contradiction;
    unfold resize, resize_bits, resize_int; simpl; intros Hg Hs.
  (* Booleans *)
  all: try (injection Hg as <- <-; split; [done | constructor]).
  (* Integers *)
  all: try (apply has_sort_bv in Hs as (x & Hx);
            first [ by eapply resize_int_var_wf
                  | by eapply resize_int_const_wf
                  | injection Hg as <- <-; split; [by eapply has_sort_Bv; [apply eval_lit_Z |] | constructor] ]).
  (* Fixed-width bitvectors into variable-width *)
  all: try (apply has_sort_bv in Hs as (x & Hx); by eapply resize_fbits_var_wf).
  (* From variable-width bitvectors *)
  all: try (apply has_sort_sbv in Hs as (l & x & Hx);
            first [ by eapply resize_var_var_wf | by eapply resize_var_fbits_wf ]).
  (* Fixed to fixed *)
  all: destruct (N.eqb_spec n n0) as [<- | Hne]; injection Hg as <- <-; (split; [| constructor]); [done |].
  all: by eapply has_sort_Bv; [apply eval_lit_Z |].
Qed.

Theorem resize_total cfg from to t e :
  subtyp from t → subtyp to t →
  ∃ e' cs, resize cfg from to e = Ok (e', cs) ∧
    ∀ env, has_sort env e (ctyp_sort cfg from) → result_wf cfg env to e' cs.
Proof.
  intros Hf Ht. destruct (resize_Ok cfg from to t e Hf Ht) as (e' & cs & Hg).
  exists e', cs. split; [done |]. intros env. by eapply resize_wf.
Qed.

(** [resize_correct] for a given output of [resize]. *)
Corollary resize_ok cfg env from to t e e' cs v :
  config_wf cfg →
  subtyp from t → subtyp to t →
  resize cfg from to e = Ok (e', cs) →
  arg_ok cfg env from e v →
  valid to v →
  result_ok cfg env to e' cs v.
Proof.
  intros Hcfg Hf Ht Hr Ha Hv.
  destruct (resize_correct cfg env from to t e v Hcfg Hf Ht Ha Hv) as (e'' & cs' & Hr' & Hok).
  rewrite Hr in Hr'. by injection Hr' as -> ->.
Qed.

(** ** Proof automation *)

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** A hypothesis [int_width cfg ct = Some m]. *)
Ltac2 int_width_hyp (cfg : constr) (ct : constr) : constr option :=
  find_hyp (fun hm tm =>
    lazy_match! tm with
    | int_width ?cfg' ?ct' = Some _ =>
        if Bool.and (Constr.equal cfg cfg') (Constr.equal ct ct') then Some hm else None
    | _ => None
    end).

(** The [arg_inv] and [sort_inv] rules for integers and fixed-width bitvectors. *)
Ltac2 Set inv_rule as prev := fun h t =>
  match prev h t with
  | Some c => Some c
  | None =>
    lazy_match! t with
    | arg_ok ?cfg ?env (CT_fbits ?n) ?e ?v => Some constr:(fbits_arg $cfg $env $n $e $v $h)
    | has_sort ?env ?e (ctyp_sort _ (CT_fbits ?n)) => Some constr:(has_sort_bv $env $e $n $h)
    | has_sort ?env ?e (SBitVec ?n) => Some constr:(has_sort_bv $env $e $n $h)
    | arg_ok ?cfg ?env ?ct ?e ?v =>
        match int_width_hyp cfg ct with
        | Some hm => Some constr:(int_arg $cfg $env $ct _ $e $v $hm $h)
        | None => None
        end
    | has_sort ?env ?e _ =>
        (* Any sort that computes to a bitvector sort *)
        Control.plus (fun () => Some constr:(has_sort_bv $env $e _ $h)) (fun _ => None)
    | _ => None
    end
  end.

(** The [gen_exec] rule for [resize], using [resize_total]. The
intermediate type is taken from the hypothesis [subtyp to t]. *)
Ltac resize_step :=
  lazymatch goal with
  | |- ∃ e cs, resize ?cfg ?from ?to ?x = Ok (e, cs) ∧ _ =>
      let t := lazymatch goal with H : subtyp to ?t |- _ => t end in
      let e := fresh "e" in let cs := fresh "cs" in
      let Hg := fresh "Hg" in let Hwf := fresh "Hwf" in
      destruct (resize_total cfg from to t x ltac:(first [exact I | assumption | done]) ltac:(assumption))
        as (e & cs & Hg & Hwf);
      exists e, cs; split; [exact Hg | split]
  end.

Ltac2 Set gen_exec_step as prev := fun () => Control.plus prev (fun _ => ltac1:(resize_step)).
