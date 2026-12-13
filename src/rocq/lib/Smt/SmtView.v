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

(** * A uniform view of bitvectors

Bitvector primitives have to work for every lowering of their argument
and return types: fixed-width [CT_fbits n], and variable-width
[CT_sbits n] and [CT_lbits]. Generators work on a uniform view instead:
every bitvector argument is converted to a variable-width bitvector
[CT_sbits K] for a suitably large [K], i.e. a length together with
canonical contents of width [K], and the result is computed in that
form and converted into the return type.

Both conversions are just [resize]:

- [view] (into [CT_sbits K]) emits no checks, as long as [K] is at least
  the maximum width of the argument type.
- [project] (out of [CT_sbits K]) emits the exact overflow check when the
  return type is [CT_lbits].

This file also provides [ucast_int] (unsigned width conversion), [mask]
([ones(len)] at width [K], for keeping contents canonical), and
[len_from_int]/[len_le] for integer arguments used as lengths. *)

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
From Sail Require Import Smt.SmtResize.
From Sail Require Import Smt.SmtInt.

Open Scope Z_scope.
Open Scope gen_scope.

(** The maximum length of a bitvector type. *)
Definition bits_max (cfg : config) (ct : ctyp) : option N :=
  match ct with
  | CT_lbits => Some cfg.(cfg_lbits_width)
  | CT_sbits n => Some n
  | CT_fbits n => Some n
  | _ => None
  end.

Lemma is_bits_bits_max cfg ct : is_bits ct = true → ∃ n, bits_max cfg ct = Some n.
Proof. destruct ct; simpl; try done; eauto. Qed.

Lemma subtyp_is_bits ct t : subtyp ct t → t = ST_bits ∨ t = ST_bit → is_bits ct = true.
Proof. intros H [-> | ->]; destruct ct; simpl in *; done. Qed.

(** Any value at a bitvector type fits within its maximum length. *)
Lemma bits_max_bound cfg env ct n e b :
  bits_max cfg ct = Some n → arg_ok cfg env ct e (V_bitvector b) → (b.(bvn_n) ≤ n)%N.
Proof.
  intros Hn (s & _ & [[Hv Hf] _]). destruct ct; simpl in *; try discriminate; injection Hn as <-; lia.
Qed.

(** The maximum length of a bitvector return type, or 0 if it is not one. *)
Definition rt_max (cfg : config) (rt : ctyp) : N :=
  match bits_max cfg rt with Some n => n | None => 0%N end.

Lemma rt_max_spec cfg rt n : bits_max cfg rt = Some n → rt_max cfg rt = n.
Proof. unfold rt_max. by intros ->. Qed.

(** ** Views *)

Definition view (cfg : config) (ct : ctyp) (K : N) (e : exp) : gen exp := resize cfg ct (CT_sbits K) e.

Lemma view_total cfg ct K e :
  is_bits ct = true →
  ∃ e', view cfg ct K e = Ok (e', []) ∧
    ∀ env, has_sort env e (ctyp_sort cfg ct) → has_sort env e' (SSbv K).
Proof.
  intros Hb. unfold view.
  destruct (resize_total cfg ct (CT_sbits K) ST_bits e) as (e' & cs & Hg & Hwf);
    [destruct ct; simpl in *; done | done |].
  pose proof (resize_no_checks cfg ct (CT_sbits K) e e' cs eq_refl Hg) as ->.
  exists e'. split; [done |]. intros env Hs. by destruct (Hwf env Hs).
Qed.

Lemma view_ok cfg env ct n K e e' b :
  config_wf cfg →
  bits_max cfg ct = Some n → (n ≤ K)%N →
  view cfg ct K e = Ok (e', []) →
  arg_ok cfg env ct e (V_bitvector b) →
  ∃ l (c : bv K), eval env e' = Some (Sbv K l c) ∧
    bv_unsigned l = Z.of_N b.(bvn_n) ∧ bv_unsigned c = bvn_unsigned b ∧ (b.(bvn_n) ≤ K)%N.
Proof.
  intros Hcfg Hn HK Hv Ha.
  pose proof (bits_max_bound cfg env ct n e b Hn Ha) as Hb.
  assert (Hbits : is_bits ct = true) by (destruct ct; simpl in *; done).
  pose proof (resize_ok cfg env ct (CT_sbits K) ST_bits e e' [] (V_bitvector b) Hcfg
                ltac:(destruct ct; simpl in *; done) I Hv Ha ltac:(simpl; lia)) as (_ & Hs & _).
  destruct (Hs ltac:(constructor)) as (s & He' & _ & Henc).
  destruct s as [| | n' l c]; simpl in Henc; try contradiction.
  destruct Henc as (-> & Hl & Hc). exists l, c. repeat split; try done. lia.
Qed.

(** ** Projections *)

Definition project (cfg : config) (K : N) (rt : ctyp) (e : exp) : gen exp := resize cfg (CT_sbits K) rt e.

Lemma project_total cfg K rt e :
  is_bits rt = true →
  ∃ e' cs, project cfg K rt e = Ok (e', cs) ∧
    ∀ env, has_sort env e (SSbv K) → result_wf cfg env rt e' cs.
Proof.
  intros Hb. unfold project.
  destruct (resize_total cfg (CT_sbits K) rt ST_bits e) as (e' & cs & Hg & Hwf);
    [done | destruct rt; simpl in *; done |].
  by exists e', cs.
Qed.

Lemma project_ok cfg env K rt e e' cs l (c : bv K) b :
  config_wf cfg →
  is_bits rt = true →
  project cfg K rt e = Ok (e', cs) →
  eval env e = Some (Sbv K l c) →
  bv_unsigned l = Z.of_N b.(bvn_n) →
  bv_unsigned c = bvn_unsigned b →
  (b.(bvn_n) ≤ K)%N →
  valid rt (V_bitvector b) →
  result_ok cfg env rt e' cs (V_bitvector b).
Proof.
  intros Hcfg Hb Hg He Hl Hc HK Hv.
  eapply (resize_ok cfg env (CT_sbits K) rt ST_bits); [done | done | destruct rt; simpl in *; done | exact Hg | | done].
  eapply (var_result cfg env (CT_sbits K) K); [done | done | exact He | done | done | simpl; lia | done].
Qed.

(** ** Unsigned width conversion *)

Definition ucast_int (m n : N) (e : exp) : exp :=
  if N.eqb m n then e
  else if N.ltb m n then ZeroExtend n (n - m) e
  else if N.eqb n 0 then lit 0 0
  else Extract (n - 1) 0 m e.

Lemma eval_ucast_int env m n e (x : bv m) :
  eval env e = Some (Bv m x) →
  ∃ y : bv n, eval env (ucast_int m n e) = Some (Bv n y) ∧ bv_unsigned y = bv_wrap n (bv_unsigned x).
Proof.
  intros He. unfold ucast_int.
  destruct (N.eqb_spec m n) as [<- | Hmn].
  { exists x. split; [done |]. by rewrite bv_wrap_bv_unsigned. }
  destruct (N.ltb_spec m n) as [Hlt | Hge].
  { destruct (eval_zero_extend env e n (n - m) m x He) as (y & Hy & Huy); [lia |].
    exists y. split; [done |]. rewrite Huy. symmetry. apply bv_wrap_small.
    pose proof (bv_unsigned_in_range m x). pose proof (bv_modulus_le_mono m n ltac:(lia)). lia. }
  destruct (N.eqb_spec n 0) as [-> | Hn0].
  { exists (Z_to_bv 0 0). split; [done |]. rewrite unsigned_zero. unfold bv_wrap. by rewrite bv_modulus_0, Z.mod_1_r. }
  pose proof (eval_extract env e (n - 1) 0 m x He ltac:(lia)) as Ht.
  assert (Hk : (n - 1 - 0 + 1 = n)%N) by lia.
  destruct (Bv_cast _ n (bv_extract 0 (n - 1 - 0 + 1) x) Hk) as (y & Hky & Huy).
  rewrite Hky in Ht. exists y. split; [done |].
  by rewrite Huy, bv_extract_unsigned, Z.shiftr_0_r, Hk.
Qed.

(** ** Masks *)

(** [mask K l] is [ones(l)] at width [K], where [l] has width [required_width K]. *)
Definition mask (K : N) (l : exp) : exp :=
  Binop Bvsub (Binop Bvshl (lit K 1) (ucast_int (required_width K) K l)) (lit K 1).

Lemma eval_mask env K le (l : bv (required_width K)) :
  eval env le = Some (Bv _ l) →
  ∃ z : bv K, eval env (mask K le) = Some (Bv K z) ∧
    (bv_unsigned l ≤ Z.of_N K → bv_unsigned z = Z.ones (bv_unsigned l)).
Proof.
  intros Hl. unfold mask.
  destruct (eval_ucast_int env _ K le l Hl) as (l' & Hl' & Hul').
  pose proof (eval_binop env Bvshl _ _ K _ _ (eval_lit_Z env K 1) Hl') as Hsh.
  eexists. split; [exact (eval_binop env Bvsub _ _ K _ _ Hsh (eval_lit_Z env K 1)) |].
  intros Hle. simpl. pose proof (bv_unsigned_in_range _ l) as Hlr.
  rewrite Z.ones_equiv.
  destruct (decide (K = 0%N)) as [-> | HK].
  { assert (bv_unsigned l = 0) as -> by lia. rewrite bv_unsigned_N_0. done. }
  assert (Hlt : bv_unsigned l < bv_modulus K).
  { unfold bv_modulus. pose proof (Z.pow_gt_lin_r 2 (Z.of_N K) ltac:(lia) ltac:(lia)). lia. }
  rewrite bv_sub_unsigned, bv_shiftl_unsigned, !Z_to_bv_unsigned, Hul'.
  rewrite (bv_wrap_small K (bv_unsigned l)) by lia.
  rewrite (bv_wrap_small K 1) by (unfold bv_modulus; pose proof (Z.pow_gt_lin_r 2 (Z.of_N K) ltac:(lia) ltac:(lia)); lia).
  rewrite bv_wrap_sub_idemp_l, Z.shiftl_1_l.
  apply bv_wrap_small.
  assert (0 < 2 ^ bv_unsigned l) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ bv_unsigned l ≤ bv_modulus K) by (unfold bv_modulus; apply Z.pow_le_mono_r; lia).
  lia.
Qed.

(** ** Integers as lengths *)

(** An integer argument (of width [m]) as a length of width [required_width K]. *)
Definition len_from_int (m : N) (e : exp) (K : N) : exp := cast_int m (required_width K) e.

Lemma eval_len_from_int env m e (x : bv m) K :
  eval env e = Some (Bv m x) →
  ∃ l : bv (required_width K), eval env (len_from_int m e K) = Some (Bv _ l) ∧
    (0 ≤ bv_signed x ≤ Z.of_N K → bv_unsigned l = bv_signed x).
Proof.
  intros He. destruct (eval_cast_int env m (required_width K) e x He) as (l & Hl & Hsl).
  exists l. split; [done |]. intros Hr.
  assert (Hrange : in_signed_range (required_width K) (bv_signed x)).
  { unfold in_signed_range. unfold required_width. rewrite bv_half_modulus_succ.
    pose proof (N.size_gt K) as H. apply N2Z.inj_lt in H. rewrite N2Z.inj_pow in H.
    unfold bv_modulus. lia. }
  rewrite <- bv_wrap_signed, Hsl, bv_swrap_small by exact Hrange.
  apply bv_wrap_small. destruct (in_signed_range_bound _ _ Hrange) as (Hn & Hr').
  pose proof (bv_half_modulus_twice _ Hn). lia.
Qed.

(** [len_le m e K] tests whether the integer [e] (of width [m]) is at most [K]. *)
Definition len_le (m : N) (e : exp) (K : Z) : exp :=
  let J := N.max m (signed_width K) in
  Cmp Bvsle (cast_int m J e) (lit J K).

Lemma eval_len_le env m e (x : bv m) K :
  eval env e = Some (Bv m x) →
  eval env (len_le m e K) = Some (Bool (bv_signed x <=? K)).
Proof.
  intros He. unfold len_le. set (J := N.max m (signed_width K)).
  destruct (decide (m = 0%N)) as [-> | Hm].
  - destruct (eval_cast_int env 0 J e x He) as (x' & Hx' & Hsx').
    rewrite (eval_cmp env Bvsle _ _ J _ _ Hx' (eval_lit_Z env J K)). simpl.
    rewrite Hsx', bv_signed_N_0, bv_swrap_0, lit_signed
      by (eapply in_signed_range_mono; [| apply signed_width_in_range]; lia). done.
  - destruct (eval_cast_int_range env m J e x He) as (x' & Hx' & Hsx');
      [eapply in_signed_range_mono; [| by apply in_signed_range_signed]; lia |].
    rewrite (eval_cmp env Bvsle _ _ J _ _ Hx' (eval_lit_Z env J K)). simpl.
    rewrite Hsx', lit_signed by (eapply in_signed_range_mono; [| apply signed_width_in_range]; lia). done.
Qed.

(** ** Proof automation *)

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** The [gen_exec] rules for [view] and [project]. The result of viewing
an argument [eN] is named [vN], with [HvN] for the view. *)
Ltac2 view_name (x : constr) : string :=
  match Constr.Unsafe.kind x with
  | Constr.Unsafe.Var id =>
      let s := Ident.to_string id in
      let n := String.length s in
      if Bool.and (Int.gt n 1) (String.equal (String.sub s 0 1) "e")
      then String.app "v" (String.sub s 1 (Int.sub n 1))
      else "v"
  | _ => "v"
  end.

Ltac2 view_step () :=
  lazy_match! goal with
  | [ |- ∃ e cs, bind (view ?cfg ?ct ?k ?x) _ = Ok (e, cs) ∧ _ ] =>
      let base := view_name x in
      let v := Fresh.in_goal (Option.get (Ident.of_string base)) in
      let hv := Fresh.in_goal (Option.get (Ident.of_string (String.app "H" base))) in
      ltac1:(cfg ct k x v hv |-
        destruct (view_total cfg ct k x ltac:(assumption)) as (v & hv & _); rewrite hv)
        (Ltac1.of_constr cfg) (Ltac1.of_constr ct) (Ltac1.of_constr k) (Ltac1.of_constr x)
        (Ltac1.of_ident v) (Ltac1.of_ident hv)
  end.

Ltac project_step :=
  lazymatch goal with
  | |- ∃ e cs, project ?cfg ?K ?rt ?x = Ok (e, cs) ∧ _ =>
      let e := fresh "e" in let cs := fresh "cs" in
      let Hg := fresh "Hg" in let Hwf := fresh "Hwf" in
      destruct (project_total cfg K rt x ltac:(assumption)) as (e & cs & Hg & Hwf);
      exists e, cs; split; [exact Hg | split]
  end.

Ltac2 Set gen_exec_step as prev := fun () =>
  Control.plus prev (fun _ => Control.plus view_step (fun _ => ltac1:(project_step))).

(** Proves [∀ n, bits_max cfg ct = Some n → (n ≤ K)%N], the condition for
viewing [ct] at width [K], from the hypotheses about [bits_max]. *)
Ltac bits_le_tac :=
  let n := fresh "n" in let Hn := fresh "Hn" in
  intros n Hn;
  repeat match goal with K := _ |- _ => subst K end;
  try rewrite (rt_max_spec _ _ _ Hn);
  try match goal with
      | H : bits_max ?c ?t = Some _ |- _ =>
          lazymatch type of Hn with
          | bits_max c t = Some _ => rewrite H in Hn; injection Hn as Hn; subst n
          end
      end;
  lia.
