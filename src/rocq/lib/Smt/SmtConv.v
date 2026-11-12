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
From Sail Require Import Smt.SmtExtend.
From Sail Require Import Smt.SmtIndex.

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

(** ** Counting leading and trailing zeros

[Bvclz] and [Bvctz] count at the width [K] of the contents. For leading
zeros we subtract the [K - L] zeros above the length [L]; for trailing
zeros the count only differs when the contents are zero, where it must
be [L] rather than [K]. *)

Definition count_spec (lead : bool) (L : N) (u : Z) : Z :=
  if Z.eqb u 0 then Z.of_N L
  else if lead then Z.of_N L - (Z.log2 u + 1) else Z.log2 (Z.land u (- u)).

Lemma count_spec_bv lead n (x : bv n) :
  count_spec lead n (bv_unsigned x) = if lead then bv_clz x else bv_ctz x.
Proof. unfold count_spec, bv_clz, bv_ctz. destruct lead, (Z.eqb _ 0); done. Qed.

Lemma log2_lt_pow L u : 0 < u < 2 ^ Z.of_N L → Z.log2 u < Z.of_N L.
Proof. intros Hu. apply Z.log2_lt_pow2; lia. Qed.

Lemma ctz_log2_bound L u : 0 < u < 2 ^ Z.of_N L → 0 ≤ Z.log2 (Z.land u (- u)) < Z.of_N L.
Proof.
  intros Hu. split; [apply Z.log2_nonneg |].
  assert (Hland : Z.land u (- u) = Z.land u (Z.land (- u) (Z.ones (Z.of_N L)))).
  { apply Z.bits_inj'. intros j Hj. rewrite !Z.land_spec, Z.testbit_ones by lia.
    destruct (Z.ltb_spec j (Z.of_N L)).
    - destruct (Z.leb_spec 0 j); [| lia]. by rewrite andb_true_r.
    - rewrite (Z.bits_above_log2 u j); [done | lia |]. pose proof (log2_lt_pow L u Hu). lia. }
  rewrite Hland.
  assert (0 ≤ Z.land (- u) (Z.ones (Z.of_N L))).
  { apply Z.land_nonneg. right. rewrite Z.ones_equiv. lia. }
  pose proof (Z.log2_land u _ ltac:(lia) ltac:(done)). pose proof (log2_lt_pow L u Hu). lia.
Qed.

Lemma count_spec_bound lead L u : 0 ≤ u < 2 ^ Z.of_N L → 0 ≤ count_spec lead L u ≤ Z.of_N L.
Proof.
  intros Hu. unfold count_spec. destruct (Z.eqb_spec u 0); [lia |].
  destruct lead.
  - pose proof (log2_lt_pow L u ltac:(lia)). pose proof (Z.log2_nonneg u). lia.
  - pose proof (ctz_log2_bound L u ltac:(lia)). lia.
Qed.

(** A count at width [K] is exact. *)
Lemma count_exact K z : 0 ≤ z ≤ Z.of_N K → bv_unsigned (Z_to_bv K z) = z.
Proof.
  intros Hz. apply lit_unsigned. pose proof (pow2_K_gt K). lia.
Qed.

Definition count_body (lead : bool) (K : N) (le ce : exp) : exp :=
  let len := ucast_int (required_width K) K le in
  if lead then Binop Bvsub (Unop Bvclz ce) (Binop Bvsub (lit K (Z.of_N K)) len)
  else Ite (Eq ce (lit K 0)) len (Unop Bvctz ce).

Lemma eval_count_body env lead K le ce (l : bv (required_width K)) (c : bv K) :
  eval env le = Some (Bv _ l) →
  eval env ce = Some (Bv K c) →
  ∃ z : bv K, eval env (count_body lead K le ce) = Some (Bv K z) ∧
    ∀ L, bv_unsigned l = Z.of_N L → (L ≤ K)%N → 0 ≤ bv_unsigned c < 2 ^ Z.of_N L →
      bv_unsigned z = count_spec lead L (bv_unsigned c).
Proof.
  intros Hl Hc. unfold count_body.
  destruct (eval_ucast_int env _ K le l Hl) as (len & Hlen & Hulen).
  pose proof (pow2_K_gt K) as HK.
  assert (Hlen' : ∀ L, bv_unsigned l = Z.of_N L → (L ≤ K)%N → bv_unsigned len = Z.of_N L).
  { intros L Hl1 HLK. rewrite Hulen, Hl1. apply bv_wrap_small. lia. }
  assert (Hcnt : ∀ lead', 0 ≤ count_spec lead' K (bv_unsigned c) ≤ Z.of_N K).
  { intros lead'. apply count_spec_bound. pose proof (bv_unsigned_in_range K c). unfold bv_modulus in *. lia. }
  destruct lead.
  - pose proof (eval_unop env Bvclz _ K c Hc) as Hclz.
    pose proof (eval_binop env Bvsub _ _ K _ _ (eval_lit_Z env K (Z.of_N K)) Hlen) as Hd.
    eexists. split; [exact (eval_binop env Bvsub _ _ K _ _ Hclz Hd) |].
    intros L Hl1 HLK Hu. cbn [SmtExp.eval_binop SmtExp.eval_unop].
    rewrite bv_sub_unsigned, bv_sub_unsigned, !Z_to_bv_unsigned, (Hlen' L Hl1 HLK).
    rewrite bv_wrap_sub_idemp_r.
    rewrite (bv_wrap_small K (bv_clz c)) by (rewrite <- (count_spec_bv true); specialize (Hcnt true); lia).
    pose proof (count_spec_bound true L _ Hu).
    rewrite (bv_wrap_small K (Z.of_N K)) by lia.
    unfold bv_clz, count_spec in H |- *. destruct (Z.eqb_spec (bv_unsigned c) 0).
    + rewrite bv_wrap_small; lia.
    + pose proof (log2_lt_pow L (bv_unsigned c) ltac:(lia)). rewrite bv_wrap_small; lia.
  - pose proof (eval_eq_bv env ce (lit K 0) K c _ Hc (eval_lit_Z env K 0)) as Heq.
    pose proof (eval_unop env Bvctz _ K c Hc) as Hctz.
    eexists. split; [exact (eval_ite_bv env _ _ _ _ K _ _ Heq Hlen Hctz) |].
    intros L Hl1 HLK Hu. rewrite Z_to_bv_unsigned, bv_wrap_0.
    unfold count_spec. destruct (Z.eqb_spec (bv_unsigned c) 0) as [H0 | H0].
    + rewrite bool_decide_true by done. by apply Hlen'.
    + rewrite bool_decide_false by done. cbn [SmtExp.eval_unop]. rewrite Z_to_bv_unsigned.
      unfold bv_ctz. replace (bv_unsigned c =? 0) with false by (symmetry; by apply Z.eqb_neq).
      pose proof (ctz_log2_bound L (bv_unsigned c) ltac:(lia)).
      apply bv_wrap_small. pose proof (bv_modulus_le_mono L K HLK). unfold bv_modulus in *. lia.
Qed.

Section count.
  Context (lead : bool).

  Definition gen_count : generator := λ cfg cts rt es,
    match cts, es with
    | [ct1], [e1] =>
        match ct1 with
        | CT_fbits n => resize cfg (CT_fint (n + 1)) rt (uint_of n (Unop (if lead then Bvclz else Bvctz) e1))
        | _ =>
            match bits_max cfg ct1 with
            | Some K =>
                let* v1 := view cfg ct1 K e1 in
                resize cfg (CT_fint (K + 1)) rt (uint_of K (count_body lead K (Sbv_len v1) (Sbv_contents v1)))
            | None => fail "gen_count"
            end
        end
    | _, _ => fail "gen_count"
    end.

  Theorem gen_count_correct p :
    p.(prim_args) = [ST_bits] →
    p.(prim_ret) = ST_int →
    (∀ x v, p.(prim_sem) [V_bitvector x] = Some v → v = V_int (count_spec lead x.(bvn_n) (bvn_unsigned x))) →
    implements p gen_count.
  Proof.
    intros Hargs Hret Hsem.
    eapply implements1; [exact Hargs |].
    intros cfg ct1 rt e1 Hcfg H1 Hrt. rewrite Hret in Hrt.
    apply subtyp_bits_is_bits in H1.
    destruct (is_bits_bits_max cfg ct1 H1) as (K & HK).
    assert (Hgen :
      ∃ e cs, (let* v1 := view cfg ct1 K e1 in
               resize cfg (CT_fint (K + 1)) rt (uint_of K (count_body lead K (Sbv_len v1) (Sbv_contents v1))))
                = Ok (e, cs) ∧
        (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → result_wf cfg env rt e cs) ∧
        (∀ env v1 v, arg_ok cfg env ct1 e1 v1 → p.(prim_sem) [v1] = Some v → valid rt v →
           result_ok cfg env rt e cs v)).
    { destruct (view_total cfg ct1 K e1 H1) as (v1 & Hv1 & _).
      destruct (resize_total cfg (CT_fint (K + 1)) rt ST_int
                  (uint_of K (count_body lead K (Sbv_len v1) (Sbv_contents v1))) I Hrt) as (e & cs & Hg & Hwf).
      exists e, cs. rewrite Hv1, bind_Ok_nil, Hg. split; [done |]. split.
      - intros env Hs1. apply Hwf.
        destruct (view_sort cfg env ct1 K e1 v1 H1 Hv1 Hs1) as (l1 & c1 & He1).
        destruct (eval_count_body env lead K _ _ l1 c1 (eval_sbv_len env v1 K l1 c1 He1)
                    (eval_sbv_contents env v1 K l1 c1 He1)) as (z & Hz & _).
        destruct (eval_uint_of env K _ z Hz) as (a & Ha & _).
        eexists. split; [exact Ha | done].
      - intros env a1 v Ha1 Hs Hv.
        destruct (view_arg cfg env ct1 K e1 a1 Hcfg H1 ltac:(intros ? Hn; rewrite HK in Hn; injection Hn as <-; lia) Ha1)
          as (v1' & x & l1 & c1 & Hv1' & -> & He1 & Hl1 & Hc1 & Hx).
        rewrite Hv1 in Hv1'. injection Hv1' as <-.
        rewrite (Hsem _ _ Hs) in Hv |- *.
        destruct (eval_count_body env lead K _ _ l1 c1 (eval_sbv_len env v1 K l1 c1 He1)
                    (eval_sbv_contents env v1 K l1 c1 He1)) as (z & Hz & Hzv).
        destruct (eval_uint_of env K _ z Hz) as (a & Ha & Hsa).
        assert (Hua : bv_signed a = count_spec lead (bvn_n x) (bvn_unsigned x)).
        { rewrite Hsa, (Hzv (bvn_n x)), Hc1; try done. rewrite Hc1. apply bvn_unsigned_bound. }
        eapply (resize_ok cfg env (CT_fint (K + 1)) rt ST_int); [done | done | done | exact Hg | | done].
        eapply fint_arg_ok; [exact Ha | exact Hua |].
        rewrite <- Hua. apply in_signed_range_signed. lia. }
    unfold gen_count.
    destruct ct1; try discriminate; try (rewrite HK; exact Hgen).
    set (op := if lead then Bvclz else Bvctz).
    destruct (resize_total cfg (CT_fint (n + 1)) rt ST_int (uint_of n (Unop op e1)) I Hrt) as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1. apply Hwf. destruct (has_sort_bv _ _ _ Hs1) as (x & Hx).
      destruct (eval_uint_of env n _ _ (eval_unop env op _ n x Hx)) as (a & Ha & _).
      eexists. split; [exact Ha | done].
    - intros env a1 v Ha1 Hs Hv.
      destruct (fbits_value _ _ _ _ _ Ha1) as (x & Hx & ->).
      rewrite (Hsem _ _ Hs) in Hv |- *. simpl.
      destruct (eval_uint_of env n _ _ (eval_unop env op _ n x Hx)) as (a & Ha & Hsa).
      assert (Hua : bv_signed a = count_spec lead n (bv_unsigned x)).
      { rewrite Hsa, count_spec_bv. subst op. destruct lead; cbn [SmtExp.eval_unop]; apply count_exact;
          rewrite <- ?(count_spec_bv true), <- ?(count_spec_bv false); apply count_spec_bound;
          pose proof (bv_unsigned_in_range n x); unfold bv_modulus in *; lia. }
      assert (Hr : in_signed_range (n + 1) (bv_signed a)) by (apply in_signed_range_signed; lia).
      rewrite Hua in Hr.
      eapply (resize_ok cfg env (CT_fint (n + 1)) rt ST_int); [done | done | done | exact Hg | | done].
      eapply fint_arg_ok; [exact Ha | exact Hua | exact Hr].
  Qed.
End count.

Definition gen_count_leading_zeros := gen_count true.
Definition gen_count_trailing_zeros := gen_count false.

Theorem gen_count_leading_zeros_correct : implements count_leading_zeros_prim gen_count_leading_zeros.
Proof.
  apply gen_count_correct; [done | done |]. intros x v Hs. simpl in Hs.
  destruct (1 <=? PrimBits.width x); simpl in Hs; [| discriminate]. injection Hs as <-. done.
Qed.

Theorem gen_count_trailing_zeros_correct : implements count_trailing_zeros_prim gen_count_trailing_zeros.
Proof.
  apply gen_count_correct; [done | done |]. intros x v Hs. simpl in Hs.
  destruct (1 <=? PrimBits.width x); simpl in Hs; [| discriminate]. injection Hs as <-. done.
Qed.

(** ** Slices of integers

[get_slice_int(w, m, o)] is [m >> o] (an arithmetic shift, so a
negative [o] shifts left) truncated to [w] bits. We sign-extend [m] to
the width [J] of the result, at least [K], and shift it there with the
shift body from [SmtShift], which handles any integer amount. *)

Definition gs_body (K km : N) (em : exp) (ko : N) (eo : exp) : exp :=
  let J := N.max km K in
  ucast_int J K (sh_body Ashr J (lit (required_width J) (Z.of_N J)) (cast_int km J em) ko eo).

Lemma signed_of_bv n (x : bv n) : signed_of n (bv_unsigned x) = bv_signed x.
Proof. symmetry. exact (signed_of_bvn (bv_to_bvn x)). Qed.

Lemma eval_gs_body env K km em ko eo (m : bv km) (o : bv ko) :
  eval env em = Some (Bv km m) →
  eval env eo = Some (Bv ko o) →
  ∃ z : bv K, eval env (gs_body K km em ko eo) = Some (Bv K z) ∧
    bv_unsigned z = bv_wrap K (Z.shiftr (bv_signed m) (bv_signed o)).
Proof.
  intros Hm Ho. unfold gs_body. set (J := N.max km K).
  assert (Hl : eval env (lit (required_width J) (Z.of_N J)) =
               Some (Bv (required_width J) (Z_to_bv (required_width J) (Z.of_N J)))) by done.
  assert (Hul : bv_unsigned (Z_to_bv (required_width J) (Z.of_N J)) = Z.of_N J).
  { apply lit_unsigned, required_width_bound. done. }
  destruct (eval_cast_int env km J em m Hm) as (c & Hc & Hsc).
  assert (Hsc' : bv_signed c = bv_signed m).
  { rewrite Hsc. destruct (int_arg_range km m) as ([-> | Hr] & H0).
    - rewrite H0 by done. apply bv_swrap_0.
    - apply bv_swrap_small. eapply in_signed_range_mono; [| exact Hr]. lia. }
  destruct (eval_sh_body Ashr env J _ _ ko eo _ c o Hl Hc Ho) as (s & Hs & Hsv).
  destruct (eval_ucast_int env J K _ s Hs) as (z & Hz & Huz).
  exists z. split; [exact Hz |].
  rewrite Huz, (Hsv J) by (try done; pose proof (bv_unsigned_in_range J c); unfold bv_modulus in *; lia).
  cbn [kind_spec]. rewrite signed_of_bv, Hsc'. apply bv_wrap_wrap. lia.
Qed.

Lemma land_wrap_ones K w z : (Z.to_N w ≤ K)%N → 0 ≤ w →
  Z.land (bv_wrap K z) (Z.ones w) = bv_wrap (Z.to_N w) z.
Proof.
  intros Hle Hw. rewrite Z.land_ones by done.
  assert (bv_wrap (Z.to_N w) (bv_wrap K z) = bv_wrap K z mod 2 ^ w) as <-.
  { unfold bv_wrap at 1. unfold bv_modulus. by rewrite Z2N.id. }
  by apply bv_wrap_wrap.
Qed.

Definition gen_get_slice_int : generator := λ cfg cts rt es,
  match cts, es with
  | [ct1; ct2; ct3], [e1; e2; e3] =>
      match int_width cfg ct1, int_width cfg ct2, int_width cfg ct3 with
      | Some kw, Some km, Some ko =>
          match rt with
          | CT_fbits n => ret (gs_body n km e2 ko e3)
          | _ =>
              match bits_max cfg rt with
              | Some K =>
                  int_len_result cfg rt K kw e1
                    (Binop Bvand (gs_body K km e2 ko e3) (mask K (len_from_int kw e1 K)))
              | None => fail "gen_get_slice_int"
              end
          end
      | _, _, _ => fail "gen_get_slice_int"
      end
  | _, _ => fail "gen_get_slice_int"
  end.

Theorem gen_get_slice_int_correct : implements get_slice_int_prim gen_get_slice_int.
Proof.
  eapply implements3; [reflexivity |].
  intros cfg ct1 ct2 ct3 rt e1 e2 e3 Hcfg H1 H2 H3 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in Hrt.
  destruct (subtyp_int_width cfg ct1 H1) as (kw & Hkw).
  destruct (subtyp_int_width cfg ct2 H2) as (km & Hkm).
  destruct (subtyp_int_width cfg ct3 H3) as (ko & Hko).
  destruct (is_bits_bits_max cfg rt Hrt) as (K & HK).
  unfold gen_get_slice_int. rewrite Hkw, Hkm, Hko.
  set (c := Binop Bvand (gs_body K km e2 ko e3) (mask K (len_from_int kw e1 K))).
  assert (Hc : ∀ env (w : bv kw) (m : bv km) (o : bv ko),
    eval env e1 = Some (Bv kw w) → eval env e2 = Some (Bv km m) → eval env e3 = Some (Bv ko o) →
    ∃ z : bv K, eval env c = Some (Bv K z) ∧
      (0 ≤ bv_signed w ≤ Z.of_N K →
       bv_unsigned z = bv_wrap (Z.to_N (bv_signed w)) (Z.shiftr (bv_signed m) (bv_signed o)))).
  { intros env w m o Hw Hm Ho.
    destruct (eval_gs_body env K km e2 ko e3 m o Hm Ho) as (g & Hg & Hug).
    destruct (eval_len_from_int env kw e1 w K Hw) as (l & Hl & Hul).
    destruct (eval_mask_and env K _ _ _ l Hg Hl) as (z & Hz & Hzv).
    exists z. split; [exact Hz |]. intros Hr.
    rewrite Hzv by (rewrite Hul; lia). rewrite Hug, Hul by done.
    apply land_wrap_ones; lia. }
  assert (Hgen :
    ∃ e cs, int_len_result cfg rt K kw e1 c = Ok (e, cs) ∧
      (∀ env, has_sort env e1 (ctyp_sort cfg ct1) → has_sort env e2 (ctyp_sort cfg ct2) →
              has_sort env e3 (ctyp_sort cfg ct3) → result_wf cfg env rt e cs) ∧
      (∀ env v1 v2 v3 v, arg_ok cfg env ct1 e1 v1 → arg_ok cfg env ct2 e2 v2 → arg_ok cfg env ct3 e3 v3 →
         prim_sem get_slice_int_prim [v1; v2; v3] = Some v → valid rt v → result_ok cfg env rt e cs v)).
  { destruct (int_len_result_total cfg rt K kw e1 c Hrt) as (e & cs & Hg & Hwf).
    exists e, cs. split; [done |]. split.
    - intros env Hs1 Hs2 Hs3.
      destruct (int_has_sort cfg env ct1 kw e1 Hkw Hs1) as (w & Hw).
      destruct (int_has_sort cfg env ct2 km e2 Hkm Hs2) as (m & Hm).
      destruct (int_has_sort cfg env ct3 ko e3 Hko Hs3) as (o & Ho).
      destruct (Hc env w m o Hw Hm Ho) as (z & Hz & _).
      eapply Hwf; [exact Hw |]. eexists. split; [exact Hz | done].
    - intros env a1 a2 a3 v Ha1 Ha2 Ha3 Hs Hv.
      destruct (int_arg cfg env ct1 kw e1 _ Hkw Ha1) as (iw & w & -> & Hw & Hsw & _).
      destruct (int_arg cfg env ct2 km e2 _ Hkm Ha2) as (im & m & -> & Hm & Hsm & _).
      destruct (int_arg cfg env ct3 ko e3 _ Hko Ha3) as (io & o & -> & Ho & Hso & _).
      simpl in Hs. destruct (0 <=? iw) eqn:Hw0; simpl in Hs; [| discriminate].
      injection Hs as <-. apply Z.leb_le in Hw0.
      destruct (Hc env w m o Hw Hm Ho) as (z & Hz & Hzv).
      eapply int_len_result_ok; [done | done | | exact Hg | exact Hw | | | | exact Hv].
      + intros n Hn. rewrite HK in Hn. injection Hn as <-. lia.
      + simpl. lia.
      + eexists. split; [exact Hz | done].
      + intros Hle. exists z. split; [exact Hz |].
        rewrite Hzv by (simpl in Hle; lia). subst. unfold PrimBits.get_slice_int, bvn_unsigned. simpl.
        by rewrite Z_to_bv_unsigned. }
  destruct rt; try discriminate; try (rewrite HK; exact Hgen).
  simpl in HK. injection HK as <-.
  do 2 eexists. split; [reflexivity |]. split.
  - intros env Hs1 Hs2 Hs3.
    destruct (int_has_sort cfg env ct2 km e2 Hkm Hs2) as (m & Hm).
    destruct (int_has_sort cfg env ct3 ko e3 Hko Hs3) as (o & Ho).
    destruct (eval_gs_body env n km e2 ko e3 m o Hm Ho) as (z & Hz & _). by eapply fbits_wf.
  - intros env a1 a2 a3 v Ha1 Ha2 Ha3 Hs Hv.
    destruct (int_arg cfg env ct1 kw e1 _ Hkw Ha1) as (iw & w & -> & Hw & Hsw & _).
    destruct (int_arg cfg env ct2 km e2 _ Hkm Ha2) as (im & m & -> & Hm & Hsm & _).
    destruct (int_arg cfg env ct3 ko e3 _ Hko Ha3) as (io & o & -> & Ho & Hso & _).
    simpl in Hs. destruct (0 <=? iw) eqn:Hw0; simpl in Hs; [| discriminate].
    injection Hs as <-. apply Z.leb_le in Hw0.
    destruct (eval_gs_body env n km e2 ko e3 m o Hm Ho) as (z & Hz & Hzv).
    eapply fbits_ok; [exact Hz | | simpl in Hv |- *; lia].
    rewrite Hzv. unfold PrimBits.get_slice_int, bvn_unsigned. simpl. rewrite Z_to_bv_unsigned.
    simpl in Hv. subst. done.
Qed.

(** ** Setting a slice of a bitvector

[set_slice_bits(n, m, out, s, x)] writes [x] into [out] at bit [s]. The
start [s] is unconstrained, so we shift with the shift body (a negative
[s] shifts right) rather than the clamped non-negative shift of
[upd_body]. *)

Definition set_body (K : N) (lx cx ly cy : exp) (ms : N) (es : exp) : exp :=
  let lK := lit (required_width K) (Z.of_N K) in
  Binop Bvand
    (Binop Bvor (Binop Bvand cx (Unop Bvnot (sh_body Shl K lK (mask K ly) ms es)))
                (sh_body Shl K lK cy ms es))
    (mask K lx).

Lemma eval_set_body env K lx cx ly cy ms es (llx lly : bv (required_width K)) (ux uy : bv K) (s : bv ms) :
  eval env lx = Some (Bv _ llx) → eval env cx = Some (Bv K ux) →
  eval env ly = Some (Bv _ lly) → eval env cy = Some (Bv K uy) →
  eval env es = Some (Bv ms s) →
  ∃ z : bv K, eval env (set_body K lx cx ly cy ms es) = Some (Bv K z) ∧
    (bv_unsigned llx ≤ Z.of_N K → bv_unsigned lly ≤ Z.of_N K →
     bv_unsigned z = bv_wrap (Z.to_N (bv_unsigned llx))
       (Z.lor (Z.land (bv_unsigned ux) (Z.lnot (Z.shiftl (Z.ones (bv_unsigned lly)) (bv_signed s))))
              (Z.shiftl (bv_unsigned uy) (bv_signed s)))).
Proof.
  intros Hlx Hcx Hly Hcy Hs. unfold set_body.
  assert (HlK : eval env (lit (required_width K) (Z.of_N K)) =
                Some (Bv (required_width K) (Z_to_bv (required_width K) (Z.of_N K)))) by done.
  assert (HulK : bv_unsigned (Z_to_bv (required_width K) (Z.of_N K)) = Z.of_N K).
  { apply lit_unsigned, required_width_bound. done. }
  destruct (eval_mask env K ly lly Hly) as (my & Hmy & Hmyv).
  destruct (eval_sh_body Shl env K _ _ ms es _ my s HlK Hmy Hs) as (a & Ha & Hav).
  destruct (eval_sh_body Shl env K _ _ ms es _ uy s HlK Hcy Hs) as (b & Hb & Hbv).
  pose proof (eval_unop env Bvnot _ K _ Ha) as Hnot.
  pose proof (eval_binop env Bvand _ _ K _ _ Hcx Hnot) as Hand.
  pose proof (eval_binop env Bvor _ _ K _ _ Hand Hb) as Hor.
  destruct (eval_mask_and env K _ _ _ llx Hor Hlx) as (z & Hz & Hzv).
  exists z. split; [exact Hz |]. intros Hlxk Hlyk.
  assert (HK : ∀ (c : bv K), 0 ≤ bv_unsigned c < 2 ^ Z.of_N K).
  { intros c. pose proof (bv_unsigned_in_range K c). unfold bv_modulus in *. lia. }
  rewrite Hzv by done. cbn [SmtExp.eval_binop SmtExp.eval_unop].
  rewrite bv_or_unsigned, bv_and_unsigned, bv_not_unsigned.
  rewrite (Hav K), (Hbv K) by (done || lia || apply HK). cbn [kind_spec].
  rewrite Hmyv by done.
  pose proof (bv_unsigned_in_range _ llx). pose proof (bv_unsigned_in_range _ lly).
  rewrite <- (Z2N.id (bv_unsigned llx)) at 1 by lia.
  apply update_bits; lia.
Qed.

Definition gen_set_slice : generator := λ cfg cts rt es,
  match cts, es with
  | [_; _; ct3; ct4; ct5], [_; _; e3; e4; e5] =>
      match bits_max cfg ct3, bits_max cfg ct5, int_width cfg ct4 with
      | Some kx, Some ky, Some ms =>
          let K := N.max kx (N.max ky (rt_max cfg rt)) in
          let* vx := view cfg ct3 K e3 in
          let* vy := view cfg ct5 K e5 in
          project cfg K rt (Sbv_mk (Sbv_len vx)
            (set_body K (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy) (Sbv_contents vy) ms e4))
      | _, _, _ => fail "gen_set_slice"
      end
  | _, _ => fail "gen_set_slice"
  end.

Lemma set_slice_spec (x y : bvn) s :
  bvn_n (PrimBits.set_slice x s y) = bvn_n x ∧
  bvn_unsigned (PrimBits.set_slice x s y) =
    bv_wrap (bvn_n x) (Z.lor (Z.land (bvn_unsigned x) (Z.lnot (Z.shiftl (Z.ones (Z.of_N y.(bvn_n))) s)))
                             (Z.shiftl (bvn_unsigned y) s)).
Proof. unfold PrimBits.set_slice. apply update_subrange_spec. unfold PrimBits.width. lia. Qed.

Theorem gen_set_slice_correct : implements set_slice_prim gen_set_slice.
Proof.
  eapply implements5; [reflexivity |].
  intros cfg ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5 Hcfg H1 H2 H3 H4 H5 Hrt. simpl in Hrt.
  apply subtyp_bits_is_bits in H3, H5, Hrt.
  destruct (is_bits_bits_max cfg ct3 H3) as (kx & Hkx).
  destruct (is_bits_bits_max cfg ct5 H5) as (ky & Hky).
  destruct (subtyp_int_width cfg ct4 H4) as (ms & Hms).
  unfold gen_set_slice. rewrite Hkx, Hky, Hms.
  set (K := N.max kx (N.max ky (rt_max cfg rt))).
  destruct (view_total cfg ct3 K e3 H3) as (vx & Hvx & _).
  destruct (view_total cfg ct5 K e5 H5) as (vy & Hvy & _).
  rewrite Hvx, bind_Ok_nil, Hvy, bind_Ok_nil.
  set (body := Sbv_mk (Sbv_len vx) (set_body K (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy) (Sbv_contents vy) ms e4)).
  destruct (project_total cfg K rt body Hrt) as (e & cs & Hp & Hpwf).
  exists e, cs. split; [done |].
  assert (Hb : ∀ env lx (cx : bv K) ly (cy : bv K) (a : bv ms),
    eval env vx = Some (Sbv K lx cx) → eval env vy = Some (Sbv K ly cy) → eval env e4 = Some (Bv ms a) →
    ∃ l' z, eval env body = Some (Sbv K l' z) ∧ bv_unsigned l' = bv_unsigned lx ∧
      (bv_unsigned lx ≤ Z.of_N K → bv_unsigned ly ≤ Z.of_N K →
       bv_unsigned z = bv_wrap (Z.to_N (bv_unsigned lx))
         (Z.lor (Z.land (bv_unsigned cx) (Z.lnot (Z.shiftl (Z.ones (bv_unsigned ly)) (bv_signed a))))
                (Z.shiftl (bv_unsigned cy) (bv_signed a))))).
  { intros env lx cx ly cy a Hx Hy Ha.
    pose proof (eval_sbv_len env vx K lx cx Hx) as Hlx.
    pose proof (eval_sbv_len env vy K ly cy Hy) as Hly.
    destruct (eval_set_body env K _ _ _ _ ms e4 lx ly cx cy a Hlx (eval_sbv_contents env vx K lx cx Hx)
                Hly (eval_sbv_contents env vy K ly cy Hy) Ha) as (z & Hz & Hzv).
    destruct (eval_sbv_mk env _ _ K _ lx z Hz Hlx eq_refl) as (l' & Hm & Hul').
    exists l', z. done. }
  split.
  - intros env _ _ Hs3 Hs4 Hs5. apply Hpwf.
    destruct (view_sort cfg env ct3 K e3 vx H3 Hvx Hs3) as (lx & cx & Hx).
    destruct (view_sort cfg env ct5 K e5 vy H5 Hvy Hs5) as (ly & cy & Hy).
    destruct (int_has_sort cfg env ct4 ms e4 Hms Hs4) as (a & Ha).
    destruct (Hb env lx cx ly cy a Hx Hy Ha) as (l' & z & Hm & _). by eexists.
  - intros env a1 a2 a3 a4 a5 v _ _ Ha3 Ha4 Ha5 Hs Hv.
    destruct (view_arg cfg env ct3 K e3 _ Hcfg H3 ltac:(intros ? Hn; rewrite Hkx in Hn; injection Hn as <-; lia) Ha3)
      as (vx' & x & lx & cx & Hvx' & -> & Hx & Hlx & Hcx & HxK).
    destruct (view_arg cfg env ct5 K e5 _ Hcfg H5 ltac:(intros ? Hn; rewrite Hky in Hn; injection Hn as <-; lia) Ha5)
      as (vy' & y & ly & cy & Hvy' & -> & Hy & Hly & Hcy & HyK).
    rewrite Hvx in Hvx'. injection Hvx' as <-. rewrite Hvy in Hvy'. injection Hvy' as <-.
    destruct (int_arg cfg env ct4 ms e4 _ Hms Ha4) as (s & a & -> & Ha & Hsa & _).
    simpl in Hs. destruct a1, a2; try discriminate.
    destruct ((PrimBits.width x =? z) && (PrimBits.width y =? z0)); simpl in Hs; [| discriminate].
    injection Hs as <-.
    destruct (set_slice_spec x y s) as (Hgn & Hgu).
    destruct (Hb env lx cx ly cy a Hx Hy Ha) as (l' & z' & Hm & Hul' & Hzv).
    eapply project_ok; [done | done | exact Hp | exact Hm | | | | done].
    + by rewrite Hul', Hlx, Hgn.
    + rewrite Hzv, Hgu, Hlx, Hly, Hcx, Hcy, Hsa, N2Z.id by lia. done.
    + rewrite Hgn. lia.
Qed.
