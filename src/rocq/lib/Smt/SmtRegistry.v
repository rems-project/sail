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

(** * The verified SMT generators, by name

[lookup name] is the generator that the SMT backend uses for the
primitive it sees as [name]. Every generator in the table is wrapped
in [optimize], and [lookup_correct] states that it implements the
specification of [name] in [SmtSpec]. The backend should only use
generators found here, so that the correspondence between names and
generators is checked rather than written by hand. *)

From Stdlib Require Import String.
From stdpp Require Import base.
From stdpp Require Import list.

From Sail Require Import Smt.SmtGen.
From Sail Require Import Smt.SmtSpec.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtOpt.
From Sail Require Import Smt.SmtInt.
From Sail Require Import Smt.SmtBits.
From Sail Require Import Smt.SmtExtend.
From Sail Require Import Smt.SmtShift.
From Sail Require Import Smt.SmtIndex.
From Sail Require Import Smt.SmtConv.

Open Scope string_scope.

(** ** Miscellaneous generators *)

Definition gen_eq_bool : generator :=
  lift2 (λ chk ct1 ct2 rt e1 e2,
    match ct1, ct2, rt with
    | CT_bool, CT_bool, CT_bool => ret (Eq e1 e2)
    | _, _, _ => fail "eq_bool"
    end).

Lemma gen_eq_bool_correct : implements eq_bool_prim gen_eq_bool.
Proof.
  implements_intro.
  (* The only [ctyp] lowering of [bool] is [CT_bool]. *)
  destruct ct1, ct2, rt; try contradiction.
  gen_exec.
  - (* Totality *)
    intros env ([] & He1 & Hs1) ([] & He2 & Hs2); try discriminate.
    split; [| constructor]. eexists. simpl. rewrite He1, He2. by split.
  - (* Correctness *)
    intros env v1 v2 v Ha1 Ha2 Hsem Hv.
    destruct Ha1 as (s1 & He1 & [_ Hr1]), Ha2 as (s2 & He2 & [_ Hr2]).
    sem_inv Hsem.
    destruct s1, s2; simpl in Hr1, Hr2; try contradiction; subst.
    apply result_ok_no_checks. eexists. simpl. rewrite He1, He2. split; [reflexivity |].
    split; done.
Qed.

(** An entry pairs a name with a generator that implements the
specification of that name. The proof is erased by extraction. *)
Record entry := {
  entry_name : string;
  entry_gen : generator;
  entry_ok : ∃ p, find_prim entry_name = Some p ∧ implements p entry_gen
}.

(** The specification is only mentioned in the (erased) proof, so the
extracted code does not depend on [SmtSpec]. *)
Definition mk_entry (name : string) (g : generator)
    (H : ∃ p, find_prim name = Some p ∧ implements p g) : entry :=
  {| entry_name := name;
     entry_gen := optimize g;
     entry_ok := match H with ex_intro _ p (conj Hp Hg) => ex_intro _ p (conj Hp (optimize_correct p g Hg)) end |}.

Local Notation "name ↦ g 'by' H" := (mk_entry name g (ex_intro _ _ (conj eq_refl H))) (at level 70).

Definition registry : list entry := [
  (* Integers *)
  "add_int" ↦ gen_add_int by gen_add_int_correct;
  "sub_int" ↦ gen_sub_int by gen_sub_int_correct;
  "sub_nat" ↦ gen_sub_nat by gen_sub_nat_correct;
  "neg_int" ↦ gen_neg_int by gen_neg_int_correct;
  "mult_int" ↦ gen_mult_int by gen_mult_int_correct;
  "abs_int" ↦ gen_abs_int by gen_abs_int_correct;
  "max_int" ↦ gen_max_int by gen_max_int_correct;
  "min_int" ↦ gen_min_int by gen_min_int_correct;
  "tdiv_int" ↦ gen_tdiv_int by gen_tdiv_int_correct;
  "tmod_int" ↦ gen_tmod_int by gen_tmod_int_correct;
  "ediv_int" ↦ gen_ediv_int by gen_ediv_int_correct;
  "emod_int" ↦ gen_emod_int by gen_emod_int_correct;
  "pow2" ↦ gen_pow2 by gen_pow2_correct;
  "shl_int" ↦ gen_shl_int by gen_shl_int_correct;
  "shr_int" ↦ gen_shr_int by gen_shr_int_correct;
  "shl_mach_int" ↦ gen_shl_int by gen_shl_mach_int_correct;
  "shr_mach_int" ↦ gen_shr_int by gen_shr_mach_int_correct;
  "eq_int" ↦ gen_eq_int by gen_eq_int_correct;
  "lt" ↦ gen_lt by gen_lt_correct;
  "lteq" ↦ gen_lteq by gen_lteq_correct;
  "gt" ↦ gen_gt by gen_gt_correct;
  "gteq" ↦ gen_gteq by gen_gteq_correct;
  (* Booleans *)
  "eq_bool" ↦ gen_eq_bool by gen_eq_bool_correct;
  (* Bitvectors *)
  "eq_bits" ↦ gen_eq_bits by gen_eq_bits_correct;
  "eq_bit" ↦ gen_eq_bits by gen_eq_bits_correct;
  "neq_bits" ↦ gen_neq_bits by gen_neq_bits_correct;
  "length" ↦ gen_length by gen_length_correct;
  "not_bits" ↦ gen_not_bits by gen_not_bits_correct;
  "and_bits" ↦ gen_and_bits by gen_and_bits_correct;
  "or_bits" ↦ gen_or_bits by gen_or_bits_correct;
  "xor_bits" ↦ gen_xor_bits by gen_xor_bits_correct;
  "add_bits" ↦ gen_add_bits by gen_add_bits_correct;
  "sub_bits" ↦ gen_sub_bits by gen_sub_bits_correct;
  "add_bits_int" ↦ gen_add_bits_int by gen_add_bits_int_correct;
  "sub_bits_int" ↦ gen_sub_bits_int by gen_sub_bits_int_correct;
  "zero_extend" ↦ gen_zero_extend by gen_zero_extend_correct;
  "sign_extend" ↦ gen_sign_extend by gen_sign_extend_correct;
  "sail_truncate" ↦ gen_truncate by gen_truncate_correct;
  "sail_truncateLSB" ↦ gen_truncateLSB by gen_truncateLSB_correct;
  "replicate_bits" ↦ gen_replicate_bits by gen_replicate_bits_correct;
  "shiftl" ↦ gen_shiftl by gen_shiftl_correct;
  "shiftr" ↦ gen_shiftr by gen_shiftr_correct;
  "arith_shiftr" ↦ gen_arith_shiftr by gen_arith_shiftr_correct;
  "shift_bits_left" ↦ gen_shift_bits_left by gen_shift_bits_left_correct;
  "shift_bits_right" ↦ gen_shift_bits_right by gen_shift_bits_right_correct;
  "append" ↦ gen_append by gen_append_correct;
  "append_64" ↦ gen_append by gen_append_64_correct;
  "zeros" ↦ gen_zeros by gen_zeros_correct;
  "ones" ↦ gen_ones by gen_ones_correct;
  (* Indexing and updates *)
  "vector_access" ↦ gen_vector_access by gen_vector_access_correct;
  "bitvector_access" ↦ gen_vector_access by gen_vector_access_correct;
  "vector_access_inc" ↦ gen_vector_access_inc by gen_vector_access_inc_correct;
  "bitvector_access_inc" ↦ gen_vector_access_inc by gen_vector_access_inc_correct;
  "vector_subrange" ↦ gen_vector_subrange by gen_vector_subrange_correct;
  "vector_subrange_inc" ↦ gen_vector_subrange_inc by gen_vector_subrange_inc_correct;
  "slice" ↦ gen_slice by gen_slice_correct;
  "slice_inc" ↦ gen_slice_inc by gen_slice_inc_correct;
  "vector_update" ↦ gen_vector_update by gen_vector_update_correct;
  "vector_update_inc" ↦ gen_vector_update_inc by gen_vector_update_inc_correct;
  "vector_update_subrange" ↦ gen_vector_update_subrange by gen_vector_update_subrange_correct;
  "vector_update_subrange_inc" ↦ gen_vector_update_subrange_inc by gen_vector_update_subrange_inc_correct;
  (* Conversions *)
  "sail_unsigned" ↦ gen_unsigned by gen_unsigned_correct;
  "sail_signed" ↦ gen_signed by gen_signed_correct;
  "count_leading_zeros" ↦ gen_count_leading_zeros by gen_count_leading_zeros_correct;
  "count_trailing_zeros" ↦ gen_count_trailing_zeros by gen_count_trailing_zeros_correct;
  "get_slice_int" ↦ gen_get_slice_int by gen_get_slice_int_correct;
  "set_slice_int" ↦ gen_set_slice_int by gen_set_slice_int_correct;
  "set_slice" ↦ gen_set_slice by gen_set_slice_correct
].

Definition lookup (name : string) : option generator :=
  match List.find (λ en, String.eqb en.(entry_name) name) registry with
  | Some en => Some en.(entry_gen)
  | None => None
  end.

Theorem lookup_correct name g :
  lookup name = Some g → ∃ p, find_prim name = Some p ∧ implements p g.
Proof.
  unfold lookup. destruct (List.find _ registry) as [en |] eqn:E; [| discriminate].
  intros [= <-]. apply find_some in E as [_ Hn%String.eqb_eq].
  rewrite <- Hn. apply entry_ok.
Qed.
