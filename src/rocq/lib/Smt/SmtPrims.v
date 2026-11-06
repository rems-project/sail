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

(** * Verified SMT generators for Sail primitives

Each primitive [p] has a generator [gen_p], with a theorem
[gen_p_correct : implements p_prim gen_p], where [p_prim] is the
specification in [SmtSpec]. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From stdpp Require Import base.
From stdpp Require Import list.

From Sail Require Import Ast.
From Sail Require PrimBits.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtCtyp.
From Sail Require Import Smt.SmtGen.
From Sail Require Import Smt.SmtSpec.

Open Scope string_scope.

(** ** [eq_bool] *)

Definition gen_eq_bool : generator := λ cfg cts rt es,
  match cts, rt, es with
  | [CT_bool; CT_bool], CT_bool, [e1; e2] => ret (Eq e1 e2)
  | _, _, _ => fail "eq_bool"
  end.

Theorem gen_eq_bool_correct : implements eq_bool_prim gen_eq_bool.
Proof.
  eapply implements2; [reflexivity |].
  intros cfg ct1 ct2 rt e1 e2 _ H1 H2 Hrt.
  (* The only [ctyp] lowering of [bool] is [CT_bool]. *)
  destruct ct1, ct2, rt; try contradiction.
  do 2 eexists. split; [reflexivity |]. split.
  - (* Totality *)
    intros env ([] & He1 & Hs1) ([] & He2 & Hs2); try discriminate.
    split; [| constructor]. eexists. simpl. rewrite He1, He2. by split.
  - (* Correctness *)
    intros env v1 v2 v Ha1 Ha2 Hsem Hv.
    destruct Ha1 as (s1 & He1 & [_ Hr1]), Ha2 as (s2 & He2 & [_ Hr2]).
    destruct v1, v2; simpl in Hsem; try discriminate.
    injection Hsem as <-.
    destruct s1, s2; simpl in Hr1, Hr2; try contradiction; subst.
    apply result_ok_no_checks; [| done].
    intros _. eexists. simpl. rewrite He1, He2. split; [reflexivity |].
    split; [split; done | reflexivity].
Qed.
