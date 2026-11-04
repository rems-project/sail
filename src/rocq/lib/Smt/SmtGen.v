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

(** * The SMT generation monad

Generators produce an SMT expression, together with a list of
overflow checks. Each check is a boolean SMT expression that is true
when an overflow has occurred. Generators can also fail, when they do
not support a combination of types; this corresponds to
[builtin_type_error] in [smt_gen.ml]. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith.

From stdpp Require Import base.
From stdpp Require Import list.

From Sail Require Import SailBase.
From Sail Require Import Ast.
From Sail Require Import Smt.SmtExp.
From Sail Require Import Smt.SmtCtyp.

Inductive result (A : Type) :=
  | Ok (a : A)
  | Error (msg : string).

Arguments Ok {_} _.
Arguments Error {_} _.

Definition gen (A : Type) : Type := result (A * list exp).

Definition ret {A} (x : A) : gen A := Ok (x, []).

Definition fail {A} (msg : string) : gen A := Error msg.

Definition check (c : exp) : gen unit := Ok (tt, [c]).

Definition bind {A B} (m : gen A) (f : A → gen B) : gen B :=
  match m with
  | Ok (x, cs1) =>
      match f x with
      | Ok (y, cs2) => Ok (y, cs1 ++ cs2)
      | Error msg => Error msg
      end
  | Error msg => Error msg
  end.

Declare Scope gen_scope.
Delimit Scope gen_scope with gen.

Notation "'let*' x ':=' m 'in' k" := (bind m (fun x => k))
  (at level 10, x name, m at level 100, k at level 200) : gen_scope.

Notation "m ;; k" := (bind m (fun _ => k))
  (at level 100, right associativity) : gen_scope.

Open Scope gen_scope.

Lemma bind_Ok {A B} (m : gen A) (f : A → gen B) y cs :
  bind m f = Ok (y, cs) →
  ∃ x cs1 cs2, m = Ok (x, cs1) ∧ f x = Ok (y, cs2) ∧ cs = cs1 ++ cs2.
Proof.
  unfold bind.
  destruct m as [[x cs1] |]; [| discriminate].
  destruct (f x) as [[y' cs2] |] eqn:E; [| discriminate].
  intros H. injection H as <- <-. eauto 10.
Qed.

Lemma ret_Ok {A} (x y : A) cs : ret x = Ok (y, cs) → x = y ∧ cs = [].
Proof. unfold ret. intros H. by injection H as <- <-. Qed.

Lemma bind_Ok_nil {A B} (x : A) (f : A → gen B) : bind (Ok (x, [])) f = f x.
Proof. unfold bind. destruct (f x) as [[] |]; done. Qed.

Lemma check_Ok c u cs : check c = Ok (u, cs) → cs = [c].
Proof. unfold check. intros H. by injection H as _ <-. Qed.

(** ** Correctness of generated code *)

Section correctness.
  Context (env : env).

  (** Every check is a well-sorted boolean. *)
  Definition checks_wf (cs : list exp) : Prop :=
    Forall (λ c, ∃ b, eval env c = Some (Bool b)) cs.

  (** No check signals an overflow. *)
  Definition checks_pass (cs : list exp) : Prop :=
    Forall (λ c, eval env c = Some (Bool false)) cs.

  (** The generated expression [e], with checks [cs], correctly
  implements a primitive with result [v] at return type [rt]:

  - the checks are well-sorted,

  - (soundness) if no check fires then [e] represents [v], and

  - (exactness) if [v] is representable then no check fires.

  Since every check is a boolean, a check fires exactly when [v] is not
  representable at [rt]. *)
  Definition result_ok (rt : ctyp) (e : exp) (cs : list exp) (v : value) : Prop :=
    checks_wf cs ∧
    (checks_pass cs → ∃ s, eval env e = Some s ∧ repr rt s v) ∧
    (valid rt v → checks_pass cs).

  (** An argument expression [e] represents [v] at type [ct]. *)
  Definition arg_ok (ct : ctyp) (e : exp) (v : value) : Prop :=
    ∃ s, eval env e = Some s ∧ repr ct s v.

  Lemma checks_wf_app cs1 cs2 : checks_wf cs1 → checks_wf cs2 → checks_wf (cs1 ++ cs2).
  Proof. apply Forall_app_2. Qed.

  Lemma checks_pass_app cs1 cs2 : checks_pass (cs1 ++ cs2) ↔ checks_pass cs1 ∧ checks_pass cs2.
  Proof. apply Forall_app. Qed.

  Lemma result_ok_no_checks rt e v :
    (∃ s, eval env e = Some s ∧ repr rt s v) →
    result_ok rt e [] v.
  Proof.
    intros H. split; [constructor |]. split; [done | constructor].
  Qed.
End correctness.

(** ** Uniform correctness statement for primitives

Every primitive is described by its Sail signature, as a list of
[styp]s, and its semantics on values, which is the corresponding
[PrimInt]/[PrimBits] function lifted to [value]s. The semantics
returns [None] when the arguments violate the constraints of the
primitive's Sail type (e.g. an out of range index), so typing
preconditions live in the specification rather than in each
theorem. *)

Record prim := {
  prim_name : string;
  prim_args : list styp;
  prim_ret : styp;
  prim_sem : list value → option value
}.

(** All generators have the same shape, whatever the arity. The flag
says whether the result must be checked for overflow, see [typed] in
[SmtCtyp]. *)
Definition generator : Type := bool → list ctyp → ctyp → list exp → gen exp.

(** [has_sort env e srt]: [e] evaluates to a value of sort [srt]. *)
Definition has_sort (env : env) (e : exp) (srt : sort) : Prop :=
  ∃ s, eval env e = Some s ∧ sort_of s = srt.

(** The generated expression has the sort of [rt], and every check is a
well-sorted boolean. *)
Definition result_wf (env : env) (rt : ctyp) (e : exp) (cs : list exp) : Prop :=
  has_sort env e (ctyp_sort rt) ∧ Forall (λ c, has_sort env c SBool) cs.

Lemma arg_ok_has_sort env ct e v :
  arg_ok env ct e v → has_sort env e (ctyp_sort ct).
Proof. intros (s & He & Hr). exists s. split; [done |]. by eapply repr_sort. Qed.

(** [implements p g] says [g] is a total and correct SMT implementation
of [p]. For any Jib lowering of the argument and return types (any
[ctyp]s that are [subtyp]s of the Sail types), and any argument
expressions:

- (totality) the generator succeeds, and for any arguments of the
  right SMT sort its result and checks are well-sorted. This holds even
  for arguments that violate the constraints of the Sail type, or a
  result that does not have its static type. The SMT backend can hoist
  a call out of a conditional, e.g. turning [if a then b() else c()]
  into [let x = b(); let y = c(); if a then x else y], so a call is
  generated even when the constraints on its arguments only held
  because of [a].

- (correctness) when the arguments represent values on which [p] is
  defined, the result is correct in the sense of [result_ok]: sound,
  with checks that fire exactly when the result does not fit in [rt].

The only assumption about the Sail type checker is [typed chk rt v]: the
result has a type compatible with its static return type. When [chk] is
true and [rt] is [CT_fint] or [CT_sbits] this says nothing about the
size of the result, so overflow is fully covered by [result_ok].

Note that exactness of the overflow checks is only guaranteed when the
semantics is defined. For a hoisted call whose arguments violate the
constraints of the Sail type, the checks are well-sorted but may fire,
so the backend must guard them by a path condition under which the
call's constraints hold. *)
Definition implements (p : prim) (g : generator) : Prop :=
  ∀ chk cts rt es,
    Forall2 subtyp cts p.(prim_args) →
    subtyp rt p.(prim_ret) →
    length es = length cts →
    ∃ e cs, g chk cts rt es = Ok (e, cs) ∧
      (∀ env, Forall2 (λ ct e, has_sort env e (ctyp_sort ct)) cts es →
              result_wf env rt e cs) ∧
      (∀ env vs v,
         Forall3 (arg_ok env) cts es vs →
         p.(prim_sem) vs = Some v →
         typed chk rt v →
         result_ok env rt e cs v).

(** ** Generators of fixed arity

Generators are written as curried functions of the argument types and
expressions, and turned into a [generator] with [liftN]. The intro rule
[implementsN] for [liftN g] states the correctness of [g] directly, so
proofs about individual primitives don't need to destructure the
argument lists. *)

Definition lift1 (g : bool → ctyp → ctyp → exp → gen exp) : generator := λ chk cts rt es,
  match cts, es with
  | [ct1], [e1] => g chk ct1 rt e1
  | _, _ => fail "arity"
  end.

Definition lift2 (g : bool → ctyp → ctyp → ctyp → exp → exp → gen exp) : generator := λ chk cts rt es,
  match cts, es with
  | [ct1; ct2], [e1; e2] => g chk ct1 ct2 rt e1 e2
  | _, _ => fail "arity"
  end.

Definition lift3 (g : bool → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → gen exp) : generator := λ chk cts rt es,
  match cts, es with
  | [ct1; ct2; ct3], [e1; e2; e3] => g chk ct1 ct2 ct3 rt e1 e2 e3
  | _, _ => fail "arity"
  end.

Definition lift4 (g : bool → ctyp → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → exp → gen exp) : generator := λ chk cts rt es,
  match cts, es with
  | [ct1; ct2; ct3; ct4], [e1; e2; e3; e4] => g chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4
  | _, _ => fail "arity"
  end.

Definition lift5 (g : bool → ctyp → ctyp → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → exp → exp → gen exp) : generator := λ chk cts rt es,
  match cts, es with
  | [ct1; ct2; ct3; ct4; ct5], [e1; e2; e3; e4; e5] => g chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5
  | _, _ => fail "arity"
  end.

Ltac inv_lists :=
  repeat match goal with
  | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
  | H : Forall3 _ (_ :: _) _ _ |- _ => inversion H; subst; clear H
  | H : Forall3 _ [] _ _ |- _ => inversion H; subst; clear H
  end.

Section intro.
  Context (p : prim).

  Lemma implements1 (g : bool → ctyp → ctyp → exp → gen exp) t1 :
    p.(prim_args) = [t1] →
    (∀ chk ct1 rt e1,
       subtyp ct1 t1 → subtyp rt p.(prim_ret) →
       ∃ e cs, g chk ct1 rt e1 = Ok (e, cs) ∧
         (∀ env, has_sort env e1 (ctyp_sort ct1) →
                 result_wf env rt e cs) ∧
         (∀ env v1 v,
            arg_ok env ct1 e1 v1 →
            p.(prim_sem) [v1] = Some v →
            typed chk rt v →
            result_ok env rt e cs v)) →
    implements p (lift1 g).
  Proof.
    intros Hargs H chk cts rt es Hcts Hrt Hlen. rewrite Hargs in Hcts.
    destruct cts as [| ct1 [| ? ?]]; inv_lists.
    destruct es as [| e1 [|]]; simpl in Hlen; try discriminate.
    destruct (H chk ct1 rt e1) as (e & cs & Hg & Hwf & Hok); [done.. |].
    exists e, cs. split; [done |]. split.
    - intros env Hs. inv_lists. eauto.
    - intros env vs v Ha. inv_lists. eauto.
  Qed.

  Lemma implements2 (g : bool → ctyp → ctyp → ctyp → exp → exp → gen exp) t1 t2 :
    p.(prim_args) = [t1; t2] →
    (∀ chk ct1 ct2 rt e1 e2,
       subtyp ct1 t1 → subtyp ct2 t2 → subtyp rt p.(prim_ret) →
       ∃ e cs, g chk ct1 ct2 rt e1 e2 = Ok (e, cs) ∧
         (∀ env, has_sort env e1 (ctyp_sort ct1) →
                 has_sort env e2 (ctyp_sort ct2) →
                 result_wf env rt e cs) ∧
         (∀ env v1 v2 v,
            arg_ok env ct1 e1 v1 →
            arg_ok env ct2 e2 v2 →
            p.(prim_sem) [v1; v2] = Some v →
            typed chk rt v →
            result_ok env rt e cs v)) →
    implements p (lift2 g).
  Proof.
    intros Hargs H chk cts rt es Hcts Hrt Hlen. rewrite Hargs in Hcts.
    destruct cts as [| ct1 [| ct2 [| ? ?]]]; inv_lists.
    destruct es as [| e1 [| e2 [|]]]; simpl in Hlen; try discriminate.
    destruct (H chk ct1 ct2 rt e1 e2) as (e & cs & Hg & Hwf & Hok); [done.. |].
    exists e, cs. split; [done |]. split.
    - intros env Hs. inv_lists. eauto.
    - intros env vs v Ha. inv_lists. eauto.
  Qed.

  Lemma implements3 (g : bool → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → gen exp) t1 t2 t3 :
    p.(prim_args) = [t1; t2; t3] →
    (∀ chk ct1 ct2 ct3 rt e1 e2 e3,
       subtyp ct1 t1 → subtyp ct2 t2 → subtyp ct3 t3 → subtyp rt p.(prim_ret) →
       ∃ e cs, g chk ct1 ct2 ct3 rt e1 e2 e3 = Ok (e, cs) ∧
         (∀ env, has_sort env e1 (ctyp_sort ct1) →
                 has_sort env e2 (ctyp_sort ct2) →
                 has_sort env e3 (ctyp_sort ct3) →
                 result_wf env rt e cs) ∧
         (∀ env v1 v2 v3 v,
            arg_ok env ct1 e1 v1 →
            arg_ok env ct2 e2 v2 →
            arg_ok env ct3 e3 v3 →
            p.(prim_sem) [v1; v2; v3] = Some v →
            typed chk rt v →
            result_ok env rt e cs v)) →
    implements p (lift3 g).
  Proof.
    intros Hargs H chk cts rt es Hcts Hrt Hlen. rewrite Hargs in Hcts.
    destruct cts as [| ct1 [| ct2 [| ct3 [| ? ?]]]]; inv_lists.
    destruct es as [| e1 [| e2 [| e3 [|]]]]; simpl in Hlen; try discriminate.
    destruct (H chk ct1 ct2 ct3 rt e1 e2 e3) as (e & cs & Hg & Hwf & Hok); [done.. |].
    exists e, cs. split; [done |]. split.
    - intros env Hs. inv_lists. eauto.
    - intros env vs v Ha. inv_lists. eauto.
  Qed.

  Lemma implements4 (g : bool → ctyp → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → exp → gen exp) t1 t2 t3 t4 :
    p.(prim_args) = [t1; t2; t3; t4] →
    (∀ chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4,
       subtyp ct1 t1 → subtyp ct2 t2 → subtyp ct3 t3 → subtyp ct4 t4 → subtyp rt p.(prim_ret) →
       ∃ e cs, g chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4 = Ok (e, cs) ∧
         (∀ env, has_sort env e1 (ctyp_sort ct1) →
                 has_sort env e2 (ctyp_sort ct2) →
                 has_sort env e3 (ctyp_sort ct3) →
                 has_sort env e4 (ctyp_sort ct4) →
                 result_wf env rt e cs) ∧
         (∀ env v1 v2 v3 v4 v,
            arg_ok env ct1 e1 v1 →
            arg_ok env ct2 e2 v2 →
            arg_ok env ct3 e3 v3 →
            arg_ok env ct4 e4 v4 →
            p.(prim_sem) [v1; v2; v3; v4] = Some v →
            typed chk rt v →
            result_ok env rt e cs v)) →
    implements p (lift4 g).
  Proof.
    intros Hargs H chk cts rt es Hcts Hrt Hlen. rewrite Hargs in Hcts.
    destruct cts as [| ct1 [| ct2 [| ct3 [| ct4 [| ? ?]]]]]; inv_lists.
    destruct es as [| e1 [| e2 [| e3 [| e4 [|]]]]]; simpl in Hlen; try discriminate.
    destruct (H chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4) as (e & cs & Hg & Hwf & Hok); [done.. |].
    exists e, cs. split; [done |]. split.
    - intros env Hs. inv_lists. eauto.
    - intros env vs v Ha. inv_lists. eauto.
  Qed.

  Lemma implements5 (g : bool → ctyp → ctyp → ctyp → ctyp → ctyp → ctyp → exp → exp → exp → exp → exp → gen exp) t1 t2 t3 t4 t5 :
    p.(prim_args) = [t1; t2; t3; t4; t5] →
    (∀ chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5,
       subtyp ct1 t1 → subtyp ct2 t2 → subtyp ct3 t3 → subtyp ct4 t4 → subtyp ct5 t5 → subtyp rt p.(prim_ret) →
       ∃ e cs, g chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5 = Ok (e, cs) ∧
         (∀ env, has_sort env e1 (ctyp_sort ct1) →
                 has_sort env e2 (ctyp_sort ct2) →
                 has_sort env e3 (ctyp_sort ct3) →
                 has_sort env e4 (ctyp_sort ct4) →
                 has_sort env e5 (ctyp_sort ct5) →
                 result_wf env rt e cs) ∧
         (∀ env v1 v2 v3 v4 v5 v,
            arg_ok env ct1 e1 v1 →
            arg_ok env ct2 e2 v2 →
            arg_ok env ct3 e3 v3 →
            arg_ok env ct4 e4 v4 →
            arg_ok env ct5 e5 v5 →
            p.(prim_sem) [v1; v2; v3; v4; v5] = Some v →
            typed chk rt v →
            result_ok env rt e cs v)) →
    implements p (lift5 g).
  Proof.
    intros Hargs H chk cts rt es Hcts Hrt Hlen. rewrite Hargs in Hcts.
    destruct cts as [| ct1 [| ct2 [| ct3 [| ct4 [| ct5 [| ? ?]]]]]]; inv_lists.
    destruct es as [| e1 [| e2 [| e3 [| e4 [| e5 [|]]]]]]; simpl in Hlen; try discriminate.
    destruct (H chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5) as (e & cs & Hg & Hwf & Hok); [done.. |].
    exists e, cs. split; [done |]. split.
    - intros env Hs. inv_lists. eauto.
    - intros env vs v Ha. inv_lists. eauto.
  Qed.
End intro.

(** ** Proof automation for [implements]

Most proofs of [implements p g] follow the same steps: introduce the
arguments with [implements_intro], state the correctness of one path
through the generator with [gen_path], run the generator with
[gen_exec] using the totality lemmas of its building blocks, and then
take apart the arguments with [arg_inv] and [sort_inv].

[gen_exec], [arg_inv] and [sort_inv] are extended with rules for each
building block as it is defined, in the files that follow, by
redefining [gen_exec_step] and [inv_rule] to try a new rule after the
existing ones. *)

(** [implements_intro], on a goal [implements p (liftN g)], applies the
[implementsN] rule for the arity of the primitive, and introduces [chk], [ct1 .. ctN], [rt], [e1 .. eN],
[H1 .. HN] and [Hrt]. The return type in [Hrt] is computed,
or rewritten with [Hret : prim_ret p = t] when there is one. *)
Ltac implements_intro :=
  first
    [ eapply implements1; [first [eassumption | reflexivity] |]; intros chk ct1 rt e1 H1 Hrt
    | eapply implements2; [first [eassumption | reflexivity] |]; intros chk ct1 ct2 rt e1 e2 H1 H2 Hrt
    | eapply implements3; [first [eassumption | reflexivity] |]; intros chk ct1 ct2 ct3 rt e1 e2 e3 H1 H2 H3 Hrt
    | eapply implements4; [first [eassumption | reflexivity] |]; intros chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4 H1 H2 H3 H4 Hrt
    | eapply implements5; [first [eassumption | reflexivity] |];
      intros chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4 e5 H1 H2 H3 H4 H5 Hrt ];
  cbv beta zeta;
  lazymatch goal with
  | Hret : prim_ret _ = _, H : subtyp _ (prim_ret _) |- _ => rewrite Hret in H
  | H : subtyp ?r (prim_ret ?p) |- _ =>
      let t := eval vm_compute in (prim_ret p) in change (subtyp r t) in H
  end.

(** [gen_path m as H], on a goal [∃ e cs, g = Ok (e, cs) ∧ P e cs], adds
the hypothesis [H : ∃ e cs, m = Ok (e, cs) ∧ P e cs] and proves it
first. It states the correctness of a path through the generator that
several cases share, without repeating [P]. *)
Tactic Notation "gen_path" constr(m) "as" ident(H) :=
  lazymatch goal with
  | |- ∃ e cs, _ = Ok (e, cs) ∧ @?P e cs =>
      let T := eval cbv beta in (∃ e cs, m = Ok (e, cs) ∧ P e cs) in
      assert (H : T)
  | _ => fail "gen_path: the goal is not of the form ∃ e cs, _ = Ok (e, cs) ∧ _"
  end.

(** [gen_exec] runs the generator on a goal [∃ e cs, g = Ok (e, cs) ∧ P e cs].
Each step is a rule from [gen_exec_step]: a [bind] of a total
generator is replaced by its result, and a final total generator is
replaced by fresh [e] and [cs], with hypotheses [Hg] that it returns
them and [Hwf] for its well-sortedness. What is left is the two
conjuncts of [P e cs]. *)
Ltac2 mutable gen_exec_step () : unit :=
  ltac1:(
    lazymatch goal with
    | |- ∃ e cs, bind (Ok (_, [])) _ = Ok (e, cs) ∧ _ => rewrite bind_Ok_nil; cbv beta
    | |- ∃ e cs, ret _ = Ok (e, cs) ∧ _ => do 2 eexists; split; [reflexivity | split]
    | |- ∃ e cs, Ok _ = Ok (e, cs) ∧ _ => do 2 eexists; split; [reflexivity | split]
    end).

Ltac2 gen_exec () :=
  let rec go () :=
    lazy_match! goal with
    | [ |- ∃ e cs, _ = Ok (e, cs) ∧ _ ] =>
        Control.plus
          (fun () => Control.once gen_exec_step)
          (fun _ => Control.throw (Tactic_failure (Some (Message.of_string "gen_exec: no rule applies"))));
        Control.enter go
    | [ |- _ ] => ()
    end
  in
  go ().

Ltac gen_exec := ltac2:(gen_exec ()).

(** Find the first hypothesis, most recent first, for which [f] returns a result. *)
Ltac2 find_hyp (f : constr -> constr -> 'a option) : 'a option :=
  let rec go hs :=
    match hs with
    | [] => None
    | (h, _, t) :: hs =>
        match f (Control.hyp h) t with
        | Some x => Some x
        | None => go hs
        end
    end
  in
  go (List.rev (Control.hyps ())).

(** [inv_rule] turns a hypothesis [h : t], an [arg_ok] or a [has_sort]
for an argument, into a proof of the facts that can be derived from
it, given the other hypotheses describing the argument's type. *)
Ltac2 mutable inv_rule (_ : constr) (_ : constr) : constr option := None.

Ltac2 inv (h : constr) (p : Std.intro_pattern) :=
  let t := Constr.type h in
  match inv_rule h t with
  | Some c => Std.specialize (c, Std.NoBindings) (Some p)
  | None =>
      Control.throw (Tactic_failure (Some (Message.concat
        (Message.of_string "No rule to invert ") (Message.of_constr t))))
  end.

Ltac2 inv1 (h : Ltac1.t) (p : Ltac1.t) :=
  inv (Option.get (Ltac1.to_constr h)) (Option.get (Ltac1.to_intro_pattern p)).

(** [arg_inv Ha as pat], for [Ha : arg_ok env ct e v], destructs the
value [v] and the evaluation of [e], using what is known about [ct]. *)
Tactic Notation "arg_inv" constr(H) "as" simple_intropattern(p) :=
  let f := ltac2:(h p |- inv1 h p) in f H p.

(** [sort_inv Hs as pat], for [Hs : has_sort env e (ctyp_sort ct)],
destructs the evaluation of [e]. *)
Tactic Notation "sort_inv" constr(H) "as" simple_intropattern(p) :=
  let f := ltac2:(h p |- inv1 h p) in f H p.

(** Turn boolean comparisons in hypotheses into propositions. *)
Ltac bool_to_prop :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _)%N = true |- _ => apply N.leb_le in H
  | H : (_ <? _)%N = true |- _ => apply N.ltb_lt in H
  | H : (_ =? _)%N = true |- _ => apply N.eqb_eq in H
  end.
