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

From Stdlib Require Import String.
From Stdlib Require Import BinInt.
From Stdlib Require Import BinNat.

From stdpp Require Import base.

From Sail Require Import Assignment.
From Sail Require Import Ast.
From Sail Require Import AstInduction.
From Sail Require Import IdUtil.
From Sail Require Import ListUtil.
From Sail Require Import OptionUtil.
From Sail Require Import Tactics.
From Sail Require Import ValueType.
From Sail Require Import Domain.Lattice.
From Sail Require Domain.AbsValue.
From Sail Require Domain.AbsBitvector.
From Sail Require Domain.Interval.
From Sail Require Domain.TransferBitvectorInterval.
From Sail Require PatternMatch.
From Sail Require TypeAnnot.
From Sail Require Import Monad.

(**
Now we define a 'zipper' type [zexp] for the Sail expression ([exp])
type.

Note that unlike a traditional zipper for a genric list or tree, we can't
traverse the zipper in any order. The only valid traversal order is
exactly the evaluation order demanded by Sail. A traditional list
zipper might look like:

<<
Inductive zipper {A} : Type := list A * A * list A
>>

where we can traverse either left or right by moving the focus (middle
element above). In the [zexp] type, this looks more like:

<<
Inductive zipper {R A} : Type := list R * (R + exp A) * list (exp A)
>>

So the focus is always either an unevaluated expression or some type
representing a partially/fully evaluated expression [R] - hence we can
only move left to right as we evaluate, turning [exp A] into [R].

To make it not horribly blow up in size, we factor out related
expressions with similar control-flow rules, so all two-argument
left-to-right evaluation contstructors are handled by [Z_pair_1] and
[Z_pair_2]. We also flatten the [exp] type, by inlining the auxilliary
[pexp] type, and changing the [lexp] type into the [zlexp] type we've
just defined. This avoids any of the mutual recursion that would make
defining this type awkward.
*)

Inductive single_case : Set :=
| Field : id → single_case
| Internal_assume : n_constraint → single_case
| Internal_return : single_case
| Throw : single_case
| Typ : typ → single_case.

Inductive pair_case : Set :=
| Vector_append : pair_case
| Cons : pair_case.

Inductive list_case : Set :=
| List : list_case
| Tuple : list_case
| Vector : list_case
| Bitvector : list_case.

Inductive match_case : Set :=
| Match : match_case
| Letbind : match_case
| Try : match_case
| Internal_plet : match_case.

Inductive zexp_aux {V : Type} {R : Set} {S : Type} {A : Set} : Type :=
| Z_single : zexp → single_case → zexp_aux
| Z_return : zexp → zexp_aux
| Z_inline : zexp → zexp_aux
(* The body of a [try], with its handlers. *)
| Z_try : zexp → list (pat A * option (exp A) * exp A) → zexp_aux
(* The handlers of a [try] whose body may have thrown. Holds the result of the
   body for when it did not. *)
| Z_try_handlers : zexp → S * R → zexp_aux
| Z_exit : zexp → zexp_aux
| Z_assert : zexp → exp A → zexp_aux
| Z_assert_message : zexp → R → zexp_aux
| Z_pair_1 : zexp → pair_case → exp A → zexp_aux
| Z_pair_2 : zexp → pair_case → R → zexp_aux
| Z_list : zexp → list_case → list R → list (exp A) → zexp_aux
| Z_app : zexp → id → list R → list (exp A) → zexp_aux
| Z_block : zexp → list R → list (exp A) → zexp_aux
| Z_if_cond : zexp → exp A → exp A → zexp_aux
| Z_if_then : zexp → S * R → exp A → zexp_aux
| Z_if_else : zexp → R → S * R → zexp_aux
| Z_match_head : zexp →
                 match_case →
                 list (S * pat A * option R * R) →
                 option (list (pat A * option (exp A) * exp A)) →
                 zexp_aux
| Z_match_arms_guard : zexp →
                       match_case →
                       V →
                       S * R →
                       list (S * pat A * option R * R) →
                       pat A →
                       bool →
                       exp A →
                       option (list (pat A * option (exp A) * exp A)) →
                       zexp_aux
| Z_match_arms_body : zexp →
                      match_case →
                      V →
                      S * R →
                      list (S * pat A * option R * R) →
                      pat A →
                      option R →
                      option (list (pat A * option (exp A) * exp A)) →
                      zexp_aux
| Z_assign_left : zexp → zlexp A → list R → list (exp A) → exp A → zexp_aux
| Z_assign_right : zexp → zlexp A → list R → zexp_aux
| Z_var_left : zexp → zlexp A → list R → list (exp A) → exp A → exp A → zexp_aux
| Z_var_right : zexp → zlexp A → list R → exp A → zexp_aux
| Z_var_body : zexp → zlexp A → list R → R → zexp_aux
| Z_struct : zexp → struct_name → list (id * R) → id → list (fexp A) → zexp_aux
| Z_struct_update_base : zexp → struct_name → list (fexp A) → zexp_aux
| Z_struct_update : zexp → struct_name → R → list (id * R) → id → list (fexp A) → zexp_aux

with zexp {V : Type} {R : Set} {S : Type} {A : Set} : Type :=
| Z_aux : zexp_aux → annot A → zexp
| Z_top : zexp.

Arguments zexp_aux V R S A : clear implicits.
Arguments zexp V R S A : clear implicits.

Definition unwrap_arm {A : Set} (arm : pexp A) : pat A * option (exp A) * exp A :=
  match arm with
  | Pat_aux (Pat_exp pat body) _ => (pat, None, body)
  | Pat_aux (Pat_when pat guard body) _ => (pat, Some guard, body)
  end.

(**
As we partially evaluate expressions, we can compute a reduced
(residual) expression of (OCaml) type << BUILDER(Tannot).t >>. We can
avoid the cost of doing this by instantiating this type as [unit]
using the [UnitBuilder] module - In this case our partial evaluator
just becomes a regular (but symbolic) evaluator.

We also define the obvious [ExpBuilder] module that actually builds Sail
expressions.

One gotcha with this module is that all the lists are provided in
reverse order, so [mk_list ann Tuple [x; y; z]] will construct
[E_aux (E_tuple [z; y; x]) ann]. This is because the evaluator conses
newly evaluated items to lists of evaluated items [e :: es], rather
than appending them [es ++ [e]] (as this would be slower). In the
UnitBuilder case, we then completely skip the cost of reversing
the lists.
*)

Module Type BUILDER (Tannot : TypeAnnot.S).
  Parameter t : Set.

  Parameter mk_app     : annot Tannot.t → id → list t → t.
  Parameter mk_config  : annot Tannot.t → list string → t.
  Parameter mk_id      : annot Tannot.t → id → t.
  Parameter mk_block   : annot Tannot.t → list t → t.
  Parameter mk_exit    : annot Tannot.t → t → t.
  Parameter mk_ite     : annot Tannot.t → t → t → t → t.
  Parameter mk_list    : annot Tannot.t → list_case → list t → t.
  Parameter mk_literal : annot Tannot.t → lit → t.
  Parameter mk_match   : annot Tannot.t → match_case → t → list (pat Tannot.t * option t * t) → t.
  Parameter mk_assert  : annot Tannot.t → t → t → t.
  Parameter mk_pair    : annot Tannot.t → pair_case → t → t → t.
  Parameter mk_ref     : annot Tannot.t → id → t.
  Parameter mk_return  : annot Tannot.t → t → t.
  Parameter mk_inline  : annot Tannot.t → t → t.
  Parameter mk_single  : annot Tannot.t → single_case → t → t.
  Parameter mk_var     : annot Tannot.t → zlexp Tannot.t → list t → t → t → t.
  Parameter mk_assign  : annot Tannot.t → zlexp Tannot.t → list t → t → t.
  Parameter mk_undef   : annot Tannot.t → t.
  Parameter mk_struct  : annot Tannot.t → struct_name → list (id * t) → t.
  Parameter mk_struct_update : annot Tannot.t → struct_name → t → list (id * t) → t.
End BUILDER.

Module UnitBuilder (Tannot : TypeAnnot.S) <: BUILDER Tannot.
  Definition t := unit.

  Definition mk_app     (_ : annot Tannot.t) (_ : id) (_ : list t) := tt.
  Definition mk_config  (_ : annot Tannot.t) (_ : list string) := tt.
  Definition mk_id      (_ : annot Tannot.t) (_ : id) := tt.
  Definition mk_block   (_ : annot Tannot.t) (_ : list t) := tt.
  Definition mk_exit    (_ : annot Tannot.t) (_ : t) := tt.
  Definition mk_ite     (_ : annot Tannot.t) (_ : t) (_ : t) (_ : t) := tt.
  Definition mk_list    (_ : annot Tannot.t) (_ : list_case) (_ : list t) := tt.
  Definition mk_literal (_ : annot Tannot.t) (_ : lit) := tt.
  Definition mk_match   (_ : annot Tannot.t) (_ : match_case) (_ : t) (_ : list (pat Tannot.t * option t * t)) := tt.
  Definition mk_assert  (_ : annot Tannot.t) (_ : t) (_ : t) := tt.
  Definition mk_pair    (_ : annot Tannot.t) (_ : pair_case) (_ : t) (_ : t) := tt.
  Definition mk_ref     (_ : annot Tannot.t) (_ : id) := tt.
  Definition mk_return  (_ : annot Tannot.t) (_ : t) := tt.
  Definition mk_inline  (_ : annot Tannot.t) (_ : t) := tt.
  Definition mk_single  (_ : annot Tannot.t) (_ : single_case) (_ : t) := tt.
  Definition mk_var     (_ : annot Tannot.t) (_ : zlexp Tannot.t) (_ : list t) (_ : t) (_ : t) := tt.
  Definition mk_assign  (_ : annot Tannot.t) (_ : zlexp Tannot.t) (_ : list t) (_ : t) := tt.
  Definition mk_undef   (_ : annot Tannot.t) := tt.
  Definition mk_struct  (_ : annot Tannot.t) (_ : struct_name) (_ : list (id * t)) := tt.
  Definition mk_struct_update (_ : annot Tannot.t) (_ : struct_name) (_ : t) (_ : list (id * t)) := tt.
End UnitBuilder.

Module ExpBuilder (Tannot : TypeAnnot.S) <: BUILDER Tannot.
  Definition t := exp Tannot.t.

  Definition mk_app (ann : annot Tannot.t) (f : id) (xs : list t) := E_aux (E_app f xs) ann.

  Definition mk_config (ann : annot Tannot.t) (key : list string) := E_aux (E_config key) ann.

  Definition mk_id (ann : annot Tannot.t) (id : id) := E_aux (E_id id) ann.

  Definition mk_block (ann : annot Tannot.t) (exps : list t) := E_aux (E_block (List.rev exps)) ann.

  Definition mk_exit (ann : annot Tannot.t) (x : t) := E_aux (E_exit x) ann.

  Definition mk_ite (ann : annot Tannot.t) (iexp : t) (texp : t) (eexp : t) := E_aux (E_if iexp texp eexp) ann.

  Definition mk_list (ann : annot Tannot.t) (c : list_case) (xs : list t) :=
    match c with
    | List => E_aux (E_list (List.rev xs)) ann
    | Tuple => E_aux (E_tuple (List.rev xs)) ann
    | Vector => E_aux (E_vector (List.rev xs)) ann
    | Bitvector => E_aux (E_vector (List.rev xs)) ann
    end.

  Definition mk_literal (ann : annot Tannot.t) (l : lit) := E_aux (E_lit l) ann.

  Definition mk_pexp (ann : annot Tannot.t) (arm : pat Tannot.t * option t * t) :=
    let '(pat, guard_opt, body) := arm in
    match guard_opt with
    | None   => Pat_aux (Pat_exp pat body) ann
    | Some g => Pat_aux (Pat_when pat g body) ann
    end.

  Definition mk_match (ann : annot Tannot.t) (c : match_case) (head_exp : t) (arms : list (pat Tannot.t * option t * t)) :=
    match c with
    | Try => E_aux (E_try head_exp (List.map (mk_pexp ann) arms)) ann
    | Match | Letbind =>
        match arms with
        | [(pat, None, body)] =>
            E_aux (E_let pat head_exp body) ann
        | _ => E_aux (E_match head_exp (List.map (mk_pexp ann) arms)) ann
        end
    | Internal_plet =>
        match arms with
        | [(pat, None, body)] =>
            E_aux (E_internal_plet pat head_exp body) ann
        | _ => E_aux (E_match head_exp (List.map (mk_pexp ann) arms)) ann
        end
    end.

  Definition mk_assert (ann : annot Tannot.t) (b : t) (msg : t) :=
    E_aux (E_assert b msg) ann.

  Definition mk_pair (ann : annot Tannot.t) (c : pair_case) (x : t) (y : t) :=
    match c with
    | Cons => E_aux (E_cons x y) ann
    | Vector_append => E_aux (E_vector_append x y) ann
    end.

  Definition mk_ref (ann : annot Tannot.t) (reg : id) := E_aux (E_ref reg) ann.

  Definition mk_return (ann : annot Tannot.t) (x : t) := E_aux (E_return x) ann.

  Definition mk_inline (ann : annot Tannot.t) (x : t) :=
    let '(loc, tannot) := ann in
    E_aux (E_block [x]) (loc, Tannot.annotate loc "inline" tannot).

  Definition mk_single (ann : annot Tannot.t) (c : single_case) (x : t) :=
    match c with
    | Field fld => E_aux (E_field x fld) ann
    | Internal_assume nc => E_aux (E_internal_assume nc x) ann
    | Internal_return => E_aux (E_return x) ann
    | Throw => E_aux (E_throw x) ann
    | Typ typ => E_aux (E_typ typ x) ann
    end.

  Definition mk_var (ann : annot Tannot.t) (l : zlexp Tannot.t) (args : list t) (x : t) (body : t) :=
    match update_zlexp_subexps args l with
    | (Some l', _) => E_aux (E_var l' x body) ann
    | _ => E_aux E_undef ann
    end.

  Definition mk_assign  (ann : annot Tannot.t) (l : zlexp Tannot.t) (args : list t) (x : t) :=
    match update_zlexp_subexps args l with
    | (Some l', _) => E_aux (E_assign l' x) ann
    | _ => E_aux E_undef ann
    end.

  Definition mk_undef (ann : annot Tannot.t) := E_aux E_undef ann.

  Definition mk_fexp (ann : annot Tannot.t) (kv : id * t) : fexp Tannot.t :=
    let '(k, v) := kv in FE_aux (FE_fexp k v) ann.

  Definition mk_struct (ann : annot Tannot.t) (sn : struct_name) (fs : list (id * t)) : t :=
    E_aux (E_struct sn (List.map (mk_fexp ann) (List.rev fs))) ann.

  Definition mk_struct_update (ann : annot Tannot.t) (sn : struct_name) (base : t) (fs : list (id * t)) : t :=
    E_aux (E_struct_update base (List.map (mk_fexp ann) (List.rev fs))) ann.
End ExpBuilder.

Module Residual (Tannot : TypeAnnot.S) (B : BUILDER Tannot) (L : SAIL_VALUE).
  Module Matching := L.Matching Tannot.
  Module Destructure := Assignment.Typed Tannot.

  (** The value of an expression, on the executions where it has one.

      [this] is [None] when evaluation has diverged, i.e. no execution gets
      past the expression, because every one of them has thrown an exception,
      returned from the enclosing function, or exited.
      Nothing after a diverged expression is evaluated. An expression for
      which only some executions escape has a [this] value describing the
      rest, and the ones that escaped are recorded in the [state]. *)
  Record value := {
      this : option L.t;
      (* Track whether the value came from a side-effecting
         expression. This effectively blocks most simplifications. *)
      eff  : bool;
    }.

  (** The executions that have escaped to a handler or a function's return:
      the join of the values they threw or returned, and the join of the
      states they did so in. *)
  Record escape := {
      esc_value     : L.t;
      esc_vars      : list (IdMap.t L.t);
      esc_registers : IdMap.t L.t;
    }.

  (** A [try] whose body is being evaluated. Let-bindings are immutable, so a
      handler sees the bindings from when the [try] was entered, whatever was
      in scope at the [throw]. *)
  Record handler := {
      hd_lets   : list (IdMap.t L.t);
      hd_thrown : option escape;
    }.

  (** The local and register fields describe the executions that are still
      running. [returns] has an entry for each enclosing function, and
      [handlers] for each enclosing [try], innermost first. *)
  Record state := {
      local_lets    : list (IdMap.t L.t);
      local_vars    : list (IdMap.t L.t);
      toplevel_lets : IdMap.t L.t;
      registers     : IdMap.t L.t;
      returns       : list (option escape);
      handlers      : list handler;
    }.

  Definition t : Set := value * B.t.

  Definition is_unit (v : value) : bool :=
    option_is L.is_unit (this v) && negb (eff v).

  (* [is_true] / [is_false] don't gate on [eff]: the partial evaluator runs
     side effects eagerly (writes update state in place, prints go straight
     to stdout), so by the time we're inspecting the value all the effects
     have already happened. If the value is concretely a [bool], we can pick
     the matching branch even if the producing expression was effectful. *)
  Definition is_true (v : value) : bool :=
    option_is L.is_true (this v).

  Definition is_false (v : value) : bool :=
    option_is L.is_false (this v).

  Definition diverged (v : value) : bool := is_none (this v).

  Definition bounded_join (o₁ o₂ : option L.t) : option L.t := option_join L.join o₁ o₂.

  Infix "⊔" := bounded_join (no associativity, at level 50).
  Notation "⊥" := None.

  Open Scope bool_scope.

  Definition mk_block (ann : annot Tannot.t) (rs : list t) :=
    match rs with
    | [] => ({| this := Some (L.mk_unit ()); eff := false |}, B.mk_block ann [])
    | r :: _ => (
        {|
          this := this (fst r);
          eff  := List.fold_left orb (List.map (fun r => eff (fst r)) rs) false
        |},
        B.mk_block ann (List.map snd rs)
      )
    end.

  (** The residual of an expression where evaluating the subexpression [r]
      diverged. The subexpressions evaluated before it, [rs], still happen. *)
  Definition mk_diverged (ann : annot Tannot.t) (rs : list t) (r : t) : t :=
    match rs with
    | [] => r
    | _ => mk_block ann (r :: rs)
    end.

  Definition mk_exit (ann : annot Tannot.t) (r : t) :=
    ({| this := ⊥; eff := true |}, B.mk_exit ann (snd r)).

  Definition mk_ite (ann : annot Tannot.t) (ir tr er : t) :=
    ({|
       this := this (fst tr) ⊔ this (fst er);
       eff  := eff (fst ir) || eff (fst tr) || eff (fst er);
     |},
     B.mk_ite ann (snd ir) (snd tr) (snd er)).

  Definition mk_list (ann : annot Tannot.t) (c : list_case) (rs : list t) :=
    let ctor := match c with
      | List => L.mk_list
      | Tuple => L.mk_tuple
      | Vector => L.mk_vector
      | Bitvector => L.mk_bitvector
      end
    in (
      {|
        this := option_map ctor (option_all (List.rev (List.map (fun r => this (fst r)) rs)));
        eff  := List.fold_left orb (List.map (fun r => eff (fst r)) rs) false
      |},
      B.mk_list ann c (List.map snd rs)
    ).

  Definition mk_literal (ann : annot Tannot.t) (l : lit) :=
    ({| this := Some (L.of_lit l); eff := false |}, B.mk_literal ann l).

  Definition build_arm (arm : state * pat Tannot.t * option t * t) : pat Tannot.t * option B.t * B.t :=
    let '(_, pat, guard_opt, body) := arm in
    (pat, option_map snd guard_opt, snd body).

  Definition this_arm (arm : state * pat Tannot.t * option t * t) : option L.t :=
    let '(_, _, _, body) := arm in
    this (fst body).

  Definition eff_arm (arm : state * pat Tannot.t * option t * t) : bool :=
    let '(_, _, guard_opt, body) := arm in
    orb (match guard_opt with ⊥ => false | Some g => eff (fst g) end) (eff (fst body)).

  Definition mk_match (ann : annot Tannot.t)
                      (c : match_case)
                      (head : t) (arms : list (state * pat Tannot.t * option t * t))
                    : t :=
    ({|
       this := List.fold_left (fun acc arm => bounded_join acc (this_arm arm)) arms ⊥;
       eff  := List.fold_left (fun acc arm => orb acc (eff_arm arm)) arms (eff (fst head));
     |},
     B.mk_match ann c (snd head) (List.map build_arm arms)).

  Definition mk_assert (ann : annot Tannot.t) (b : t) (msg : t) :=
    let a := B.mk_assert ann (snd b) (snd msg) in
    ({| this := Some (L.mk_unit ()); eff := true |}, a).

  Definition mk_pair (ann : annot Tannot.t) (c : pair_case) (x : t) (y : t) :=
    let b := B.mk_pair ann c (snd x) (snd y) in
    match c with
    | Vector_append =>
        (* The value isn't tracked, but it does have one *)
        ({| this := Some L.top; eff := eff (fst x) || eff (fst y) |}, b)
    | Cons =>
        let this' :=
          match this (fst x), this (fst y) with
          | Some h, Some t => Some (L.cons h t)
          | _, _ => ⊥
          end
        in
        ({| this := this'; eff := eff (fst x) || eff (fst y) |}, b)
    end.

  Definition mk_ref (ann : annot Tannot.t) (id : Ast.id) :=
    ({| this := Some (L.mk_ref (Aux.unwrap id)); eff := false |}, B.mk_ref ann id).

  Definition mk_return (ann : annot Tannot.t) (r : t) :=
    ({| this := ⊥; eff := true |}, B.mk_return ann (snd r)).

  Definition mk_inline (ann : annot Tannot.t) (r : t) :=
    ({| this := this (fst r); eff := false |}, B.mk_inline ann (snd r)).

  Definition mk_single (ann : annot Tannot.t) (c : single_case) (r : t) :=
    let b := B.mk_single ann c (snd r) in
    match c with
    | Field fld =>
        ({| this := option_map (fun rec => L.lookup_field rec (Aux.unwrap fld)) (this (fst r)); eff := eff (fst r) |}, b)
    | Internal_assume _ => (fst r, b)
    | Internal_return => (fst r, b)
    | Throw => ({| this := ⊥; eff := true |}, b)
    | Typ _ => (fst r, b)
    end.

  Definition mk_var (ann : annot Tannot.t) (zl : zlexp Tannot.t) (rs : list t) (exp : t) (body : t) :=
    (fst body, B.mk_var ann zl (List.map snd rs) (snd exp) (snd body)).

  Definition mk_assign (ann : annot Tannot.t) (zl : zlexp Tannot.t) (rs : list t) (exp : t) := (
      {|
        this := Some (L.mk_unit ());
        eff := true
      |},
      B.mk_assign ann zl (List.map snd rs) (snd exp)
    ).

  (** Collapse a list of evaluated (field, residual) pairs into the list of
      known (field, value) pairs, in order, or [None] if any field's [this]
      value is unknown. *)
  Definition known_fields (rs : list (id * t)) : option (list (Ast.id_aux * L.t)) :=
    option_map (fun fs => List.rev fs)
      (List.fold_left
        (fun acc kv =>
          match acc with
          | None => None
          | Some fs =>
              let '(k, v) := kv in
              match this (fst v) with
              | None => None
              | Some x => Some ((Aux.unwrap k, x) :: fs)
              end
          end)
        rs (Some [])).

  (** Build a record abstract value out of the (reverse) list of evaluated
      (field, residual) pairs. *)
  Definition mk_struct (ann : annot Tannot.t) (sn : struct_name) (rs : list (id * t)) : t :=
    ({|
       this := option_map L.mk_record (known_fields rs);
       eff := List.fold_left orb (List.map (fun kv => eff (fst (snd kv))) rs) false;
     |},
     B.mk_struct ann sn (List.map (fun kv => let '(k, v) := kv in (k, snd v)) rs)).

  (** Build a record update from a base value and a list of field
      (re)assignments. We replace each new (or updated) field in the base if
      it is a known record, and otherwise the result is unknown. *)
  Definition mk_struct_update (ann : annot Tannot.t) (sn : struct_name) (base : t) (rs : list (id * t)) : t :=
    let updated :=
      match this (fst base), known_fields rs with
      | Some b, Some fs =>
          match L.update_record b fs with Some v => Some v | None => Some L.top end
      | _, _ => None
      end in
    ({|
       this := updated;
       eff := List.fold_left orb (List.map (fun kv => eff (fst (snd kv))) rs) (eff (fst base));
     |},
     B.mk_struct_update ann sn (snd base) (List.map (fun kv => let '(k, v) := kv in (k, snd v)) rs)).

  Definition empty : state :=
    {| local_lets := [IdMap.empty L.t];
       local_vars := [IdMap.empty L.t];
       toplevel_lets := IdMap.empty L.t;
       registers := IdMap.empty L.t;
       (* A [return] at the top level gives the value of the expression *)
       returns := [None];
       handlers := [] |}.

  Definition join_frames : list (IdMap.t L.t) → list (IdMap.t L.t) → list (IdMap.t L.t) :=
    zip_with (IdMap.map2 bounded_join).

  Definition join_escape (e₁ e₂ : escape) : escape :=
    {| esc_value := L.join (esc_value e₁) (esc_value e₂);
       esc_vars := join_frames (esc_vars e₁) (esc_vars e₂);
       esc_registers := IdMap.map2 bounded_join (esc_registers e₁) (esc_registers e₂) |}.

  Definition join_handler (h₁ h₂ : handler) : handler :=
    {| hd_lets := hd_lets h₁;
       hd_thrown := option_join join_escape (hd_thrown h₁) (hd_thrown h₂) |}.

  Definition set_escapes (rets : list (option escape)) (hds : list handler) (σ : state) : state :=
    {| local_lets := local_lets σ;
       local_vars := local_vars σ;
       toplevel_lets := toplevel_lets σ;
       registers := registers σ;
       returns := rets;
       handlers := hds |}.

  (** Join the states at the end of two branches. Each is paired with whether
      the branch is live. No execution reaches the end of a branch that
      diverged, so only what escaped from it is kept. *)
  Definition join (b₁ b₂ : state * bool) : state * bool :=
    let '(σ₁, live₁) := b₁ in
    let '(σ₂, live₂) := b₂ in
    let σ :=
      match live₁, live₂ with
      | true, true =>
          {| local_lets := join_frames (local_lets σ₁) (local_lets σ₂);
             local_vars := join_frames (local_vars σ₁) (local_vars σ₂);
             (* Never written during evaluation, so both sides are identical. *)
             toplevel_lets := toplevel_lets σ₁;
             registers := IdMap.map2 bounded_join (registers σ₁) (registers σ₂);
             returns := returns σ₁;
             handlers := handlers σ₁ |}
      | false, true => σ₂
      | _, false => σ₁
      end
    in
    (set_escapes
       (zip_with (option_join join_escape) (returns σ₁) (returns σ₂))
       (zip_with join_handler (handlers σ₁) (handlers σ₂))
       σ,
     live₁ || live₂).

  Definition live (σ : state) (v : value) : state * bool := (σ, negb (diverged v)).

  Definition dead (σ : state) : state * bool := (σ, false).

  (** Record that every running execution returns [v] from the current
      function. *)
  Definition record_return (v : value) (σ : state) : state :=
    match this v, returns σ with
    | Some x, r :: rs =>
        let e := {| esc_value := x; esc_vars := local_vars σ; esc_registers := registers σ |} in
        set_escapes (option_join join_escape r (Some e) :: rs) (handlers σ) σ
    | _, _ => σ
    end.

  (** Record that every running execution throws [v] to the innermost handler.
      The variables of any functions called since the handler was installed go
      out of scope. An exception with no handler ends the program. *)
  Definition record_throw (v : value) (σ : state) : state :=
    match this v, handlers σ with
    | Some x, h :: hs =>
        let depth := (length (local_vars σ) - length (hd_lets h))%nat in
        let e := {| esc_value := x; esc_vars := List.skipn depth (local_vars σ); esc_registers := registers σ |} in
        let h' := {| hd_lets := hd_lets h; hd_thrown := option_join join_escape (hd_thrown h) (Some e) |} in
        set_escapes (returns σ) (h' :: hs) σ
    | _, _ => σ
    end.

  Definition enter_try (σ : state) : state :=
    set_escapes (returns σ) ({| hd_lets := local_lets σ; hd_thrown := None |} :: handlers σ) σ.

  (** Remove the innermost handler, giving the state for when the body of the
      [try] completed, together with the exception and state to run the
      handlers with if anything was thrown. *)
  Definition leave_try (σ : state) : state * option (L.t * state) :=
    match handlers σ with
    | [] => (σ, None)
    | h :: hs =>
        (set_escapes (returns σ) hs σ,
         option_map
           (fun e =>
              (esc_value e,
               {| local_lets := hd_lets h;
                  local_vars := esc_vars e;
                  toplevel_lets := toplevel_lets σ;
                  registers := esc_registers e;
                  returns := returns σ;
                  handlers := hs |}))
           (hd_thrown h))
    end.

  Definition from_semilattice (v : L.t) : value := {| this := Some v; eff := false |}.

  Definition pattern_match (l : Ast.l) (pat : pat Tannot.t) (head_exp : t)
                         : Ast.loc + PatternMatch.match_result L.t :=
    match this (fst head_exp) with
    | ⊥ => inl l
    | Some v => inr (Matching.pattern_match pat v)
    end.

  (** The state after a match: the join of the states at the end of each arm.
      [σ] is the state for executions which none of the arms matched. For a
      [try] these throw the exception again, and otherwise it is an error for
      there to be any, so nothing continues from [σ] itself. *)
  Definition end_match (σ : state) (arms : list (state * pat Tannot.t * option t * t)) : state :=
    fst (List.fold_left (fun acc '(σ, _, _, body) => join acc (live σ (fst body))) arms (dead σ)).

  (** Enter a function body. The callee gets fresh binding and mutable frames,
      so its variables shadow (rather than clobber) any caller variables with
      the same names, and somewhere to record its returns. *)
  Definition push_scope (σ : state) : state :=
    {| local_lets := IdMap.empty L.t :: local_lets σ;
       local_vars := IdMap.empty L.t :: local_vars σ;
       toplevel_lets := toplevel_lets σ;
       registers := registers σ;
       returns := None :: returns σ;
       handlers := handlers σ |}.

  (** Pop the callee's frames, discarding its variables. The bottom frames are never popped, so an unbalanced pop is
      a no-op rather than leaving future writes with no frame to land in. *)
  Definition pop_scope (σ : state) : state :=
    match local_lets σ, local_vars σ with
    | _ :: ((_ :: _) as lets'), _ :: ((_ :: _) as vars') =>
        {| local_lets := lets';
           local_vars := vars';
           toplevel_lets := toplevel_lets σ;
           registers := registers σ;
           returns := returns σ;
           handlers := handlers σ |}
    | _, _ => σ
    end.

  (** Leave a function whose body has been evaluated to [v], joining in the
      executions which returned early. *)
  Definition leave_function (σ : state) (v : value) : state * value :=
    match returns σ with
    | [] => (σ, v)
    | r :: rs =>
        let σ := pop_scope (set_escapes rs (handlers σ) σ) in
        match r with
        | None => (σ, v)
        | Some e =>
            (* The callee can't have changed the variables of its caller *)
            let σ_ret := {| local_lets := local_lets σ;
                            local_vars := local_vars σ;
                            toplevel_lets := toplevel_lets σ;
                            registers := esc_registers e;
                            returns := returns σ;
                            handlers := handlers σ |} in
            (fst (join (live σ v) (σ_ret, true)),
             {| this := this v ⊔ Some (esc_value e); eff := eff v |})
        end
    end.

  Definition lookup_local_let (σ : state) (id : Ast.id) : option L.t :=
    match local_lets σ with
    | [] => None
    | top :: _ => IdMap.find id top
    end.

  Definition lookup_local_var (σ : state) (id : Ast.id) : option L.t :=
    match local_vars σ with
    | [] => None
    | top :: _ => IdMap.find id top
    end.

  Definition lookup (l : Ast.loc) (σ : state) (id : Ast.id) : Ast.loc + L.t :=
    match lookup_local_let σ id with
    | Some v => inr v
    | ⊥ =>
        match lookup_local_var σ id with
        | Some v => inr v
        | ⊥ =>
            match IdMap.find id (toplevel_lets σ) with
            | Some v => inr v
            | ⊥ =>
                match IdMap.find id (registers σ) with
                | Some v => inr v
                | ⊥ => inl l
                end
            end
        end
    end.

  (** Add a match arm's pattern bindings [β] to the innermost binding frame,
      returning the values they shadow ([None] when the id was previously
      unbound) so [restore_arm] can undo the update when the arm exits. *)
  Definition bind_arm (β : IdMap.t L.t) (σ : state) : IdMap.t (option L.t) * state :=
    match local_lets σ with
    | [] => (IdMap.map (fun _ => None) β, σ)
    | top :: rest =>
        let shadow := IdMap.mapi (fun id _ => IdMap.find id top) β in
        let top' := IdMap.fold (fun id v m => IdMap.add id v m) β top in
        (shadow, {| local_lets := top' :: rest;
                    local_vars := local_vars σ;
                    toplevel_lets := toplevel_lets σ;
                    registers := registers σ;
                    returns := returns σ;
                    handlers := handlers σ |})
    end.

  (** Restore the variables shadowed by a match arm's pattern bindings as
      the arm exits, removing any that were previously unbound. *)
  Definition restore_arm (shadow : IdMap.t (option L.t)) (σ : state) : state :=
    match local_lets σ with
    | [] => σ
    | top :: rest =>
        let top' :=
          IdMap.fold
            (fun id old m => match old with Some v => IdMap.add id v m | None => IdMap.remove id m end)
            shadow top
        in
        {| local_lets := top' :: rest;
           local_vars := local_vars σ;
           toplevel_lets := toplevel_lets σ;
           registers := registers σ;
           returns := returns σ;
           handlers := handlers σ |}
    end.

  (** Lookup an identifier in [σ], otherwise return [⊤]. *)
  Definition state_lookup (σ : state) (id : Ast.id) : L.t :=
    match lookup ext_unknown_loc σ id with
    | inl _ => L.top
    | inr v => v
    end.

  Definition set_registers (regs : IdMap.t L.t) (σ : state) : state :=
    {| local_lets := local_lets σ;
       local_vars := local_vars σ;
       toplevel_lets := toplevel_lets σ;
       registers := regs;
       returns := returns σ;
       handlers := handlers σ |}.

  Definition assign_id (id : Ast.id) (new_v : L.t) (σ : state) : state :=
    match local_vars σ with
    | [] => set_registers (IdMap.add id new_v (registers σ)) σ
    | top :: stack =>
        if IdMap.mem id (registers σ) then
          set_registers (IdMap.add id new_v (registers σ)) σ
        else
          {| local_lets := local_lets σ;
             local_vars := IdMap.add id new_v top :: stack;
             toplevel_lets := toplevel_lets σ;
             registers := registers σ;
             returns := returns σ;
             handlers := handlers σ |}
    end.

  (** The abstract value each evaluated sub-expression contributed, in
      evaluation order ([⊤] when unknown). [zlexp_to_destructure] consumes
      these for deref targets and vector indices / range bounds. *)
  Definition subexp_values (rs : list t) : list L.t :=
    List.map (fun r => match this (fst r) with Some v => v | None => L.top end) rs.

  (** Write a single (place, value) update into [σ]: resolve the place's
      root variable, rebuild the root's value with the sub-value at the
      place replaced, and store it back. A place with no known root is a
      dereference of an unknown register reference, which could have written
      to any register. *)
  Definition assign_place (σ : state) (pv : place L.t * L.t) : state :=
    let '(p, x) := pv in
    match L.place_root p with
    | Some id => assign_id id (L.update_place p x (state_lookup σ id)) σ
    | None => set_registers (IdMap.map (fun _ => L.top) (registers σ)) σ
    end.

  (** Handle [var x = e; ...], [x = e], [x.f = e] (incl. nested), [*p = e]
      (when [p] resolves to a known ref), [v[i] = e] / [v[hi..lo] = e] with
      concrete bounds, tuple targets [(x, (y, z), ...) = e], and bitvector
      concatenation targets [(a @ b) = e]. The l-expression is collapsed
      into a [destructure] tree of places, the right-hand side value is
      split across those places by the domain, and each resulting (place,
      value) pair is written back. Whatever can't be pinned down becomes
      unknown. *)
  Definition assign (zl : zlexp Tannot.t) (rs : list t) (exp : t) (σ : state) : state :=
    let v := match this (fst exp) with Some v => v | None => L.top end in
    match Destructure.zlexp_to_destructure (subexp_values rs) zl with
    | (Some d, _) => List.fold_left assign_place (L.destructure_assignment d v) σ
    | (None, _) => σ
    end.
End Residual.

Module Make (Tannot : TypeAnnot.S) (B : BUILDER Tannot) (L : SAIL_VALUE).
  Module R := Residual Tannot B L.

  Inductive function_return : Type :=
  | Return_inlined : list (pat Tannot.t * option (exp Tannot.t) * exp Tannot.t) → function_return
  | Return_value : R.value → function_return.

  (** The partial evaluator monad. Variable state is tracked in
      [R.state] rather than via [Read_var] and [Write_var], so the type
      of places is empty. *)
  Definition M (A : Type) : Type := Monad.t R.value function_return Empty_set A.

  Definition t := zexp (IdMap.t (option L.t)) R.t R.state Tannot.t.

  Definition down (ctx : t)
                  (σ : R.state)
                  (focus : exp Tannot.t)
                : M (t * R.state * (exp Tannot.t + R.t)) :=
    let 'E_aux aux annot := focus in
    let wrap aux exp := pure (Z_aux aux annot, σ, inl exp) in
    match aux with
    | E_id i =>
        match Tannot.get_id_type (snd annot) i with
        | TypeAnnot.Types.Enum_member =>
            pure (ctx, σ, inr (R.from_semilattice (L.mk_member (IdUtil.Aux.unwrap i)), B.mk_id annot i))
        | _ =>
            v ← Monad.lift_sum (R.lookup (fst annot) σ i);
            pure (ctx, σ, inr (R.from_semilattice v, B.mk_id annot i))
        end
    | E_lit lit => pure (ctx, σ, inr (R.mk_literal annot lit))
    | E_if i t e => wrap (Z_if_cond ctx t e) i
    | E_match head arms => wrap (Z_match_head ctx Match [] (Some (List.map unwrap_arm arms))) head
    | E_try head arms => pure (Z_aux (Z_try ctx (List.map unwrap_arm arms)) annot, R.enter_try σ, inl head)
    | E_let pat exp body => wrap (Z_match_head ctx Letbind [] (Some [(pat, None, body)])) exp
    | E_internal_plet pat exp body => wrap (Z_match_head ctx Internal_plet [] (Some [(pat, None, body)])) exp
    | E_app f xs =>
        match xs with
        | x :: xs => wrap (Z_app ctx f [] xs) x
        | [] =>
            ret ← Monad.Call f [] pure;
            match ret with
            | Return_value r => pure (ctx, σ, inr (r, B.mk_app annot f []))
            | Return_inlined arms =>
                pure (
                  Z_aux (Z_match_head (Z_aux (Z_inline ctx) annot) Match [] (Some arms)) annot,
                  R.push_scope σ, inr (R.from_semilattice (L.mk_unit ()),
                  B.mk_literal annot (L_aux L_unit (fst annot)))
                )
            end
        end
    | E_typ t exp => wrap (Z_single ctx (Typ t)) exp
    | E_tuple exps =>
        match exps with
        | [] => pure (ctx, σ, inr (R.mk_list annot Tuple []))
        | exp :: exps => wrap (Z_list ctx Tuple [] exps) exp
        end
    | E_vector exps =>
        match exps with
        | [] => pure (ctx, σ, inr (R.mk_list annot Vector []))
        | exp :: exps =>
            if Tannot.is_bitvector (snd annot) then
              wrap (Z_list ctx Bitvector [] exps) exp
            else
              wrap (Z_list ctx Vector [] exps) exp
        end
    | E_list exps =>
        match exps with
        | [] => pure (ctx, σ, inr (R.mk_list annot List []))
        | exp :: exps => wrap (Z_list ctx List [] exps) exp
        end
    | E_vector_append l r => wrap (Z_pair_1 ctx Vector_append r) l
    | E_cons h t => wrap (Z_pair_1 ctx Cons t) h
    | E_assert exp msg => wrap (Z_assert ctx msg) exp
    | E_field exp fld => wrap (Z_single ctx (Field fld)) exp
    | E_return exp => wrap (Z_return ctx) exp
    | E_exit exp => wrap (Z_exit ctx) exp
    | E_ref id => pure (ctx, σ, inr (R.mk_ref annot id))
    | E_throw exp => wrap (Z_single ctx Throw) exp
    | E_config key =>
        v ← Monad.Get_config (fst annot) key (Tannot.get_type (snd annot)) pure;
        pure (ctx, σ, inr (v, B.mk_config annot key))
    | E_block exps =>
        match exps with
        | [] => pure (ctx, σ, inr (R.mk_block annot []))
        | exp :: exps => wrap (Z_block ctx [] exps) exp
        end
    | E_internal_assume constr exp => wrap (Z_single ctx (Internal_assume constr)) exp
    | E_internal_return exp => wrap (Z_single ctx Internal_return) exp
    | E_undef =>
        u ← Monad.Get_undefined (fst annot) (Tannot.get_type (snd annot)) pure;
        pure (ctx, σ, inr (u, B.mk_undef annot))
    | E_assign l exp =>
        let subexps := lexp_subexps l in
        match subexps with
        | []      => wrap (Z_assign_right ctx (lexp_to_z l) []) exp
        | x :: xs => wrap (Z_assign_left ctx (lexp_to_z l) [] xs exp) x
        end
    | E_var l exp body =>
        let subexps := lexp_subexps l in
        match subexps with
        | []      => wrap (Z_var_right ctx (lexp_to_z l) [] body) exp
        | x :: xs => wrap (Z_var_left ctx (lexp_to_z l) [] xs exp body) x
        end

    | E_struct sn fes =>
        match fes with
        | [] => pure (ctx, σ, inr (R.mk_struct annot sn []))
        | FE_aux (FE_fexp f e) _ :: rest => wrap (Z_struct ctx sn [] f rest) e
        end

    | E_struct_update base fes => wrap (Z_struct_update_base ctx SN_anon fes) base

    | E_for _ _ _ _ _ _ | E_loop _ _ _ _ => Monad.Runtime_type_error (fst annot)

    | E_sizeof _ | E_constraint _ | E_internal_value _ => Monad.Runtime_type_error (fst annot)
    end.

  (** The enclosing context, and the already evaluated subexpressions (most
      recent first), for the contexts where nothing more happens once the
      focus has diverged. [None] for those which can contain other branches, or
      are the boundary of a function or [try]. *)
  Definition abandon (aux : zexp_aux (IdMap.t (option L.t)) R.t R.state Tannot.t) : option (t * list R.t) :=
    match aux with
    | Z_single parent _
    | Z_return parent
    | Z_exit parent
    | Z_assert parent _
    | Z_pair_1 parent _ _
    | Z_if_cond parent _ _
    | Z_match_head parent _ _ _
    | Z_struct_update_base parent _ _ => Some (parent, [])
    | Z_assert_message parent r
    | Z_pair_2 parent _ r => Some (parent, [r])
    | Z_list parent _ rs _
    | Z_app parent _ rs _
    | Z_block parent rs _
    | Z_assign_left parent _ rs _ _
    | Z_var_left parent _ rs _ _ _ => Some (parent, rs)
    | Z_assign_right parent _ rs
    | Z_var_right parent _ rs _ => Some (parent, List.rev rs)
    | Z_struct parent _ rs _ _ => Some (parent, List.map snd rs)
    | Z_struct_update parent _ base rs _ _ => Some (parent, List.map snd rs ++ [base])
    | Z_inline _
    | Z_try _ _
    | Z_try_handlers _ _
    | Z_if_then _ _ _
    | Z_if_else _ _ _
    | Z_match_arms_guard _ _ _ _ _ _ _ _ _
    | Z_match_arms_body _ _ _ _ _ _ _ _
    | Z_var_body _ _ _ _ => None
    end.

  Definition next (aux : zexp_aux (IdMap.t (option L.t)) R.t R.state Tannot.t)
                  (annot : annot Tannot.t)
                  (σ : R.state)
                  (focus : R.t)
                : M (t * R.state * (exp Tannot.t + R.t)) :=
    match aux with
    | Z_if_cond parent t e =>
        if R.is_true (fst focus) then
          pure (Z_aux (Z_block parent [focus] []) annot, σ, inl t)
        else if R.is_false (fst focus) then
          pure (Z_aux (Z_block parent [focus] []) annot, σ, inl e)
        else
          pure (Z_aux (Z_if_then parent (σ, focus) e) annot, σ, inl t)
    | Z_if_then parent (σ_i, i) e =>
        pure (Z_aux (Z_if_else parent i (σ, focus)) annot, σ_i, inl e)
    | Z_if_else parent i (σ_t, t) =>
        pure (parent, fst (R.join (R.live σ_t (fst t)) (R.live σ (fst focus))), inr (R.mk_ite annot i t focus))

    | Z_single parent γ =>
        let σ' := match γ with Throw => R.record_throw (fst focus) σ | _ => σ end in
        pure (parent, σ', inr (R.mk_single annot γ focus))

    | Z_return parent =>
        pure (parent, R.record_return (fst focus) σ, inr (R.mk_return annot focus))

    | Z_inline parent =>
        let '(σ', v) := R.leave_function σ (fst focus) in
        pure (parent, σ', inr (R.mk_inline annot (v, snd focus)))

    | Z_try parent arms =>
        let '(σ', thrown) := R.leave_try σ in
        match thrown with
        | None => pure (parent, σ', inr focus)
        | Some (v, σ_h) =>
            pure (Z_aux (Z_match_head (Z_aux (Z_try_handlers parent (σ', focus)) annot) Try [] (Some arms)) annot,
                  σ_h,
                  inr ({| R.this := Some v; R.eff := R.eff (fst focus) |}, snd focus))
        end

    | Z_try_handlers parent (σ_b, body) =>
        pure (parent,
              fst (R.join (R.live σ_b (fst body)) (R.live σ (fst focus))),
              inr ({| R.this := R.bounded_join (R.this (fst body)) (R.this (fst focus));
                      R.eff := orb (R.eff (fst body)) (R.eff (fst focus)) |}, snd focus))

    | Z_exit parent =>
        pure (parent, σ, inr (R.mk_exit annot focus))

    | Z_assert parent msg =>
        if R.is_true (fst focus) then
          pure (parent, σ, inr (R.mk_literal annot (L_aux L_unit (fst annot))))
        else
          pure (Z_aux (Z_assert_message parent focus) annot, σ, inl msg)
    | Z_assert_message parent b =>
        pure (parent, σ, inr (R.mk_assert annot b focus))

    | Z_pair_1 parent γ y =>
        pure (Z_aux (Z_pair_2 parent γ focus) annot, σ, inl y)
    | Z_pair_2 parent γ x =>
        pure (parent, σ, inr (R.mk_pair annot γ x focus))

    | Z_list parent γ evaluated unevaluated =>
        match unevaluated with
        | []      => pure (parent, σ, inr (R.mk_list annot γ (focus :: evaluated)))
        | u :: us => pure (Z_aux (Z_list parent γ (focus :: evaluated) us) annot, σ, inl u)
        end

    | Z_block parent evaluated unevaluated =>
        match unevaluated with
        | []      => pure (parent, σ, inr (R.mk_block annot (focus :: evaluated)))
        | u :: us =>
            if R.is_unit (fst focus) then
              pure (Z_aux (Z_block parent evaluated us) annot, σ, inl u)
            else
              pure (Z_aux (Z_block parent (focus :: evaluated) us) annot, σ, inl u)
        end

    | Z_app parent f evaluated unevaluated =>
        match f, evaluated, unevaluated with
        (* [and_bool(a, b)] and [or_bool(a, b)] are short-circuit operators
           in Sail. Once [a] has been evaluated we hand control off to the
           [Z_if_then] machinery, which both folds statically-known cases
           (avoiding evaluating [b] when [a] determines the result) and, in
           the dynamic case, produces an [if-then-else] residual instead of
           an [and_bool]/[or_bool] call:
             [a & b]  ≡  if a then b    else false
             [a | b]  ≡  if a then true else b      *)
        | Ast.Id_aux Ast.And_bool _, [], b :: nil =>
            let false_lit : exp Tannot.t :=
              E_aux (E_lit (L_aux L_false Ast.ext_unknown_loc)) annot in
            if R.is_true (fst focus) then
              pure (parent, σ, inl b)
            else if R.is_false (fst focus) then
              pure (parent, σ, inr focus)
            else
              pure (Z_aux (Z_if_then parent (σ, focus) false_lit) annot, σ, inl b)
        | Ast.Id_aux Ast.Or_bool _, [], b :: nil =>
            let true_lit : exp Tannot.t :=
              E_aux (E_lit (L_aux L_true Ast.ext_unknown_loc)) annot in
            if R.is_true (fst focus) then
              pure (parent, σ, inr focus)
            else if R.is_false (fst focus) then
              pure (parent, σ, inl b)
            else
              pure (Z_aux (Z_if_then parent (σ, focus) b) annot, σ, inl true_lit)
        | _, _, [] =>
            ret ← Monad.Call f (List.rev (List.map fst (focus :: evaluated))) pure;
            match ret with
            | Return_value r =>
                pure (parent, σ, inr (r, B.mk_app annot f (List.rev (List.map snd (focus :: evaluated)))))
            | Return_inlined arms =>
                match evaluated with
                | [] =>
                    pure (Z_aux (Z_match_head (Z_aux (Z_inline parent) annot) Match [] (Some arms)) annot, R.push_scope σ, inr focus)
                | _ =>
                    pure (Z_aux (Z_match_head (Z_aux (Z_inline parent) annot) Match [] (Some arms)) annot, R.push_scope σ, inr (R.mk_list annot Tuple (focus :: evaluated)))
                end
            end
        | _, _, u :: us => pure (Z_aux (Z_app parent f (focus :: evaluated) us) annot, σ, inl u)
        end

    | Z_match_head parent γ evaluated unevaluated =>
        match unevaluated with
        (* This None if we know for sure that one of the arms must have matched. *)
        | None    => pure (parent, R.end_match σ evaluated, inr (R.mk_match annot γ focus evaluated))
        (* We've evaluated all the arms, but it's possible we've fallen off the end of the match. *)
        | Some [] =>
            let σ' := match γ with Try => R.record_throw (fst focus) σ | _ => σ end in
            pure (parent, R.end_match σ' evaluated, inr (R.mk_match annot γ focus evaluated))
        (* Start evaluating the next possible arm, by binding it's pattern. *)
        | Some ((pat, guard, body) :: arms) =>
            mr ← Monad.lift_sum (R.pattern_match (fst annot) pat focus);
            match mr with
            | PatternMatch.Unmatched =>
                pure (Z_aux (Z_match_head parent γ evaluated (Some arms)) annot, σ, inr focus)
            | PatternMatch.Matched β =>
                let '(shadow, σ') := R.bind_arm (IdMap.map L.complete β) σ in
                match guard with
                | None =>
                    pure (Z_aux (Z_match_arms_body parent γ shadow (σ, focus) evaluated pat None None) annot, σ', inl body)
                | Some g =>
                    (* Even though the pattern is a guaranteed match, the
                       guard can still fail at runtime, so we keep the
                       remaining arms as fall-back. The [true] flag
                       ([guaranteed_match]) tells the guard handler to drop
                       them iff the guard evaluates to [true]. *)
                    pure (Z_aux (Z_match_arms_guard parent γ shadow (σ, focus) evaluated pat true body (Some arms)) annot, σ', inl g)
                end
            | PatternMatch.MaybeMatched β =>
                let '(shadow, σ') := R.bind_arm (IdMap.map L.complete β) σ in
                match guard with
                | None =>
                    pure (Z_aux (Z_match_arms_body parent γ shadow (σ, focus) evaluated pat None (Some arms)) annot, σ', inl body)
                | Some g =>
                    pure (Z_aux (Z_match_arms_guard parent γ shadow (σ, focus) evaluated pat false body (Some arms)) annot, σ', inl g)
                end
            end
        end
    | Z_match_arms_guard parent γ shadow (σ_h, h) evaluated pat guaranteed_match body unevaluated =>
        if R.diverged (fst focus) then
          (* The guard never produces a value, so the arm behaves as if the
             guard were its body. *)
          let unevaluated' := if guaranteed_match then None else unevaluated in
          pure (Z_aux (Z_match_head parent γ ((R.restore_arm shadow σ, pat, None, focus) :: evaluated) unevaluated') annot, σ_h, inr h)
        else if R.is_true (fst focus) then
          (* If the pattern before the guard was a guaranteed match, and the guard is always true, we can
             discard the rest of the unevaluated arms. *)
          let unevaluated' := if guaranteed_match then None else unevaluated in
          pure (Z_aux (Z_match_arms_body parent γ shadow (σ_h, h) evaluated pat None unevaluated') annot, σ, inl body)
        else if R.is_false (fst focus) then
          (* [σ_h] was saved before the arm's bindings were added, so
             resuming from it needs no restore. *)
          pure (Z_aux (Z_match_head parent γ evaluated unevaluated) annot, σ_h, inr h)
        else
          pure (Z_aux (Z_match_arms_body parent γ shadow (σ_h, h) evaluated pat (Some focus) unevaluated) annot, σ, inl body)
    | Z_match_arms_body parent γ shadow (σ_h, h) evaluated pat guard unevaluated =>
        (* Restore the arm's shadowed bindings in the state we record for
           [end_match]'s join; evaluation of any remaining arms resumes from
           the pre-arm state [σ_h]. *)
        pure (Z_aux (Z_match_head parent γ ((R.restore_arm shadow σ, pat, guard, focus) :: evaluated) unevaluated) annot, σ_h, inr h)

    | Z_assign_left parent l evaluated unevaluated exp =>
        match unevaluated with
        | [] => pure (Z_aux (Z_assign_right parent l (List.rev (focus :: evaluated))) annot, σ, inl exp)
        | u :: us => pure (Z_aux (Z_assign_left parent l (focus :: evaluated) us exp) annot, σ, inl u)
        end
    | Z_assign_right parent l evaluated =>
        pure (parent, R.assign l evaluated focus σ, inr (R.mk_assign annot l evaluated focus))

    | Z_var_left parent l evaluated unevaluated exp body =>
        match unevaluated with
        | [] => pure (Z_aux (Z_var_right parent l (List.rev (focus :: evaluated)) body) annot, σ, inl exp)
        | u :: us => pure (Z_aux (Z_var_left parent l (focus :: evaluated) us exp body) annot, σ, inl u)
        end
    | Z_var_right parent l evaluated body =>
        pure (Z_aux (Z_var_body parent l evaluated focus) annot, R.assign l evaluated focus σ, inl body)
    | Z_var_body parent l evaluated v =>
        pure (parent, σ, inr (R.mk_var annot l evaluated v focus))

    | Z_struct parent sn evaluated cur unevaluated =>
        let evaluated' := (cur, focus) :: evaluated in
        match unevaluated with
        | [] => pure (parent, σ, inr (R.mk_struct annot sn evaluated'))
        | FE_aux (FE_fexp f e) _ :: rest =>
            pure (Z_aux (Z_struct parent sn evaluated' f rest) annot, σ, inl e)
        end

    | Z_struct_update_base parent sn fes =>
        match fes with
        | [] => pure (parent, σ, inr (R.mk_struct_update annot sn focus []))
        | FE_aux (FE_fexp f e) _ :: rest =>
            pure (Z_aux (Z_struct_update parent sn focus [] f rest) annot, σ, inl e)
        end

    | Z_struct_update parent sn base evaluated cur unevaluated =>
        let evaluated' := (cur, focus) :: evaluated in
        match unevaluated with
        | [] => pure (parent, σ, inr (R.mk_struct_update annot sn base evaluated'))
        | FE_aux (FE_fexp f e) _ :: rest =>
            pure (Z_aux (Z_struct_update parent sn base evaluated' f rest) annot, σ, inl e)
        end
    end.

  Definition step (ctx : t)
                  (σ : R.state)
                  (focus : exp Tannot.t + R.t)
                : M (t * R.state * (exp Tannot.t + R.t)) :=
    match focus with
    | inl exp => down ctx σ exp
    | inr v  =>
        match ctx with
        | Z_top => pure (Z_top, σ, inr v)
        | Z_aux aux annot =>
            match (if R.diverged (fst v) then abandon aux else None) with
            | Some (parent, evaluated) => pure (parent, σ, inr (R.mk_diverged annot evaluated v))
            | None => next aux annot σ v
            end
        end
    end.
End Make.
