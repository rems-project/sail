[@@@warning "-a"]
open Assignment
open Ast
open Datatypes
open IdUtil
open Lattice
open List0
open ListDef
open Monad
open Nat0
open OptionUtil
open PatternMatch
open TypeAnnot
open Base

type single_case =
| Field of id
| Internal_assume of n_constraint
| Internal_return
| Throw
| Typ of typ

type pair_case =
| Vector_append
| Cons

type list_case =
| List
| Tuple
| Vector
| Bitvector

type match_case =
| Match
| Letbind
| Try
| Internal_plet

type ('v, 'r, 's, 'a) zexp_aux =
| Z_single of ('v, 'r, 's, 'a) zexp * single_case
| Z_return of ('v, 'r, 's, 'a) zexp
| Z_inline of ('v, 'r, 's, 'a) zexp
| Z_try of ('v, 'r, 's, 'a) zexp * (('a pat * 'a exp option) * 'a exp) list
| Z_try_handlers of ('v, 'r, 's, 'a) zexp * ('s * 'r)
| Z_exit of ('v, 'r, 's, 'a) zexp
| Z_assert of ('v, 'r, 's, 'a) zexp * 'a exp
| Z_assert_message of ('v, 'r, 's, 'a) zexp * 'r
| Z_pair_1 of ('v, 'r, 's, 'a) zexp * pair_case * 'a exp
| Z_pair_2 of ('v, 'r, 's, 'a) zexp * pair_case * 'r
| Z_list of ('v, 'r, 's, 'a) zexp * list_case * 'r list * 'a exp list
| Z_app of ('v, 'r, 's, 'a) zexp * id * 'r list * 'a exp list
| Z_block of ('v, 'r, 's, 'a) zexp * 'r list * 'a exp list
| Z_if_cond of ('v, 'r, 's, 'a) zexp * 'a exp * 'a exp
| Z_if_then of ('v, 'r, 's, 'a) zexp * ('s * 'r) * 'a exp
| Z_if_else of ('v, 'r, 's, 'a) zexp * 'r * ('s * 'r)
| Z_match_head of ('v, 'r, 's, 'a) zexp * match_case
   * ((('s * 'a pat) * 'r option) * 'r) list
   * (('a pat * 'a exp option) * 'a exp) list option
| Z_match_arms_guard of ('v, 'r, 's, 'a) zexp * match_case * 'v * ('s * 'r)
   * ((('s * 'a pat) * 'r option) * 'r) list * 'a pat * bool * 'a exp
   * (('a pat * 'a exp option) * 'a exp) list option
| Z_match_arms_body of ('v, 'r, 's, 'a) zexp * match_case * 'v * ('s * 'r)
   * ((('s * 'a pat) * 'r option) * 'r) list * 'a pat * 'r option
   * (('a pat * 'a exp option) * 'a exp) list option
| Z_assign_left of ('v, 'r, 's, 'a) zexp * 'a zlexp * 'r list * 'a exp list
   * 'a exp
| Z_assign_right of ('v, 'r, 's, 'a) zexp * 'a zlexp * 'r list
| Z_var_left of ('v, 'r, 's, 'a) zexp * 'a zlexp * 'r list * 'a exp list
   * 'a exp * 'a exp
| Z_var_right of ('v, 'r, 's, 'a) zexp * 'a zlexp * 'r list * 'a exp
| Z_var_body of ('v, 'r, 's, 'a) zexp * 'a zlexp * 'r list * 'r
| Z_struct of ('v, 'r, 's, 'a) zexp * struct_name * (id * 'r) list * 
   id * 'a fexp list
| Z_struct_update_base of ('v, 'r, 's, 'a) zexp * struct_name * 'a fexp list
| Z_struct_update of ('v, 'r, 's, 'a) zexp * struct_name * 'r
   * (id * 'r) list * id * 'a fexp list
and ('v, 'r, 's, 'a) zexp =
| Z_aux of ('v, 'r, 's, 'a) zexp_aux * 'a annot
| Z_top

(** val unwrap_arm : 'a1 pexp -> ('a1 pat * 'a1 exp option) * 'a1 exp **)

let unwrap_arm = function
| Pat_aux (p, _) ->
  (match p with
   | Pat_exp (pat0, body) -> ((pat0, None), body)
   | Pat_when (pat0, guard, body) -> ((pat0, (Some guard)), body))

module ExpBuilder =
 functor (Tannot:S) ->
 struct
  type t = Tannot.t exp

  (** val mk_app : Tannot.t annot -> id -> t list -> Tannot.t exp **)

  let mk_app ann f xs =
    E_aux ((E_app (f, xs)), ann)

  (** val mk_config : Tannot.t annot -> string list -> Tannot.t exp **)

  let mk_config ann key =
    E_aux ((E_config key), ann)

  (** val mk_id : Tannot.t annot -> id -> Tannot.t exp **)

  let mk_id ann id0 =
    E_aux ((E_id id0), ann)

  (** val mk_block : Tannot.t annot -> t list -> Tannot.t exp **)

  let mk_block ann exps =
    E_aux ((E_block (rev exps)), ann)

  (** val mk_exit : Tannot.t annot -> t -> Tannot.t exp **)

  let mk_exit ann x =
    E_aux ((E_exit x), ann)

  (** val mk_ite : Tannot.t annot -> t -> t -> t -> Tannot.t exp **)

  let mk_ite ann iexp texp eexp =
    E_aux ((E_if (iexp, texp, eexp)), ann)

  (** val mk_list : Tannot.t annot -> list_case -> t list -> Tannot.t exp **)

  let mk_list ann c xs =
    match c with
    | List -> E_aux ((E_list (rev xs)), ann)
    | Tuple -> E_aux ((E_tuple (rev xs)), ann)
    | _ -> E_aux ((E_vector (rev xs)), ann)

  (** val mk_literal : Tannot.t annot -> lit -> Tannot.t exp **)

  let mk_literal ann l0 =
    E_aux ((E_lit l0), ann)

  (** val mk_pexp :
      Tannot.t annot -> ((Tannot.t pat * t option) * t) -> Tannot.t pexp **)

  let mk_pexp ann = function
  | (p, body) ->
    let (pat0, guard_opt) = p in
    (match guard_opt with
     | Some g -> Pat_aux ((Pat_when (pat0, g, body)), ann)
     | None -> Pat_aux ((Pat_exp (pat0, body)), ann))

  (** val mk_match :
      Tannot.t annot -> match_case -> t -> ((Tannot.t pat * t option) * t)
      list -> Tannot.t exp **)

  let mk_match ann c head_exp arms =
    match c with
    | Try -> E_aux ((E_try (head_exp, (map (mk_pexp ann) arms))), ann)
    | Internal_plet ->
      (match arms with
       | [] -> E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann)
       | p :: l0 ->
         let (p0, body) = p in
         let (pat0, o) = p0 in
         (match o with
          | Some _ ->
            E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann)
          | None ->
            (match l0 with
             | [] -> E_aux ((E_internal_plet (pat0, head_exp, body)), ann)
             | _ :: _ ->
               E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann))))
    | _ ->
      (match arms with
       | [] -> E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann)
       | p :: l0 ->
         let (p0, body) = p in
         let (pat0, o) = p0 in
         (match o with
          | Some _ ->
            E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann)
          | None ->
            (match l0 with
             | [] -> E_aux ((E_let (pat0, head_exp, body)), ann)
             | _ :: _ ->
               E_aux ((E_match (head_exp, (map (mk_pexp ann) arms))), ann))))

  (** val mk_assert : Tannot.t annot -> t -> t -> Tannot.t exp **)

  let mk_assert ann b msg =
    E_aux ((E_assert (b, msg)), ann)

  (** val mk_pair : Tannot.t annot -> pair_case -> t -> t -> Tannot.t exp **)

  let mk_pair ann c x y =
    match c with
    | Vector_append -> E_aux ((E_vector_append (x, y)), ann)
    | Cons -> E_aux ((E_cons (x, y)), ann)

  (** val mk_ref : Tannot.t annot -> id -> Tannot.t exp **)

  let mk_ref ann reg =
    E_aux ((E_ref reg), ann)

  (** val mk_return : Tannot.t annot -> t -> Tannot.t exp **)

  let mk_return ann x =
    E_aux ((E_return x), ann)

  (** val mk_inline : Tannot.t annot -> t -> Tannot.t exp **)

  let mk_inline ann x =
    let (loc, tannot) = ann in
    E_aux ((E_block (x :: [])), (loc, (Tannot.annotate loc "inline" tannot)))

  (** val mk_single : Tannot.t annot -> single_case -> t -> Tannot.t exp **)

  let mk_single ann c x =
    match c with
    | Field fld -> E_aux ((E_field (x, fld)), ann)
    | Internal_assume nc -> E_aux ((E_internal_assume (nc, x)), ann)
    | Internal_return -> E_aux ((E_return x), ann)
    | Throw -> E_aux ((E_throw x), ann)
    | Typ typ0 -> E_aux ((E_typ (typ0, x)), ann)

  (** val mk_var :
      Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t -> Tannot.t exp **)

  let mk_var ann l0 args x body =
    let (o, _) = update_zlexp_subexps args l0 in
    (match o with
     | Some l' -> E_aux ((E_var (l', x, body)), ann)
     | None -> E_aux (E_undef, ann))

  (** val mk_assign :
      Tannot.t annot -> Tannot.t zlexp -> t list -> t -> Tannot.t exp **)

  let mk_assign ann l0 args x =
    let (o, _) = update_zlexp_subexps args l0 in
    (match o with
     | Some l' -> E_aux ((E_assign (l', x)), ann)
     | None -> E_aux (E_undef, ann))

  (** val mk_undef : Tannot.t annot -> Tannot.t exp **)

  let mk_undef ann =
    E_aux (E_undef, ann)

  (** val mk_fexp : Tannot.t annot -> (id * t) -> Tannot.t fexp **)

  let mk_fexp ann = function
  | (k, v) -> FE_aux ((FE_fexp (k, v)), ann)

  (** val mk_struct : Tannot.t annot -> struct_name -> (id * t) list -> t **)

  let mk_struct ann sn fs =
    E_aux ((E_struct (sn, (map (mk_fexp ann) (rev fs)))), ann)

  (** val mk_struct_update :
      Tannot.t annot -> struct_name -> t -> (id * t) list -> t **)

  let mk_struct_update ann _ base fs =
    E_aux ((E_struct_update (base, (map (mk_fexp ann) (rev fs)))), ann)
 end

module Residual =
 functor (Tannot:S) ->
 functor (B:sig
  type t

  val mk_app : Tannot.t annot -> id -> t list -> t

  val mk_config : Tannot.t annot -> string list -> t

  val mk_id : Tannot.t annot -> id -> t

  val mk_block : Tannot.t annot -> t list -> t

  val mk_exit : Tannot.t annot -> t -> t

  val mk_ite : Tannot.t annot -> t -> t -> t -> t

  val mk_list : Tannot.t annot -> list_case -> t list -> t

  val mk_literal : Tannot.t annot -> lit -> t

  val mk_match :
    Tannot.t annot -> match_case -> t -> ((Tannot.t pat * t option) * t) list
    -> t

  val mk_assert : Tannot.t annot -> t -> t -> t

  val mk_pair : Tannot.t annot -> pair_case -> t -> t -> t

  val mk_ref : Tannot.t annot -> id -> t

  val mk_return : Tannot.t annot -> t -> t

  val mk_inline : Tannot.t annot -> t -> t

  val mk_single : Tannot.t annot -> single_case -> t -> t

  val mk_var : Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t -> t

  val mk_assign : Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t

  val mk_undef : Tannot.t annot -> t

  val mk_struct : Tannot.t annot -> struct_name -> (id * t) list -> t

  val mk_struct_update :
    Tannot.t annot -> struct_name -> t -> (id * t) list -> t
 end) ->
 functor (L:SAIL_VALUE) ->
 struct
  module Matching = L.Matching(Tannot)

  module Destructure = Assignment.Typed(Tannot)

  type value = { this : L.t option; eff : bool }

  (** val this : value -> L.t option **)

  let this v =
    v.this

  (** val eff : value -> bool **)

  let eff v =
    v.eff

  type escape = { esc_value : L.t; esc_vars : L.t IdMap.t list;
                  esc_registers : L.t IdMap.t }

  (** val esc_value : escape -> L.t **)

  let esc_value e =
    e.esc_value

  (** val esc_vars : escape -> L.t IdMap.t list **)

  let esc_vars e =
    e.esc_vars

  (** val esc_registers : escape -> L.t IdMap.t **)

  let esc_registers e =
    e.esc_registers

  type handler = { hd_lets : L.t IdMap.t list; hd_thrown : escape option }

  (** val hd_lets : handler -> L.t IdMap.t list **)

  let hd_lets h =
    h.hd_lets

  (** val hd_thrown : handler -> escape option **)

  let hd_thrown h =
    h.hd_thrown

  type state = { local_lets : L.t IdMap.t list;
                 local_vars : L.t IdMap.t list; toplevel_lets : L.t IdMap.t;
                 registers : L.t IdMap.t; returns : escape option list;
                 handlers : handler list }

  (** val local_lets : state -> L.t IdMap.t list **)

  let local_lets s =
    s.local_lets

  (** val local_vars : state -> L.t IdMap.t list **)

  let local_vars s =
    s.local_vars

  (** val toplevel_lets : state -> L.t IdMap.t **)

  let toplevel_lets s =
    s.toplevel_lets

  (** val registers : state -> L.t IdMap.t **)

  let registers s =
    s.registers

  (** val returns : state -> escape option list **)

  let returns s =
    s.returns

  (** val handlers : state -> handler list **)

  let handlers s =
    s.handlers

  type t = value * B.t

  (** val is_unit : value -> bool **)

  let is_unit v =
    (&&) (option_is L.is_unit v.this) (negb v.eff)

  (** val is_true : value -> bool **)

  let is_true v =
    option_is L.is_true v.this

  (** val is_false : value -> bool **)

  let is_false v =
    option_is L.is_false v.this

  (** val diverged : value -> bool **)

  let diverged v =
    is_none v.this

  (** val bounded_join : L.t option -> L.t option -> L.t option **)

  let bounded_join o_UU2081_ o_UU2082_ =
    option_join L.join o_UU2081_ o_UU2082_

  (** val mk_block : Tannot.t annot -> t list -> value * B.t **)

  let mk_block ann rs = match rs with
  | [] -> ({ this = (Some (L.mk_unit ())); eff = false }, (B.mk_block ann []))
  | r :: _ ->
    ({ this = (fst r).this; eff =
      (fold_left (||) (map (fun r0 -> (fst r0).eff) rs) false) },
      (B.mk_block ann (map snd rs)))

  (** val mk_diverged : Tannot.t annot -> t list -> t -> t **)

  let mk_diverged ann rs r =
    match rs with
    | [] -> r
    | _ :: _ -> mk_block ann (r :: rs)

  (** val mk_exit : Tannot.t annot -> t -> value * B.t **)

  let mk_exit ann r =
    ({ this = None; eff = true }, (B.mk_exit ann (snd r)))

  (** val mk_ite : Tannot.t annot -> t -> t -> t -> value * B.t **)

  let mk_ite ann ir tr er =
    ({ this = (bounded_join (fst tr).this (fst er).this); eff =
      ((||) ((||) (fst ir).eff (fst tr).eff) (fst er).eff) },
      (B.mk_ite ann (snd ir) (snd tr) (snd er)))

  (** val mk_list : Tannot.t annot -> list_case -> t list -> value * B.t **)

  let mk_list ann c rs =
    let ctor =
      match c with
      | List -> L.mk_list
      | Tuple -> L.mk_tuple
      | Vector -> L.mk_vector
      | Bitvector -> L.mk_bitvector
    in
    ({ this =
    (option_map ctor (option_all (rev (map (fun r -> (fst r).this) rs))));
    eff = (fold_left (||) (map (fun r -> (fst r).eff) rs) false) },
    (B.mk_list ann c (map snd rs)))

  (** val mk_literal : Tannot.t annot -> lit -> value * B.t **)

  let mk_literal ann l0 =
    ({ this = (Some (L.of_lit l0)); eff = false }, (B.mk_literal ann l0))

  (** val build_arm :
      (((state * Tannot.t pat) * t option) * t) -> (Tannot.t pat * B.t
      option) * B.t **)

  let build_arm = function
  | (p, body) ->
    let (p0, guard_opt) = p in
    let (_, pat0) = p0 in ((pat0, (option_map snd guard_opt)), (snd body))

  (** val this_arm :
      (((state * Tannot.t pat) * t option) * t) -> L.t option **)

  let this_arm = function
  | (_, body) -> (fst body).this

  (** val eff_arm : (((state * Tannot.t pat) * t option) * t) -> bool **)

  let eff_arm = function
  | (p, body) ->
    let (_, guard_opt) = p in
    (||) (match guard_opt with
          | Some g -> (fst g).eff
          | None -> false)
      (fst body).eff

  (** val mk_match :
      Tannot.t annot -> match_case -> t -> (((state * Tannot.t pat) * t
      option) * t) list -> t **)

  let mk_match ann c head arms =
    ({ this =
      (fold_left (fun acc arm -> bounded_join acc (this_arm arm)) arms None);
      eff =
      (fold_left (fun acc arm -> (||) acc (eff_arm arm)) arms (fst head).eff) },
      (B.mk_match ann c (snd head) (map build_arm arms)))

  (** val mk_assert : Tannot.t annot -> t -> t -> value * B.t **)

  let mk_assert ann b msg =
    let a = B.mk_assert ann (snd b) (snd msg) in
    ({ this = (Some (L.mk_unit ())); eff = true }, a)

  (** val mk_pair : Tannot.t annot -> pair_case -> t -> t -> value * B.t **)

  let mk_pair ann c x y =
    let b = B.mk_pair ann c (snd x) (snd y) in
    (match c with
     | Vector_append ->
       ({ this = (Some L.top); eff = ((||) (fst x).eff (fst y).eff) }, b)
     | Cons ->
       let this' =
         match (fst x).this with
         | Some h ->
           (match (fst y).this with
            | Some t0 -> Some (L.cons h t0)
            | None -> None)
         | None -> None
       in
       ({ this = this'; eff = ((||) (fst x).eff (fst y).eff) }, b))

  (** val mk_ref : Tannot.t annot -> id -> value * B.t **)

  let mk_ref ann id0 =
    ({ this = (Some (L.mk_ref (Aux.unwrap id0))); eff = false },
      (B.mk_ref ann id0))

  (** val mk_return : Tannot.t annot -> t -> value * B.t **)

  let mk_return ann r =
    ({ this = None; eff = true }, (B.mk_return ann (snd r)))

  (** val mk_inline : Tannot.t annot -> t -> value * B.t **)

  let mk_inline ann r =
    ({ this = (fst r).this; eff = false }, (B.mk_inline ann (snd r)))

  (** val mk_single : Tannot.t annot -> single_case -> t -> value * B.t **)

  let mk_single ann c r =
    let b = B.mk_single ann c (snd r) in
    (match c with
     | Field fld ->
       ({ this =
         (option_map (fun rec0 -> L.lookup_field rec0 (Aux.unwrap fld))
           (fst r).this);
         eff = (fst r).eff }, b)
     | Throw -> ({ this = None; eff = true }, b)
     | _ -> ((fst r), b))

  (** val mk_var :
      Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t -> value * B.t **)

  let mk_var ann zl rs exp0 body =
    ((fst body), (B.mk_var ann zl (map snd rs) (snd exp0) (snd body)))

  (** val mk_assign :
      Tannot.t annot -> Tannot.t zlexp -> t list -> t -> value * B.t **)

  let mk_assign ann zl rs exp0 =
    ({ this = (Some (L.mk_unit ())); eff = true },
      (B.mk_assign ann zl (map snd rs) (snd exp0)))

  (** val known_fields : (id * t) list -> (id_aux * L.t) list option **)

  let known_fields rs =
    option_map rev
      (fold_left (fun acc kv ->
        match acc with
        | Some fs ->
          let (k, v) = kv in
          (match (fst v).this with
           | Some x -> Some (((Aux.unwrap k), x) :: fs)
           | None -> None)
        | None -> None) rs (Some []))

  (** val mk_struct : Tannot.t annot -> struct_name -> (id * t) list -> t **)

  let mk_struct ann sn rs =
    ({ this = (option_map L.mk_record (known_fields rs)); eff =
      (fold_left (||) (map (fun kv -> (fst (snd kv)).eff) rs) false) },
      (B.mk_struct ann sn
        (map (fun kv -> let (k, v) = kv in (k, (snd v))) rs)))

  (** val mk_struct_update :
      Tannot.t annot -> struct_name -> t -> (id * t) list -> t **)

  let mk_struct_update ann sn base rs =
    let updated =
      match (fst base).this with
      | Some b ->
        (match known_fields rs with
         | Some fs ->
           (match L.update_record b fs with
            | Some v -> Some v
            | None -> Some L.top)
         | None -> None)
      | None -> None
    in
    ({ this = updated; eff =
    (fold_left (||) (map (fun kv -> (fst (snd kv)).eff) rs) (fst base).eff) },
    (B.mk_struct_update ann sn (snd base)
      (map (fun kv -> let (k, v) = kv in (k, (snd v))) rs)))

  (** val empty : state **)

  let empty =
    { local_lets = (IdMap.empty :: []); local_vars = (IdMap.empty :: []);
      toplevel_lets = IdMap.empty; registers = IdMap.empty; returns =
      (None :: []); handlers = [] }

  (** val join_frames :
      L.t IdMap.t list -> L.t IdMap.t list -> L.t IdMap.t list **)

  let join_frames =
    zip_with (IdMap.map2 bounded_join)

  (** val join_escape : escape -> escape -> escape **)

  let join_escape e_UU2081_ e_UU2082_ =
    { esc_value = (L.join e_UU2081_.esc_value e_UU2082_.esc_value);
      esc_vars = (join_frames e_UU2081_.esc_vars e_UU2082_.esc_vars);
      esc_registers =
      (IdMap.map2 bounded_join e_UU2081_.esc_registers
        e_UU2082_.esc_registers) }

  (** val join_handler : handler -> handler -> handler **)

  let join_handler h_UU2081_ h_UU2082_ =
    { hd_lets = h_UU2081_.hd_lets; hd_thrown =
      (option_join join_escape h_UU2081_.hd_thrown h_UU2082_.hd_thrown) }

  (** val set_escapes :
      escape option list -> handler list -> state -> state **)

  let set_escapes rets hds _UU03c3_ =
    { local_lets = _UU03c3_.local_lets; local_vars = _UU03c3_.local_vars;
      toplevel_lets = _UU03c3_.toplevel_lets; registers = _UU03c3_.registers;
      returns = rets; handlers = hds }

  (** val join : (state * bool) -> (state * bool) -> state * bool **)

  let join b_UU2081_ b_UU2082_ =
    let (_UU03c3__UU2081_, live_UU2081_) = b_UU2081_ in
    let (_UU03c3__UU2082_, live_UU2082_) = b_UU2082_ in
    let _UU03c3_ =
      if live_UU2081_
      then if live_UU2082_
           then { local_lets =
                  (join_frames _UU03c3__UU2081_.local_lets
                    _UU03c3__UU2082_.local_lets);
                  local_vars =
                  (join_frames _UU03c3__UU2081_.local_vars
                    _UU03c3__UU2082_.local_vars);
                  toplevel_lets = _UU03c3__UU2081_.toplevel_lets; registers =
                  (IdMap.map2 bounded_join _UU03c3__UU2081_.registers
                    _UU03c3__UU2082_.registers);
                  returns = _UU03c3__UU2081_.returns; handlers =
                  _UU03c3__UU2081_.handlers }
           else _UU03c3__UU2081_
      else if live_UU2082_ then _UU03c3__UU2082_ else _UU03c3__UU2081_
    in
    ((set_escapes
       (zip_with (option_join join_escape) _UU03c3__UU2081_.returns
         _UU03c3__UU2082_.returns)
       (zip_with join_handler _UU03c3__UU2081_.handlers
         _UU03c3__UU2082_.handlers)
       _UU03c3_),
    ((||) live_UU2081_ live_UU2082_))

  (** val live : state -> value -> state * bool **)

  let live _UU03c3_ v =
    (_UU03c3_, (negb (diverged v)))

  (** val dead : state -> state * bool **)

  let dead _UU03c3_ =
    (_UU03c3_, false)

  (** val record_return : value -> state -> state **)

  let record_return v _UU03c3_ =
    match v.this with
    | Some x ->
      (match _UU03c3_.returns with
       | [] -> _UU03c3_
       | r :: rs ->
         let e = { esc_value = x; esc_vars = _UU03c3_.local_vars;
           esc_registers = _UU03c3_.registers }
         in
         set_escapes ((option_join join_escape r (Some e)) :: rs)
           _UU03c3_.handlers _UU03c3_)
    | None -> _UU03c3_

  (** val record_throw : value -> state -> state **)

  let record_throw v _UU03c3_ =
    match v.this with
    | Some x ->
      (match _UU03c3_.handlers with
       | [] -> _UU03c3_
       | h :: hs ->
         let depth = sub (length _UU03c3_.local_vars) (length h.hd_lets) in
         let e = { esc_value = x; esc_vars =
           (skipn depth _UU03c3_.local_vars); esc_registers =
           _UU03c3_.registers }
         in
         let h' = { hd_lets = h.hd_lets; hd_thrown =
           (option_join join_escape h.hd_thrown (Some e)) }
         in
         set_escapes _UU03c3_.returns (h' :: hs) _UU03c3_)
    | None -> _UU03c3_

  (** val enter_try : state -> state **)

  let enter_try _UU03c3_ =
    set_escapes _UU03c3_.returns ({ hd_lets = _UU03c3_.local_lets;
      hd_thrown = None } :: _UU03c3_.handlers) _UU03c3_

  (** val leave_try : state -> state * (L.t * state) option **)

  let leave_try _UU03c3_ =
    match _UU03c3_.handlers with
    | [] -> (_UU03c3_, None)
    | h :: hs ->
      ((set_escapes _UU03c3_.returns hs _UU03c3_),
        (option_map (fun e -> (e.esc_value, { local_lets = h.hd_lets;
          local_vars = e.esc_vars; toplevel_lets = _UU03c3_.toplevel_lets;
          registers = e.esc_registers; returns = _UU03c3_.returns; handlers =
          hs })) h.hd_thrown))

  (** val from_semilattice : L.t -> value **)

  let from_semilattice v =
    { this = (Some v); eff = false }

  (** val pattern_match :
      l -> Tannot.t pat -> t -> (Parse_ast.l, L.t match_result) sum **)

  let pattern_match l0 pat0 head_exp =
    match (fst head_exp).this with
    | Some v -> Coq_inr (Matching.pattern_match pat0 v)
    | None -> Coq_inl l0

  (** val end_match :
      state -> (((state * Tannot.t pat) * t option) * t) list -> state **)

  let end_match _UU03c3_ arms =
    fst
      (fold_left (fun acc pat0 ->
        let (y, body) = pat0 in
        let (y0, _) = y in
        let (_UU03c3_0, _) = y0 in join acc (live _UU03c3_0 (fst body))) arms
        (dead _UU03c3_))

  (** val push_scope : state -> state **)

  let push_scope _UU03c3_ =
    { local_lets = (IdMap.empty :: _UU03c3_.local_lets); local_vars =
      (IdMap.empty :: _UU03c3_.local_vars); toplevel_lets =
      _UU03c3_.toplevel_lets; registers = _UU03c3_.registers; returns =
      (None :: _UU03c3_.returns); handlers = _UU03c3_.handlers }

  (** val pop_scope : state -> state **)

  let pop_scope _UU03c3_ =
    match _UU03c3_.local_lets with
    | [] -> _UU03c3_
    | _ :: lets' ->
      (match lets' with
       | [] -> _UU03c3_
       | _ :: _ ->
         (match _UU03c3_.local_vars with
          | [] -> _UU03c3_
          | _ :: vars' ->
            (match vars' with
             | [] -> _UU03c3_
             | _ :: _ ->
               { local_lets = lets'; local_vars = vars'; toplevel_lets =
                 _UU03c3_.toplevel_lets; registers = _UU03c3_.registers;
                 returns = _UU03c3_.returns; handlers = _UU03c3_.handlers })))

  (** val leave_function : state -> value -> state * value **)

  let leave_function _UU03c3_ v =
    match _UU03c3_.returns with
    | [] -> (_UU03c3_, v)
    | r :: rs ->
      let _UU03c3_0 = pop_scope (set_escapes rs _UU03c3_.handlers _UU03c3_) in
      (match r with
       | Some e ->
         let _UU03c3__ret = { local_lets = _UU03c3_0.local_lets; local_vars =
           _UU03c3_0.local_vars; toplevel_lets = _UU03c3_0.toplevel_lets;
           registers = e.esc_registers; returns = _UU03c3_0.returns;
           handlers = _UU03c3_0.handlers }
         in
         ((fst (join (live _UU03c3_0 v) (_UU03c3__ret, true))), { this =
         (bounded_join v.this (Some e.esc_value)); eff = v.eff })
       | None -> (_UU03c3_0, v))

  (** val lookup_local_let : state -> id -> L.t option **)

  let lookup_local_let _UU03c3_ id0 =
    match _UU03c3_.local_lets with
    | [] -> None
    | top0 :: _ -> IdMap.find id0 top0

  (** val lookup_local_var : state -> id -> L.t option **)

  let lookup_local_var _UU03c3_ id0 =
    match _UU03c3_.local_vars with
    | [] -> None
    | top0 :: _ -> IdMap.find id0 top0

  (** val lookup : Parse_ast.l -> state -> id -> (Parse_ast.l, L.t) sum **)

  let lookup l0 _UU03c3_ id0 =
    match lookup_local_let _UU03c3_ id0 with
    | Some v -> Coq_inr v
    | None ->
      (match lookup_local_var _UU03c3_ id0 with
       | Some v -> Coq_inr v
       | None ->
         (match IdMap.find id0 _UU03c3_.toplevel_lets with
          | Some v -> Coq_inr v
          | None ->
            (match IdMap.find id0 _UU03c3_.registers with
             | Some v -> Coq_inr v
             | None -> Coq_inl l0)))

  (** val bind_arm : L.t IdMap.t -> state -> L.t option IdMap.t * state **)

  let bind_arm _UU03b2_ _UU03c3_ =
    match _UU03c3_.local_lets with
    | [] -> ((IdMap.map (fun _ -> None) _UU03b2_), _UU03c3_)
    | top0 :: rest ->
      let shadow = IdMap.mapi (fun id0 _ -> IdMap.find id0 top0) _UU03b2_ in
      let top' = IdMap.fold IdMap.add _UU03b2_ top0 in
      (shadow, { local_lets = (top' :: rest); local_vars =
      _UU03c3_.local_vars; toplevel_lets = _UU03c3_.toplevel_lets;
      registers = _UU03c3_.registers; returns = _UU03c3_.returns; handlers =
      _UU03c3_.handlers })

  (** val restore_arm : L.t option IdMap.t -> state -> state **)

  let restore_arm shadow _UU03c3_ =
    match _UU03c3_.local_lets with
    | [] -> _UU03c3_
    | top0 :: rest ->
      let top' =
        IdMap.fold (fun id0 old m ->
          match old with
          | Some v -> IdMap.add id0 v m
          | None -> IdMap.remove id0 m) shadow top0
      in
      { local_lets = (top' :: rest); local_vars = _UU03c3_.local_vars;
      toplevel_lets = _UU03c3_.toplevel_lets; registers = _UU03c3_.registers;
      returns = _UU03c3_.returns; handlers = _UU03c3_.handlers }

  (** val state_lookup : state -> id -> L.t **)

  let state_lookup _UU03c3_ id0 =
    match lookup Parse_ast.Unknown _UU03c3_ id0 with
    | Coq_inl _ -> L.top
    | Coq_inr v -> v

  (** val set_registers : L.t IdMap.t -> state -> state **)

  let set_registers regs _UU03c3_ =
    { local_lets = _UU03c3_.local_lets; local_vars = _UU03c3_.local_vars;
      toplevel_lets = _UU03c3_.toplevel_lets; registers = regs; returns =
      _UU03c3_.returns; handlers = _UU03c3_.handlers }

  (** val assign_id : id -> L.t -> state -> state **)

  let assign_id id0 new_v _UU03c3_ =
    match _UU03c3_.local_vars with
    | [] -> set_registers (IdMap.add id0 new_v _UU03c3_.registers) _UU03c3_
    | top0 :: stack ->
      if IdMap.mem id0 _UU03c3_.registers
      then set_registers (IdMap.add id0 new_v _UU03c3_.registers) _UU03c3_
      else { local_lets = _UU03c3_.local_lets; local_vars =
             ((IdMap.add id0 new_v top0) :: stack); toplevel_lets =
             _UU03c3_.toplevel_lets; registers = _UU03c3_.registers;
             returns = _UU03c3_.returns; handlers = _UU03c3_.handlers }

  (** val subexp_values : t list -> L.t list **)

  let subexp_values rs =
    map (fun r -> match (fst r).this with
                  | Some v -> v
                  | None -> L.top) rs

  (** val assign_place : state -> (L.t place * L.t) -> state **)

  let assign_place _UU03c3_ = function
  | (p, x) ->
    (match L.place_root p with
     | Some id0 ->
       assign_id id0 (L.update_place p x (state_lookup _UU03c3_ id0)) _UU03c3_
     | None ->
       set_registers (IdMap.map (fun _ -> L.top) _UU03c3_.registers) _UU03c3_)

  (** val assign : Tannot.t zlexp -> t list -> t -> state -> state **)

  let assign zl rs exp0 _UU03c3_ =
    let v = match (fst exp0).this with
            | Some v -> v
            | None -> L.top in
    let (o, _) = Destructure.zlexp_to_destructure (subexp_values rs) zl in
    (match o with
     | Some d ->
       fold_left assign_place (L.destructure_assignment d v) _UU03c3_
     | None -> _UU03c3_)
 end

module Make =
 functor (Tannot:S) ->
 functor (B:sig
  type t

  val mk_app : Tannot.t annot -> id -> t list -> t

  val mk_config : Tannot.t annot -> string list -> t

  val mk_id : Tannot.t annot -> id -> t

  val mk_block : Tannot.t annot -> t list -> t

  val mk_exit : Tannot.t annot -> t -> t

  val mk_ite : Tannot.t annot -> t -> t -> t -> t

  val mk_list : Tannot.t annot -> list_case -> t list -> t

  val mk_literal : Tannot.t annot -> lit -> t

  val mk_match :
    Tannot.t annot -> match_case -> t -> ((Tannot.t pat * t option) * t) list
    -> t

  val mk_assert : Tannot.t annot -> t -> t -> t

  val mk_pair : Tannot.t annot -> pair_case -> t -> t -> t

  val mk_ref : Tannot.t annot -> id -> t

  val mk_return : Tannot.t annot -> t -> t

  val mk_inline : Tannot.t annot -> t -> t

  val mk_single : Tannot.t annot -> single_case -> t -> t

  val mk_var : Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t -> t

  val mk_assign : Tannot.t annot -> Tannot.t zlexp -> t list -> t -> t

  val mk_undef : Tannot.t annot -> t

  val mk_struct : Tannot.t annot -> struct_name -> (id * t) list -> t

  val mk_struct_update :
    Tannot.t annot -> struct_name -> t -> (id * t) list -> t
 end) ->
 functor (L:SAIL_VALUE) ->
 struct
  module R = Residual(Tannot)(B)(L)

  type function_return =
  | Return_inlined of ((Tannot.t pat * Tannot.t exp option) * Tannot.t exp)
                      list
  | Return_value of R.value

  (** val function_return_rect :
      (((Tannot.t pat * Tannot.t exp option) * Tannot.t exp) list -> 'a1) ->
      (R.value -> 'a1) -> function_return -> 'a1 **)

  let function_return_rect return_inlined return_value = function
  | Return_inlined l0 -> return_inlined l0
  | Return_value v -> return_value v

  (** val function_return_rec :
      (((Tannot.t pat * Tannot.t exp option) * Tannot.t exp) list -> 'a1) ->
      (R.value -> 'a1) -> function_return -> 'a1 **)

  let function_return_rec return_inlined return_value = function
  | Return_inlined l0 -> return_inlined l0
  | Return_value v -> return_value v

  type 'a coq_M = (R.value, function_return, coq_Empty_set, 'a) t

  type t = (L.t option IdMap.t, R.t, R.state, Tannot.t) zexp

  (** val down :
      t -> R.state -> Tannot.t exp -> ((t * R.state) * (Tannot.t exp, R.t)
      sum) coq_M **)

  let down ctx _UU03c3_ = function
  | E_aux (aux, annot0) ->
    let wrap = fun aux0 exp0 ->
      pure (((Z_aux (aux0, annot0)), _UU03c3_), (Coq_inl exp0))
    in
    (match aux with
     | E_block exps ->
       (match exps with
        | [] -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_block annot0 [])))
        | exp0 :: exps0 -> wrap (Z_block (ctx, [], exps0)) exp0)
     | E_id i ->
       (match Tannot.get_id_type (snd annot0) i with
        | Types.Enum_member ->
          pure ((ctx, _UU03c3_), (Coq_inr
            ((R.from_semilattice (L.mk_member (Aux.unwrap i))),
            (B.mk_id annot0 i))))
        | _ ->
          bind (lift_sum (R.lookup (fst annot0) _UU03c3_ i)) (fun v ->
            pure ((ctx, _UU03c3_), (Coq_inr ((R.from_semilattice v),
              (B.mk_id annot0 i))))))
     | E_lit lit0 ->
       pure ((ctx, _UU03c3_), (Coq_inr (R.mk_literal annot0 lit0)))
     | E_typ (t0, exp0) -> wrap (Z_single (ctx, (Typ t0))) exp0
     | E_app (f, xs) ->
       (match xs with
        | [] ->
          bind (Call (f, [], pure)) (fun ret ->
            match ret with
            | Return_inlined arms ->
              pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline ctx), annot0)),
                Match, [], (Some arms))), annot0)), (R.push_scope _UU03c3_)),
                (Coq_inr ((R.from_semilattice (L.mk_unit ())),
                (B.mk_literal annot0 (L_aux (L_unit, (fst annot0)))))))
            | Return_value r ->
              pure ((ctx, _UU03c3_), (Coq_inr (r, (B.mk_app annot0 f [])))))
        | x :: xs0 -> wrap (Z_app (ctx, f, [], xs0)) x)
     | E_tuple exps ->
       (match exps with
        | [] -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_list annot0 Tuple [])))
        | exp0 :: exps0 -> wrap (Z_list (ctx, Tuple, [], exps0)) exp0)
     | E_if (i, t0, e) -> wrap (Z_if_cond (ctx, t0, e)) i
     | E_vector exps ->
       (match exps with
        | [] -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_list annot0 Vector [])))
        | exp0 :: exps0 ->
          if Tannot.is_bitvector (snd annot0)
          then wrap (Z_list (ctx, Bitvector, [], exps0)) exp0
          else wrap (Z_list (ctx, Vector, [], exps0)) exp0)
     | E_vector_append (l0, r) -> wrap (Z_pair_1 (ctx, Vector_append, r)) l0
     | E_list exps ->
       (match exps with
        | [] -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_list annot0 List [])))
        | exp0 :: exps0 -> wrap (Z_list (ctx, List, [], exps0)) exp0)
     | E_cons (h, t0) -> wrap (Z_pair_1 (ctx, Cons, t0)) h
     | E_struct (sn, fes) ->
       (match fes with
        | [] -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_struct annot0 sn [])))
        | f0 :: rest ->
          let FE_aux (f1, _) = f0 in
          let FE_fexp (f, e) = f1 in wrap (Z_struct (ctx, sn, [], f, rest)) e)
     | E_struct_update (base, fes) ->
       wrap (Z_struct_update_base (ctx, SN_anon, fes)) base
     | E_field (exp0, fld) -> wrap (Z_single (ctx, (Field fld))) exp0
     | E_match (head, arms) ->
       wrap (Z_match_head (ctx, Match, [], (Some (map unwrap_arm arms)))) head
     | E_let (pat0, exp0, body) ->
       wrap (Z_match_head (ctx, Letbind, [], (Some (((pat0, None),
         body) :: [])))) exp0
     | E_assign (l0, exp0) ->
       let subexps = lexp_subexps l0 in
       (match subexps with
        | [] -> wrap (Z_assign_right (ctx, (lexp_to_z l0), [])) exp0
        | x :: xs ->
          wrap (Z_assign_left (ctx, (lexp_to_z l0), [], xs, exp0)) x)
     | E_return exp0 -> wrap (Z_return ctx) exp0
     | E_exit exp0 -> wrap (Z_exit ctx) exp0
     | E_config key ->
       bind (Get_config ((fst annot0), key, (Tannot.get_type (snd annot0)),
         pure)) (fun v ->
         pure ((ctx, _UU03c3_), (Coq_inr (v, (B.mk_config annot0 key)))))
     | E_ref id0 -> pure ((ctx, _UU03c3_), (Coq_inr (R.mk_ref annot0 id0)))
     | E_throw exp0 -> wrap (Z_single (ctx, Throw)) exp0
     | E_try (head, arms) ->
       pure (((Z_aux ((Z_try (ctx, (map unwrap_arm arms))), annot0)),
         (R.enter_try _UU03c3_)), (Coq_inl head))
     | E_assert (exp0, msg) -> wrap (Z_assert (ctx, msg)) exp0
     | E_var (l0, exp0, body) ->
       let subexps = lexp_subexps l0 in
       (match subexps with
        | [] -> wrap (Z_var_right (ctx, (lexp_to_z l0), [], body)) exp0
        | x :: xs ->
          wrap (Z_var_left (ctx, (lexp_to_z l0), [], xs, exp0, body)) x)
     | E_undef ->
       bind (Get_undefined ((fst annot0), (Tannot.get_type (snd annot0)),
         pure)) (fun u ->
         pure ((ctx, _UU03c3_), (Coq_inr (u, (B.mk_undef annot0)))))
     | E_internal_plet (pat0, exp0, body) ->
       wrap (Z_match_head (ctx, Internal_plet, [], (Some (((pat0, None),
         body) :: [])))) exp0
     | E_internal_return exp0 -> wrap (Z_single (ctx, Internal_return)) exp0
     | E_internal_assume (constr, exp0) ->
       wrap (Z_single (ctx, (Internal_assume constr))) exp0
     | _ -> Runtime_type_error (fst annot0))

  (** val abandon :
      (L.t option IdMap.t, R.t, R.state, Tannot.t) zexp_aux -> (t * R.t list)
      option **)

  let abandon = function
  | Z_single (parent, _) -> Some (parent, [])
  | Z_return parent -> Some (parent, [])
  | Z_exit parent -> Some (parent, [])
  | Z_assert (parent, _) -> Some (parent, [])
  | Z_assert_message (parent, r) -> Some (parent, (r :: []))
  | Z_pair_1 (parent, _, _) -> Some (parent, [])
  | Z_pair_2 (parent, _, r) -> Some (parent, (r :: []))
  | Z_list (parent, _, rs, _) -> Some (parent, rs)
  | Z_app (parent, _, rs, _) -> Some (parent, rs)
  | Z_block (parent, rs, _) -> Some (parent, rs)
  | Z_if_cond (parent, _, _) -> Some (parent, [])
  | Z_match_head (parent, _, _, _) -> Some (parent, [])
  | Z_assign_left (parent, _, rs, _, _) -> Some (parent, rs)
  | Z_assign_right (parent, _, rs) -> Some (parent, (rev rs))
  | Z_var_left (parent, _, rs, _, _, _) -> Some (parent, rs)
  | Z_var_right (parent, _, rs, _) -> Some (parent, (rev rs))
  | Z_struct (parent, _, rs, _, _) -> Some (parent, (map snd rs))
  | Z_struct_update_base (parent, _, _) -> Some (parent, [])
  | Z_struct_update (parent, _, base, rs, _, _) ->
    Some (parent, (app (map snd rs) (base :: [])))
  | _ -> None

  (** val next :
      (L.t option IdMap.t, R.t, R.state, Tannot.t) zexp_aux -> Tannot.t annot
      -> R.state -> R.t -> ((t * R.state) * (Tannot.t exp, R.t) sum) coq_M **)

  let next aux annot0 _UU03c3_ focus =
    match aux with
    | Z_single (parent, _UU03b3_) ->
      let _UU03c3_' =
        match _UU03b3_ with
        | Throw -> R.record_throw (fst focus) _UU03c3_
        | _ -> _UU03c3_
      in
      pure ((parent, _UU03c3_'), (Coq_inr
        (R.mk_single annot0 _UU03b3_ focus)))
    | Z_return parent ->
      pure ((parent, (R.record_return (fst focus) _UU03c3_)), (Coq_inr
        (R.mk_return annot0 focus)))
    | Z_inline parent ->
      let (_UU03c3_', v) = R.leave_function _UU03c3_ (fst focus) in
      pure ((parent, _UU03c3_'), (Coq_inr
        (R.mk_inline annot0 (v, (snd focus)))))
    | Z_try (parent, arms) ->
      let (_UU03c3_', thrown) = R.leave_try _UU03c3_ in
      (match thrown with
       | Some p ->
         let (v, _UU03c3__h) = p in
         pure (((Z_aux ((Z_match_head ((Z_aux ((Z_try_handlers (parent,
           (_UU03c3_', focus))), annot0)), Try, [], (Some arms))), annot0)),
           _UU03c3__h), (Coq_inr ({ R.this = (Some v); R.eff =
           (R.eff (fst focus)) }, (snd focus))))
       | None -> pure ((parent, _UU03c3_'), (Coq_inr focus)))
    | Z_try_handlers (parent, p) ->
      let (_UU03c3__b, body) = p in
      pure ((parent,
        (fst
          (R.join (R.live _UU03c3__b (fst body))
            (R.live _UU03c3_ (fst focus))))),
        (Coq_inr ({ R.this =
        (R.bounded_join (R.this (fst body)) (R.this (fst focus))); R.eff =
        ((||) (R.eff (fst body)) (R.eff (fst focus))) }, (snd focus))))
    | Z_exit parent ->
      pure ((parent, _UU03c3_), (Coq_inr (R.mk_exit annot0 focus)))
    | Z_assert (parent, msg) ->
      if R.is_true (fst focus)
      then pure ((parent, _UU03c3_), (Coq_inr
             (R.mk_literal annot0 (L_aux (L_unit, (fst annot0))))))
      else pure (((Z_aux ((Z_assert_message (parent, focus)), annot0)),
             _UU03c3_), (Coq_inl msg))
    | Z_assert_message (parent, b) ->
      pure ((parent, _UU03c3_), (Coq_inr (R.mk_assert annot0 b focus)))
    | Z_pair_1 (parent, _UU03b3_, y) ->
      pure (((Z_aux ((Z_pair_2 (parent, _UU03b3_, focus)), annot0)),
        _UU03c3_), (Coq_inl y))
    | Z_pair_2 (parent, _UU03b3_, x) ->
      pure ((parent, _UU03c3_), (Coq_inr (R.mk_pair annot0 _UU03b3_ x focus)))
    | Z_list (parent, _UU03b3_, evaluated, unevaluated) ->
      (match unevaluated with
       | [] ->
         pure ((parent, _UU03c3_), (Coq_inr
           (R.mk_list annot0 _UU03b3_ (focus :: evaluated))))
       | u :: us ->
         pure (((Z_aux ((Z_list (parent, _UU03b3_, (focus :: evaluated),
           us)), annot0)), _UU03c3_), (Coq_inl u)))
    | Z_app (parent, f, evaluated, unevaluated) ->
      let Id_aux (i, _) = f in
      (match i with
       | And_bool ->
         (match evaluated with
          | [] ->
            (match unevaluated with
             | [] ->
               bind (Call (f, (rev (map fst (focus :: evaluated))), pure))
                 (fun ret ->
                 match ret with
                 | Return_inlined arms ->
                   (match evaluated with
                    | [] ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr focus))
                    | _ :: _ ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr
                        (R.mk_list annot0 Tuple (focus :: evaluated)))))
                 | Return_value r ->
                   pure ((parent, _UU03c3_), (Coq_inr (r,
                     (B.mk_app annot0 f (rev (map snd (focus :: evaluated))))))))
             | u :: us ->
               (match us with
                | [] ->
                  let false_lit = E_aux ((E_lit (L_aux (L_false,
                    Parse_ast.Unknown))), annot0)
                  in
                  if R.is_true (fst focus)
                  then pure ((parent, _UU03c3_), (Coq_inl u))
                  else if R.is_false (fst focus)
                       then pure ((parent, _UU03c3_), (Coq_inr focus))
                       else pure (((Z_aux ((Z_if_then (parent, (_UU03c3_,
                              focus), false_lit)), annot0)), _UU03c3_),
                              (Coq_inl u))
                | _ :: _ ->
                  pure (((Z_aux ((Z_app (parent, f, (focus :: evaluated),
                    us)), annot0)), _UU03c3_), (Coq_inl u))))
          | _ :: _ ->
            (match unevaluated with
             | [] ->
               bind (Call (f, (rev (map fst (focus :: evaluated))), pure))
                 (fun ret ->
                 match ret with
                 | Return_inlined arms ->
                   (match evaluated with
                    | [] ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr focus))
                    | _ :: _ ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr
                        (R.mk_list annot0 Tuple (focus :: evaluated)))))
                 | Return_value r ->
                   pure ((parent, _UU03c3_), (Coq_inr (r,
                     (B.mk_app annot0 f (rev (map snd (focus :: evaluated))))))))
             | u :: us ->
               pure (((Z_aux ((Z_app (parent, f, (focus :: evaluated), us)),
                 annot0)), _UU03c3_), (Coq_inl u))))
       | Or_bool ->
         (match evaluated with
          | [] ->
            (match unevaluated with
             | [] ->
               bind (Call (f, (rev (map fst (focus :: evaluated))), pure))
                 (fun ret ->
                 match ret with
                 | Return_inlined arms ->
                   (match evaluated with
                    | [] ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr focus))
                    | _ :: _ ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr
                        (R.mk_list annot0 Tuple (focus :: evaluated)))))
                 | Return_value r ->
                   pure ((parent, _UU03c3_), (Coq_inr (r,
                     (B.mk_app annot0 f (rev (map snd (focus :: evaluated))))))))
             | u :: us ->
               (match us with
                | [] ->
                  let true_lit = E_aux ((E_lit (L_aux (L_true,
                    Parse_ast.Unknown))), annot0)
                  in
                  if R.is_true (fst focus)
                  then pure ((parent, _UU03c3_), (Coq_inr focus))
                  else if R.is_false (fst focus)
                       then pure ((parent, _UU03c3_), (Coq_inl u))
                       else pure (((Z_aux ((Z_if_then (parent, (_UU03c3_,
                              focus), u)), annot0)), _UU03c3_), (Coq_inl
                              true_lit))
                | _ :: _ ->
                  pure (((Z_aux ((Z_app (parent, f, (focus :: evaluated),
                    us)), annot0)), _UU03c3_), (Coq_inl u))))
          | _ :: _ ->
            (match unevaluated with
             | [] ->
               bind (Call (f, (rev (map fst (focus :: evaluated))), pure))
                 (fun ret ->
                 match ret with
                 | Return_inlined arms ->
                   (match evaluated with
                    | [] ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr focus))
                    | _ :: _ ->
                      pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline
                        parent), annot0)), Match, [], (Some arms))),
                        annot0)), (R.push_scope _UU03c3_)), (Coq_inr
                        (R.mk_list annot0 Tuple (focus :: evaluated)))))
                 | Return_value r ->
                   pure ((parent, _UU03c3_), (Coq_inr (r,
                     (B.mk_app annot0 f (rev (map snd (focus :: evaluated))))))))
             | u :: us ->
               pure (((Z_aux ((Z_app (parent, f, (focus :: evaluated), us)),
                 annot0)), _UU03c3_), (Coq_inl u))))
       | _ ->
         (match unevaluated with
          | [] ->
            bind (Call (f, (rev (map fst (focus :: evaluated))), pure))
              (fun ret ->
              match ret with
              | Return_inlined arms ->
                (match evaluated with
                 | [] ->
                   pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline parent),
                     annot0)), Match, [], (Some arms))), annot0)),
                     (R.push_scope _UU03c3_)), (Coq_inr focus))
                 | _ :: _ ->
                   pure (((Z_aux ((Z_match_head ((Z_aux ((Z_inline parent),
                     annot0)), Match, [], (Some arms))), annot0)),
                     (R.push_scope _UU03c3_)), (Coq_inr
                     (R.mk_list annot0 Tuple (focus :: evaluated)))))
              | Return_value r ->
                pure ((parent, _UU03c3_), (Coq_inr (r,
                  (B.mk_app annot0 f (rev (map snd (focus :: evaluated))))))))
          | u :: us ->
            pure (((Z_aux ((Z_app (parent, f, (focus :: evaluated), us)),
              annot0)), _UU03c3_), (Coq_inl u))))
    | Z_block (parent, evaluated, unevaluated) ->
      (match unevaluated with
       | [] ->
         pure ((parent, _UU03c3_), (Coq_inr
           (R.mk_block annot0 (focus :: evaluated))))
       | u :: us ->
         if R.is_unit (fst focus)
         then pure (((Z_aux ((Z_block (parent, evaluated, us)), annot0)),
                _UU03c3_), (Coq_inl u))
         else pure (((Z_aux ((Z_block (parent, (focus :: evaluated), us)),
                annot0)), _UU03c3_), (Coq_inl u)))
    | Z_if_cond (parent, t0, e) ->
      if R.is_true (fst focus)
      then pure (((Z_aux ((Z_block (parent, (focus :: []), [])), annot0)),
             _UU03c3_), (Coq_inl t0))
      else if R.is_false (fst focus)
           then pure (((Z_aux ((Z_block (parent, (focus :: []), [])),
                  annot0)), _UU03c3_), (Coq_inl e))
           else pure (((Z_aux ((Z_if_then (parent, (_UU03c3_, focus), e)),
                  annot0)), _UU03c3_), (Coq_inl t0))
    | Z_if_then (parent, p, e) ->
      let (_UU03c3__i, i) = p in
      pure (((Z_aux ((Z_if_else (parent, i, (_UU03c3_, focus))), annot0)),
        _UU03c3__i), (Coq_inl e))
    | Z_if_else (parent, i, p) ->
      let (_UU03c3__t, t0) = p in
      pure ((parent,
        (fst
          (R.join (R.live _UU03c3__t (fst t0)) (R.live _UU03c3_ (fst focus))))),
        (Coq_inr (R.mk_ite annot0 i t0 focus)))
    | Z_match_head (parent, _UU03b3_, evaluated, unevaluated) ->
      (match unevaluated with
       | Some l0 ->
         (match l0 with
          | [] ->
            let _UU03c3_' =
              match _UU03b3_ with
              | Try -> R.record_throw (fst focus) _UU03c3_
              | _ -> _UU03c3_
            in
            pure ((parent, (R.end_match _UU03c3_' evaluated)), (Coq_inr
              (R.mk_match annot0 _UU03b3_ focus evaluated)))
          | p :: arms ->
            let (p0, body) = p in
            let (pat0, guard) = p0 in
            bind (lift_sum (R.pattern_match (fst annot0) pat0 focus))
              (fun mr ->
              match mr with
              | Matched _UU03b2_ ->
                let (shadow, _UU03c3_') =
                  R.bind_arm (IdMap.map L.complete _UU03b2_) _UU03c3_
                in
                (match guard with
                 | Some g ->
                   pure (((Z_aux ((Z_match_arms_guard (parent, _UU03b3_,
                     shadow, (_UU03c3_, focus), evaluated, pat0, true, body,
                     (Some arms))), annot0)), _UU03c3_'), (Coq_inl g))
                 | None ->
                   pure (((Z_aux ((Z_match_arms_body (parent, _UU03b3_,
                     shadow, (_UU03c3_, focus), evaluated, pat0, None,
                     None)), annot0)), _UU03c3_'), (Coq_inl body)))
              | MaybeMatched _UU03b2_ ->
                let (shadow, _UU03c3_') =
                  R.bind_arm (IdMap.map L.complete _UU03b2_) _UU03c3_
                in
                (match guard with
                 | Some g ->
                   pure (((Z_aux ((Z_match_arms_guard (parent, _UU03b3_,
                     shadow, (_UU03c3_, focus), evaluated, pat0, false, body,
                     (Some arms))), annot0)), _UU03c3_'), (Coq_inl g))
                 | None ->
                   pure (((Z_aux ((Z_match_arms_body (parent, _UU03b3_,
                     shadow, (_UU03c3_, focus), evaluated, pat0, None, (Some
                     arms))), annot0)), _UU03c3_'), (Coq_inl body)))
              | Unmatched ->
                pure (((Z_aux ((Z_match_head (parent, _UU03b3_, evaluated,
                  (Some arms))), annot0)), _UU03c3_), (Coq_inr focus))))
       | None ->
         pure ((parent, (R.end_match _UU03c3_ evaluated)), (Coq_inr
           (R.mk_match annot0 _UU03b3_ focus evaluated))))
    | Z_match_arms_guard (parent, _UU03b3_, shadow, p, evaluated, pat0,
                          guaranteed_match, body, unevaluated) ->
      let (_UU03c3__h, h) = p in
      if R.diverged (fst focus)
      then let unevaluated' = if guaranteed_match then None else unevaluated
           in
           pure (((Z_aux ((Z_match_head (parent, _UU03b3_,
             (((((R.restore_arm shadow _UU03c3_), pat0), None),
             focus) :: evaluated), unevaluated')), annot0)), _UU03c3__h),
             (Coq_inr h))
      else if R.is_true (fst focus)
           then let unevaluated' =
                  if guaranteed_match then None else unevaluated
                in
                pure (((Z_aux ((Z_match_arms_body (parent, _UU03b3_, shadow,
                  (_UU03c3__h, h), evaluated, pat0, None, unevaluated')),
                  annot0)), _UU03c3_), (Coq_inl body))
           else if R.is_false (fst focus)
                then pure (((Z_aux ((Z_match_head (parent, _UU03b3_,
                       evaluated, unevaluated)), annot0)), _UU03c3__h),
                       (Coq_inr h))
                else pure (((Z_aux ((Z_match_arms_body (parent, _UU03b3_,
                       shadow, (_UU03c3__h, h), evaluated, pat0, (Some
                       focus), unevaluated)), annot0)), _UU03c3_), (Coq_inl
                       body))
    | Z_match_arms_body (parent, _UU03b3_, shadow, p, evaluated, pat0, guard,
                         unevaluated) ->
      let (_UU03c3__h, h) = p in
      pure (((Z_aux ((Z_match_head (parent, _UU03b3_,
        (((((R.restore_arm shadow _UU03c3_), pat0), guard),
        focus) :: evaluated), unevaluated)), annot0)), _UU03c3__h), (Coq_inr
        h))
    | Z_assign_left (parent, l0, evaluated, unevaluated, exp0) ->
      (match unevaluated with
       | [] ->
         pure (((Z_aux ((Z_assign_right (parent, l0,
           (rev (focus :: evaluated)))), annot0)), _UU03c3_), (Coq_inl exp0))
       | u :: us ->
         pure (((Z_aux ((Z_assign_left (parent, l0, (focus :: evaluated), us,
           exp0)), annot0)), _UU03c3_), (Coq_inl u)))
    | Z_assign_right (parent, l0, evaluated) ->
      pure ((parent, (R.assign l0 evaluated focus _UU03c3_)), (Coq_inr
        (R.mk_assign annot0 l0 evaluated focus)))
    | Z_var_left (parent, l0, evaluated, unevaluated, exp0, body) ->
      (match unevaluated with
       | [] ->
         pure (((Z_aux ((Z_var_right (parent, l0, (rev (focus :: evaluated)),
           body)), annot0)), _UU03c3_), (Coq_inl exp0))
       | u :: us ->
         pure (((Z_aux ((Z_var_left (parent, l0, (focus :: evaluated), us,
           exp0, body)), annot0)), _UU03c3_), (Coq_inl u)))
    | Z_var_right (parent, l0, evaluated, body) ->
      pure (((Z_aux ((Z_var_body (parent, l0, evaluated, focus)), annot0)),
        (R.assign l0 evaluated focus _UU03c3_)), (Coq_inl body))
    | Z_var_body (parent, l0, evaluated, v) ->
      pure ((parent, _UU03c3_), (Coq_inr
        (R.mk_var annot0 l0 evaluated v focus)))
    | Z_struct (parent, sn, evaluated, cur, unevaluated) ->
      let evaluated' = (cur, focus) :: evaluated in
      (match unevaluated with
       | [] ->
         pure ((parent, _UU03c3_), (Coq_inr
           (R.mk_struct annot0 sn evaluated')))
       | f0 :: rest ->
         let FE_aux (f1, _) = f0 in
         let FE_fexp (f, e) = f1 in
         pure (((Z_aux ((Z_struct (parent, sn, evaluated', f, rest)),
           annot0)), _UU03c3_), (Coq_inl e)))
    | Z_struct_update_base (parent, sn, fes) ->
      (match fes with
       | [] ->
         pure ((parent, _UU03c3_), (Coq_inr
           (R.mk_struct_update annot0 sn focus [])))
       | f0 :: rest ->
         let FE_aux (f1, _) = f0 in
         let FE_fexp (f, e) = f1 in
         pure (((Z_aux ((Z_struct_update (parent, sn, focus, [], f, rest)),
           annot0)), _UU03c3_), (Coq_inl e)))
    | Z_struct_update (parent, sn, base, evaluated, cur, unevaluated) ->
      let evaluated' = (cur, focus) :: evaluated in
      (match unevaluated with
       | [] ->
         pure ((parent, _UU03c3_), (Coq_inr
           (R.mk_struct_update annot0 sn base evaluated')))
       | f0 :: rest ->
         let FE_aux (f1, _) = f0 in
         let FE_fexp (f, e) = f1 in
         pure (((Z_aux ((Z_struct_update (parent, sn, base, evaluated', f,
           rest)), annot0)), _UU03c3_), (Coq_inl e)))

  (** val step :
      t -> R.state -> (Tannot.t exp, R.t) sum -> ((t * R.state) * (Tannot.t
      exp, R.t) sum) coq_M **)

  let step ctx _UU03c3_ = function
  | Coq_inl exp0 -> down ctx _UU03c3_ exp0
  | Coq_inr v ->
    (match ctx with
     | Z_aux (aux, annot0) ->
       (match if R.diverged (fst v) then abandon aux else None with
        | Some p ->
          let (parent, evaluated) = p in
          pure ((parent, _UU03c3_), (Coq_inr
            (R.mk_diverged annot0 evaluated v)))
        | None -> next aux annot0 _UU03c3_ v)
     | Z_top -> pure ((Z_top, _UU03c3_), (Coq_inr v)))
 end
