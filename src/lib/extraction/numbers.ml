[@@@warning "-a"]
open BinInt
open BinNat
open BinPos
open Compare_dec
open Datatypes
open PeanoNat
open Base

module Nat =
 struct
  (** val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let eq_dec =
    Nat.eq_dec

  (** val le_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let le_dec =
    le_dec
 end

module Pos =
 struct
  (** val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let eq_dec =
    Pos.eq_dec

  (** val reverse_go :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec reverse_go p1 p2 =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let q = Big_int_Z.shift_right_big_int p 1 in
  if Big_int_Z.eq_big_int (Big_int_Z.and_big_int p Big_int_Z.unit_big_int)
       Big_int_Z.unit_big_int
  then f2p1 q else f2p q)
      (fun p3 ->
      reverse_go
        ((fun p -> Big_int_Z.succ_big_int (Big_int_Z.shift_left_big_int p 1))
        p1) p3)
      (fun p3 ->
      reverse_go ((fun p -> Big_int_Z.shift_left_big_int p 1) p1) p3)
      (fun _ -> p1)
      p2

  (** val reverse : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let reverse =
    reverse_go Big_int_Z.unit_big_int
 end

module N =
 struct
  (** val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let eq_dec =
    N.eq_dec

  (** val le_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let le_dec x y =
    let filtered_var = N.compare x y in
    (match filtered_var with
     | Gt -> false
     | _ -> true)

  (** val lt_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let lt_dec x y =
    let filtered_var = N.compare x y in
    (match filtered_var with
     | Lt -> true
     | _ -> false)
 end

module Z =
 struct
  (** val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision **)

  let eq_dec =
    Z.eq_dec
 end
