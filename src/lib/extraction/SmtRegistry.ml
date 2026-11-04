[@@@warning "-a"]
open List0
open SmtBits
open SmtConv
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtIndex
open SmtInt
open SmtOpt
open SmtShift

(** val gen_eq_bool : generator **)

let gen_eq_bool =
  lift2 (fun _ ct1 ct2 rt e1 e2 ->
    match ct1 with
    | CT_bool ->
      (match ct2 with
       | CT_bool ->
         (match rt with
          | CT_bool -> ret (Eq (e1, e2))
          | _ -> fail "eq_bool")
       | _ -> fail "eq_bool")
    | _ -> fail "eq_bool")

type entry = { entry_name : string; entry_gen : generator }

(** val entry_name : entry -> string **)

let entry_name e =
  e.entry_name

(** val entry_gen : entry -> generator **)

let entry_gen e =
  e.entry_gen

(** val mk_entry : string -> generator -> entry **)

let mk_entry name g =
  { entry_name = name; entry_gen = (optimize g) }

(** val registry : entry list **)

let registry =
  (mk_entry "add_int" gen_add_int) :: ((mk_entry "sub_int" gen_sub_int) :: (
    (mk_entry "sub_nat" gen_sub_nat) :: ((mk_entry "neg_int" gen_neg_int) :: (
    (mk_entry "mult_int" gen_mult_int) :: ((mk_entry "abs_int" gen_abs_int) :: (
    (mk_entry "max_int" gen_max_int) :: ((mk_entry "min_int" gen_min_int) :: (
    (mk_entry "tdiv_int" gen_tdiv_int) :: ((mk_entry "tmod_int" gen_tmod_int) :: (
    (mk_entry "ediv_int" gen_ediv_int) :: ((mk_entry "emod_int" gen_emod_int) :: (
    (mk_entry "pow2" gen_pow2) :: ((mk_entry "shl_int" gen_shl_int) :: (
    (mk_entry "shr_int" gen_shr_int) :: ((mk_entry "shl_mach_int" gen_shl_int) :: (
    (mk_entry "shr_mach_int" gen_shr_int) :: ((mk_entry "eq_int" gen_eq_int) :: (
    (mk_entry "lt" gen_lt) :: ((mk_entry "lteq" gen_lteq) :: ((mk_entry "gt"
                                                                gen_gt) :: (
    (mk_entry "gteq" gen_gteq) :: ((mk_entry "eq_bool" gen_eq_bool) :: (
    (mk_entry "eq_bits" gen_eq_bits) :: ((mk_entry "eq_bit" gen_eq_bits) :: (
    (mk_entry "neq_bits" gen_neq_bits) :: ((mk_entry "length" gen_length) :: (
    (mk_entry "not_bits" gen_not_bits) :: ((mk_entry "and_bits" gen_and_bits) :: (
    (mk_entry "or_bits" gen_or_bits) :: ((mk_entry "xor_bits" gen_xor_bits) :: (
    (mk_entry "add_bits" gen_add_bits) :: ((mk_entry "sub_bits" gen_sub_bits) :: (
    (mk_entry "add_bits_int" gen_add_bits_int) :: ((mk_entry "sub_bits_int"
                                                     gen_sub_bits_int) :: (
    (mk_entry "zero_extend" gen_zero_extend) :: ((mk_entry "sign_extend"
                                                   gen_sign_extend) :: (
    (mk_entry "sail_truncate" gen_truncate) :: ((mk_entry "sail_truncateLSB"
                                                  gen_truncateLSB) :: (
    (mk_entry "replicate_bits" gen_replicate_bits) :: ((mk_entry "shiftl"
                                                         gen_shiftl) :: (
    (mk_entry "shiftr" gen_shiftr) :: ((mk_entry "arith_shiftr"
                                         gen_arith_shiftr) :: ((mk_entry
                                                                 "shift_bits_left"
                                                                 gen_shift_bits_left) :: (
    (mk_entry "shift_bits_right" gen_shift_bits_right) :: ((mk_entry "append"
                                                             gen_append) :: (
    (mk_entry "append_64" gen_append) :: ((mk_entry "zeros" gen_zeros) :: (
    (mk_entry "ones" gen_ones) :: ((mk_entry "vector_access"
                                     gen_vector_access) :: ((mk_entry
                                                              "bitvector_access"
                                                              gen_vector_access) :: (
    (mk_entry "vector_access_inc" gen_vector_access_inc) :: ((mk_entry
                                                               "bitvector_access_inc"
                                                               gen_vector_access_inc) :: (
    (mk_entry "vector_subrange" gen_vector_subrange) :: ((mk_entry
                                                           "vector_subrange_inc"
                                                           gen_vector_subrange_inc) :: (
    (mk_entry "slice" gen_slice) :: ((mk_entry "slice_inc" gen_slice_inc) :: (
    (mk_entry "vector_update" gen_vector_update) :: ((mk_entry
                                                       "vector_update_inc"
                                                       gen_vector_update_inc) :: (
    (mk_entry "vector_update_subrange" gen_vector_update_subrange) :: (
    (mk_entry "vector_update_subrange_inc" gen_vector_update_subrange_inc) :: (
    (mk_entry "sail_unsigned" gen_unsigned) :: ((mk_entry "sail_signed"
                                                  gen_signed) :: ((mk_entry
                                                                    "count_leading_zeros"
                                                                    gen_count_leading_zeros) :: (
    (mk_entry "count_trailing_zeros" gen_count_trailing_zeros) :: ((mk_entry
                                                                    "get_slice_int"
                                                                    gen_get_slice_int) :: (
    (mk_entry "set_slice_int" gen_set_slice_int) :: ((mk_entry "set_slice"
                                                       gen_set_slice) :: [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val lookup : string -> generator option **)

let lookup name =
  match find (fun en -> (=) en.entry_name name) registry with
  | Some en -> Some en.entry_gen
  | None -> None
