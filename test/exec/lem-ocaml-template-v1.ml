open Sail2_values
open Sail2_state_monad
open Sail2_instr_kinds

let from_bit = function B0 -> false | B1 -> true | BU -> false

let from_bits bs = Lem.wordFromBitlist (List.map from_bit bs)

let to_bits bv = List.map bitU_of_bool (Lem.bitlistFromWord bv)

let from_addr bs = FROMADDR

let bitlist_instance = instance_Sail2_values_Bitvector_list_dict instance_Sail2_values_BitU_Sail2_values_bitU_dict

let rec liftState ra m =
  let open Sail2_concurrency_interface in
  match m with
  | Done a -> returnS a
  | Fail s -> failS s
  | Exception e -> throwS e
  | Choose _ -> failwith "unconstrained choice"
  | Read_reg (r, k) -> bindS (read_regvalS ra r) (fun v -> liftState ra (k v))
  | Write_reg (r, v, k) -> seqS (write_regvalS ra r v) (liftState ra k)
  (* The state monad only does single tags so we assume that here, but this is just for testing, anyway.
     Note that the Sail vectors of bytes are big-endian, so we need a reversal. *)
  | Mem_read_request (req, k) ->
      bindS
        (read_memt_bytesS Read_plain (from_addr req.mem_read_request_bl_pa) (Z.to_int req.mem_read_request_bl_size))
        (fun (v, t) ->
          liftState ra (k (Ok (bits_of_mem_bytes v, if req.mem_read_request_bl_tag then Some (from_bit t) else None)))
        )
  | Mem_write_request (req, k) -> (
      match Option.bind req.mem_write_request_bl_value (mem_bytes_of_bits bitlist_instance) with
      | Some v ->
          bindS
            (write_memt_bytesS Write_plain (from_addr req.mem_write_request_bl_pa)
               (Z.to_int req.mem_write_request_bl_size)
               v
               (match req.mem_write_request_bl_tag with Some t -> bitU_of_bool t | None -> B0)
            )
            (fun v -> liftState ra (k (Ok (Some v))))
    )
  | Mem_write_announce_address (_req, k) -> liftState ra k
  | Translation_start (_ts, k) -> liftState ra k
  | Translation_end (_te, k) -> liftState ra k
  | Branch_announce_address (_addr, k) -> liftState ra k
  | Barrier_request (_req, k) -> liftState ra k
  | Cache_op_request (_req, k) -> liftState ra k
  | TLB_op_request (_req, k) -> liftState ra k
  | Fault_announce (_fauilt, k) -> liftState ra k
  | Eret_announce (_pa, k) -> liftState ra k
;;

match Pset.elements (liftState MODULENAME_types.register_accessors (MODULENAME.main ()) (init_state REGSTATE)) with
| [(Value _, _)] -> exit 0
| [(Ex (Failure s), _)] ->
    prerr_endline ("Assertion failed: " ^ s);
    exit 1
| _ ->
    prerr_endline "Unexpected outcome";
    exit 1
