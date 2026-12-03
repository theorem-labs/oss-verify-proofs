(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require AddrAStr.
Import ListNotations.
Local Open Scope Z_scope.

Definition msgA_addrs (m : Z) : list Z :=
  if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_incorrect_header_check then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_1]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_unknown_compression_method then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_2]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_window_size then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_3]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_unknown_header_flags_set then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_4]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_header_crc_mismatch then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_5]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_block_type then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_6; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_1]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_stored_block_lengths then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_7; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_2]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_too_many_length_or_distance_symbols then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_3]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_code_lengths_set then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_4]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_bit_length_repeat then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_10; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_5]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_code_missing_end_of_block then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_11; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_6]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_literal_lengths_set then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_12; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_7]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_distances_set then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_13; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_8]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_literal_length_code then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_14; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inffast__str_2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_9]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_distance_code then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_15; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inffast__str_1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_10]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_distance_too_far_back then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_16; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inffast__str; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_infback__str_11]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_incorrect_data_check then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_17]    
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_incorrect_length_check then [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_18]    
  else [].

 
Definition msgA_ok (m p : Z) : Prop := (msgA_addrs m = [] /\ p = 0) \/ In p (msgA_addrs m).

Lemma msgA_ok_null : msgA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL 0.
Proof. left. split; reflexivity. Qed.
