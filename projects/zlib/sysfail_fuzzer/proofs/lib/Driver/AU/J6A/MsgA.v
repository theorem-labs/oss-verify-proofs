(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations.
Local Open Scope Z_scope.

Definition msgA_addrs (m : Z) : list Z :=
  if m =? MSG_incorrect_header_check then [AddrAUS.d_inflate____str__1]
  else if m =? MSG_unknown_compression_method then [AddrAUS.d_inflate____str__2]
  else if m =? MSG_invalid_window_size then [AddrAUS.d_inflate____str__3]
  else if m =? MSG_unknown_header_flags_set then [AddrAUS.d_inflate____str__4]
  else if m =? MSG_header_crc_mismatch then [AddrAUS.d_inflate____str__5]
  else if m =? MSG_invalid_block_type then [AddrAUS.d_inflate____str__6; AddrAUS.d_infback____str__1]
  else if m =? MSG_invalid_stored_block_lengths then [AddrAUS.d_inflate____str__7; AddrAUS.d_infback____str__2]
  else if m =? MSG_too_many_length_or_distance_symbols then [AddrAUS.d_inflate____str__8; AddrAUS.d_infback____str__3]
  else if m =? MSG_invalid_code_lengths_set then [AddrAUS.d_inflate____str__9; AddrAUS.d_infback____str__4]
  else if m =? MSG_invalid_bit_length_repeat then [AddrAUS.d_inflate____str__10; AddrAUS.d_infback____str__5]
  else if m =? MSG_invalid_code_missing_end_of_block then [AddrAUS.d_inflate____str__11; AddrAUS.d_infback____str__6]
  else if m =? MSG_invalid_literal_lengths_set then [AddrAUS.d_inflate____str__12; AddrAUS.d_infback____str__7]
  else if m =? MSG_invalid_distances_set then [AddrAUS.d_inflate____str__13; AddrAUS.d_infback____str__8]
  else if m =? MSG_invalid_literal_length_code then [AddrAUS.d_inflate____str__14; AddrAUS.d_inffast____str__2; AddrAUS.d_infback____str__9]
  else if m =? MSG_invalid_distance_code then [AddrAUS.d_inflate____str__15; AddrAUS.d_inffast____str__1; AddrAUS.d_infback____str__10]
  else if m =? MSG_invalid_distance_too_far_back then [AddrAUS.d_inflate____str__16; AddrAUS.d_inffast____str; AddrAUS.d_infback____str__11]
  else if m =? MSG_incorrect_data_check then [AddrAUS.d_inflate____str__17]
  else if m =? MSG_incorrect_length_check then [AddrAUS.d_inflate____str__18]
  else [].

Definition msgA_ok (m p : Z) : Prop := (msgA_addrs m = [] /\ p = 0) \/ In p (msgA_addrs m).

Lemma msgA_ok_null : msgA_ok MSG_NULL 0.
Proof. left. split; reflexivity. Qed.
