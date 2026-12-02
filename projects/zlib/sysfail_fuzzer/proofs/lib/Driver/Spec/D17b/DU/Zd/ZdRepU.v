(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
Import ListNotations.

Open Scope Z_scope.

Definition dsk_ranges (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_strstart ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

Definition dsk_bytes (ds : deflate_state) : Prop :=
  (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf ds) -> 0 <= arr_get (ds_pending_buf ds) i < 256).

Definition dsk_ranges4 (ds : deflate_state) : Prop :=
  -2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
  /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31.

Definition dsk_legal (ds : deflate_state) : Prop :=
  Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
  /\ -2 <= ds_last_flush ds <= 5
  /\ -2^63 <= ds_block_start ds
  

  /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
       \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8).

Definition dsk_sym (ds : deflate_state) : Prop :=
  0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds.
