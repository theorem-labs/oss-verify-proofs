(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.A.ZAr_daaModelG — GzDAA.DAA_Model's block_done facts at every geometry (       ,           ; the G4 move,
                s1).  [GzDAA.DAA_Model.bd_ok] pins the pending buffer at 65536 bytes (4 * lit_bufsize 16384) and the
      hash table at 32768 entries; [bd_okG HS LB] states the same facts at hash size HS and lit_bufsize LB (the
      pending buffer is 4 * LB bytes).  At HS = 32768, LB = 16384 it is [bd_ok] by [reflexivity].  NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.GzDAA.DAA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** what the block_done arm's calls need: _tr_align / _tr_stored_block within the pending buffer, and for
    Z_FULL_FLUSH the hash size CLEAR_HASH clears *)
Definition bd_okG (HS LB : Z) (X : deflate_state) (flush : Z) : Prop :=
  (flush = Z_PARTIAL_FLUSH -> BINV (4 * LB) X /\ ds_pending (tr_align X) <= 4 * LB)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> BINV (4 * LB) X /\ ds_pending (tr_stored_block X None 0 0) <= 4 * LB)
  /\ (flush = Z_FULL_FLUSH -> ds_hash_size X = HS /\ 0 <= ds_lookahead X < 2 ^ 31).

Lemma bd_okG_fixed : forall X flush, bd_okG 32768 16384 X flush <->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.GzDAA.DAA_Model.bd_ok X flush.
Proof. intros X flush. split; intros H; exact H. Qed.
