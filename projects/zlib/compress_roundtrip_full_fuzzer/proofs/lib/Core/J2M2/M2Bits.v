(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Bits — the bits the flush markers append (J2-M2, RT side;             ,           )

    deflate_run's BlockDone arm ([Deflate.v]) closes a non-final block at a flush:
    - Z_PARTIAL_FLUSH: [tr_align], an empty static block (BFINAL 0, BTYPE 01, the static code of END_BLOCK);
    - Z_SYNC_FLUSH and Z_FULL_FLUSH: [tr_stored_block [] 0 0], an empty stored block (BFINAL 0, BTYPE 00, padding to
      the byte, LEN 0, NLEN 0xffff);
    - Z_BLOCK: nothing.
    Here, in [BwStream]'s abstraction, which bits each appends, and that the writer stays well formed (after the
    stored block also byte aligned).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Trees.
Local Open Scope Z_scope.

(** [tr_align]: three header bits (0, then BTYPE 1, LSB first) and END_BLOCK's static code (seven zero bits). *)
Theorem tr_align_stream : forall s, bw_wf (ts_bw s) ->
  bw_stream (ts_bw (tr_align s)) = bw_stream (ts_bw s) ++ zwrite 3 2 ++ zwrite 7 0
  /\ bw_wf (ts_bw (tr_align s)).
Proof.
  intros s Hwf.
  assert (Hv : Z.shiftl STATIC_TREES 1 = 2) by (vm_compute; reflexivity).
  assert (E1 : t_code static_ltree END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : t_len static_ltree END_BLOCK = 7) by (vm_compute; reflexivity).
  unfold tr_align, send_code. rewrite Hv, E1, E2.
  replace (ts_bw (set_bw (bw_flush (bw_send_bits 0 7 (bw_send_bits 2 3 (ts_bw s)))) s))
    with (bw_flush (bw_send_bits 0 7 (bw_send_bits 2 3 (ts_bw s)))) by reflexivity.
  destruct (bw_send_bits_stream 2 3 (ts_bw s) Hwf ltac:(unfold Buf_size; lia) ltac:(split; [lia| reflexivity]))
    as [S0 W0].
  destruct (bw_send_bits_stream 0 7 _ W0 ltac:(unfold Buf_size; lia) ltac:(split; [lia| reflexivity])) as [S1 W1].
  destruct (bw_flush_stream _ W1) as [S2 W2].
  rewrite S2, S1, S0, <- app_assoc. split; [reflexivity| exact W2].
Qed.

(** [tr_stored_block [] 0 0]: three header bits (all zero), the padding to the byte boundary, LEN = 0 and
    NLEN = 0xffff; the writer is left byte aligned. *)
Theorem tr_stored_empty_stream : forall s, bw_wf (ts_bw s) ->
  bw_stream (ts_bw (tr_stored_block [] 0 0 s))
  = bw_stream (ts_bw s) ++ zwrite 3 0 ++ repeat false (Z.to_nat (bw_pad (bw_send_bits 0 3 (ts_bw s))))
    ++ zwrite 16 0 ++ zwrite 16 65535
  /\ bw_wf (ts_bw (tr_stored_block [] 0 0 s)) /\ bw_valid (ts_bw (tr_stored_block [] 0 0 s)) = 0.
Proof.
  intros s Hwf.
  assert (Hv : Z.shiftl STORED_BLOCK 1 + 0 = 0) by (vm_compute; reflexivity).
  assert (Hn : u16 (- 0 - 1) = 65535) by (vm_compute; reflexivity).
  unfold tr_stored_block. rewrite Hv, Hn.
  set (b1 := bw_windup (bw_send_bits 0 3 (ts_bw s))).
  set (b3 := bw_put_short 65535 (bw_put_short 0 b1)).
  replace (ts_bw (set_bw {| bw_out := bw_out b3 ++ map u8 []; bw_buf := bw_buf b3; bw_valid := bw_valid b3 |} s))
    with b3 by (cbn [map]; rewrite app_nil_r; destruct b3; reflexivity).
  destruct (bw_send_bits_stream 0 3 (ts_bw s) Hwf ltac:(unfold Buf_size; lia) ltac:(split; [lia| reflexivity]))
    as [S0 W0].
  pose proof (bw_windup_stream _ W0) as S1.
  assert (V1 : bw_valid b1 = 0) by reflexivity.
  assert (V2 : bw_valid (bw_put_short 0 b1) = 0) by exact V1.
  assert (S2 : bw_stream (bw_put_short 0 b1) = bw_stream b1 ++ zwrite 16 0) by exact (bw_put_short_stream 0 b1 V1).
  assert (S3 : bw_stream b3 = bw_stream (bw_put_short 0 b1) ++ zwrite 16 65535)
    by exact (bw_put_short_stream 65535 _ V2).
  split; [| split].
  - rewrite S3, S2. unfold b1. rewrite S1, S0, <- !app_assoc. reflexivity.
  - unfold bw_wf. assert (V3 : bw_valid b3 = 0) by exact V2. assert (Bb : bw_buf b3 = 0) by reflexivity.
    rewrite V3, Bb. unfold Buf_size. cbn. lia.
  - exact V2.
Qed.
