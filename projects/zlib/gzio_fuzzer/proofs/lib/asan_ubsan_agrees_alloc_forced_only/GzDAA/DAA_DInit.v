(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI5b RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem dinv_init : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinv (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof.
  intros b0 bw bp bh bb g0 gw gp gh gb cs lv strategy Hl Hs.
  split; [apply dFg_DD; lia|].
  split; [constructor; [left; reflexivity | left; reflexivity]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold zstrm_okP. repeat split; cbn; try unfold crc32_init; try unfold Z_UNKNOWN; lia.
Qed.

Lemma dinit_QZ : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  QZ (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof.
  intros. constructor.
  - intros _. split; [unfold dFg; cbn [ds_prev_length]; unfold MIN_MATCH; lia|].
    split; [unfold dFg; cbn [ds_match_length]; unfold MIN_MATCH; lia|]. split.
    + intros _. apply CHAIN_heads0. intros h Hh. apply dFg_head0. exact Hh.
    + intros C. discriminate C.
  - intros _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - intros _ _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - left. split; reflexivity.
  - intros _. unfold PRI. repeat split; reflexivity.
Qed.

(** DINV_INIT: GzDA/Br_qz's [dinvq_init] *)
Theorem dinvq_init : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinvq (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof. intros. split; [apply dinv_init; assumption | apply dinit_QZ]. Qed.

(** deflateInit2_'s state is in GZIP_STATE, not finished *)
Theorem dinit_live : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  ds_status (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8) <> FINISH_STATE.
Proof. intros. change (ds_status (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8)) with GZIP_STATE. discriminate. Qed.
