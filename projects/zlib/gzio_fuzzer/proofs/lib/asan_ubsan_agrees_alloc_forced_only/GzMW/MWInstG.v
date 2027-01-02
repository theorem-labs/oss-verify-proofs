(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWInstG — GzMW/MWInst's deflate laws at GzInst/GzModels' functions

    GzModels' [gm_d_deflate], [gm_d_params], [gm_d_reset], [gm_d_init2], [gm_d_end] and [gm_dblocks] are
    GzW/DInstance's and GzDP/DP_Bridge's functions by definition, so each law here is MWInst's by [exact].  The
    instantiation: [dsinv := mi_dsinv], [dlive := mi_dlive], [dbud := mi_dbud], [DK = 12], [FK = 5], [HB0 = 23]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWComp MWInst.
Import ListNotations.
Local Open Scope Z_scope.

Theorem gm_HDEF : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  defl_post gm_dblocks mi_dsinv mi_dlive mi_dbud 12 5 d inb ao fl (gm_d_deflate d inb ao fl).
Proof. exact mi_HDEF. Qed.

Theorem gm_HQUIET : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := gm_d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet gm_d_deflate d1 fl.
Proof. exact mi_HQUIET. Qed.

Theorem gm_HPARAMS : forall d ao lv st,
  mi_dsinv d -> 0 <= ao < 2 ^ 31 ->
  let '(d', outb, rc) := gm_d_params d ao lv st in
  mi_dsinv d' /\ dblk gm_dblocks d' = dblk gm_dblocks d /\ zlen outb <= ao
  /\ 0 <= mi_dbud d' /\ zlen outb + mi_dbud d' <= mi_dbud d
  /\ (mi_dlive d = true -> mi_dlive d' = true).
Proof. exact mi_HPARAMS. Qed.

Theorem gm_HRESET : forall d, mi_dsinv d ->
  mi_dsinv (gm_d_reset d) /\ mi_dlive (gm_d_reset d) = true /\ 0 <= mi_dbud (gm_d_reset d) <= 23
  /\ dblk gm_dblocks (gm_d_reset d) = dblk gm_dblocks d.
Proof. exact mi_HRESET. Qed.

Section Ceil.
Context {CE__ : Ceiling}.

Theorem gm_DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (gm_d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk gm_dblocks d ++ X) s mo
                             /\ (mi_dsinv d /\ mi_dlive d = true /\ 0 <= mi_dbud d <= 23)
                  | inr _ => own_g X s mo
                  end) /\ R s).
Proof. exact mi_DINIT. Qed.

Theorem gm_DEND : forall X d (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (dblk gm_dblocks d ++ X) s mo /\ R s) (gm_d_end d) (fun _ s mo => own_g X s mo /\ R s).
Proof. exact mi_DEND. Qed.

End Ceil.
