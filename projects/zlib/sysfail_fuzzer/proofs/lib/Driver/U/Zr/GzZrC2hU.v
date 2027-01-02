(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U GzZrC0U GzZrC2eU GzZrC2fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DR := U.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := U.GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Lemma zwh_zupd2 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (n : Z)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gz_mode g = GZ_WRITE -> gz_have g = 0 -> GzCallP.gz_whinv PS m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g LBL ->
  gzrep PS DR IR m (Lof d LBL) p g -> gzrest PS DR IR m (Lof d LBL) p g pa ma ia oa -> gz_ranges g ->
  (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
  0 <= n - gz_avail_in g <= gz_skip g ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  (forall a, p + 136 <= a < p + 144 -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  GzZrC0U.ZWH m' d LBL p (GzZrW4U.zupd n g).
Proof.
  intros m m' d LBL p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hmd Hhv [[W WX] H136] HIH
         Hrep Hrest Hr Hbf Hk L1 L2 L3 L4 WM Ha Ha136 Hc.
  split; [exact Hmd|].
  split; [exact (GzZrC2eU.gzrep_zupd m m' (Lof d LBL) p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   Hrep Hrest Hr Hbf Hmd Hk L1 L2 L3 L4 WM Ha Hc)|].
  split; [exact Hhv|].
  split.
  { split.
    - split; [exact (GzZrC2fU.wok_zupd g n W Hk)|].
      exact (GzZrC2fU.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
    - intros Hs. destruct (H136 Hs) as (b & s & k & Ein & Ek & Hc136).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (rw_cells_agree PS m m' (p + 136) _ Hc136 WM). intros a Har. apply Ha136.
      cbn [cells_size csize c8] in Har. lia. }
  exact HIH.
Qed.
