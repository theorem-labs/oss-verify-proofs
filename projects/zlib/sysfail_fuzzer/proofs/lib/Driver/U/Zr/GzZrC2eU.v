(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrRngU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP GzSkW4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DR := U.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := U.GzRepsC.gz_infrepC.

Lemma gzrep_zupd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (n : Z)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gzrep PS DR IR m L p g -> gzrest PS DR IR m L p g pa ma ia oa -> gz_ranges g ->
  (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_mode g = GZ_WRITE ->
  0 <= n - gz_avail_in g <= gz_skip g ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzrep PS DR IR m' L p (GzZrW4U.zupd n g).
Proof.
  intros m m' L p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest Hr Hbf Hmd Hk
         L1 L2 L3 L4 WM Ha Hc.
  apply (GzStateRebuildP.gzrep_rebuild PS DR IR m m' L p g (GzZrW4U.zupd n g) pa ma ia oa nx st jk hw ef rs fn
           ni no ao pad1 pad2 zr1 zr2 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep).
  - unfold GzStateRebuildP.gz_same_blocks, GzZrW4U.zupd. cbn [gz_set_skip gz_set_pos gz_self gz_path_blk gz_path
      gz_in gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
  - exact Hrest.
  -  
    unfold GzZrW4U.zupd. exact (GzZrRngU.ranges_zupd g (n - gz_avail_in g) Hr Hk).
  - exact Hbf.
  - right. exact Hmd.
  - exact L1.
  - exact L2.
  - exact L3.
  - exact L4.
  - exact WM.
  - exact Ha.
  - exact Hc.
Qed.

Lemma gzrep_fail : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gzrep PS DR IR m L p g -> gzrest PS DR IR m L p g pa ma ia oa -> gz_ranges g ->
  (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_mode g = GZ_WRITE ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) pa ma ia oa nx st jk hw ef rs fn ia no ao
                      pad1 pad2 zr1 zr2) ->
  gzrep PS DR IR m' L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
Proof.
  intros m m' L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest Hr Hbf Hmd
         L1 L2 L3 L4 WM Ha Hc.
  set (g2 := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) in *.
  apply (GzStateRebuildP.gzrep_rebuild PS DR IR m m' L p g g2 pa ma ia oa nx st jk hw ef rs fn
           ia no ao pad1 pad2 zr1 zr2 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep).
  - unfold GzStateRebuildP.gz_same_blocks, g2. cbn [gz_set_next_in gz_set_avail_in gz_self gz_path_blk gz_path
      gz_in gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
  - destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hst].
    intros Bf. destruct (Hbuf Bf) as [Hbi Hbo]. split; [| exact Hbo].
    assert (El : gz_in_live g2 = (0, 0)) by (unfold gz_in_live, g2; reflexivity).
    change (gz_in g2) with (gz_in g). rewrite El. cbn [fst snd].
    exact (buf_ok_empty PS m L _ _ _ _ Hbi).
  - revert Hr. unfold gz_ranges, g2, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia.
  - exact Hbf.
  - right. exact Hmd.
  - exact L1.
  - exact L2.
  - exact L3.
  - exact L4.
  - exact WM.
  - exact Ha.
  - exact Hc.
Qed.
