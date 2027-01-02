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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U GzZrC0U GzZrC2dU GzZrC2eU GzZrC2fU.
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

Lemma zwh_pass : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g0 : gzst) (b : N) (s1 : list Z) (n : Z)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gz_mode g0 = GZ_WRITE -> gz_have g0 = 0 -> GzCallP.gz_whinv PS m (Lof d LBL) p g0 -> gz_in_heap (Lof d LBL) g0 LBL ->
  gzrep PS DR IR m (Lof d LBL) p g0 -> gzrest PS DR IR m (Lof d LBL) p g0 pa ma ia oa -> gz_ranges g0 ->
  gz_in g0 = Some (b, s1) -> gz_in_live g0 = (0, 0) -> gz_bufs g0 = true -> gz_size g0 <> 0 ->
  0 < n < 2^31 -> n <= gz_size g0 ->
  bytes_at PS m ia (zbytes (firstn (Z.to_nat n) s1)) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g0) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) pa ma ia oa nx st jk hw ef rs fn ni no ao
                      pad1 pad2 zr1 zr2) ->
  GzZrC0U.ZWH m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)).
Proof.
  intros m m' d LBL p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hmd Hhv [[W WX] _] HIH
         Hrep Hrest Hr Ein Hlive Bf Hs0 Hn Hns Hz L1 L2 L3 L4 WM Ha Hc.
  pose proof W as W'. unfold gz_wok in W'. destruct W' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
  destruct (W10 Hs0) as (Esw & (b0 & bs0 & Ei0 & Hz0 & _) & _).
  rewrite Ein in Ei0. injection Ei0 as <- <-.
  pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hbuf & _).
  destruct (Hbuf Bf) as [Hbi _]. rewrite Ein, Hlive in Hbi. destruct Hbi as ((k & Ek & Eka & _) & _).
  split; [exact Hmd|].
  split.
  { apply (GzZrC2dU.gzrep_pass m m' (Lof d LBL) p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
             Hrep Hrest Hr Ein Hlive Bf Hmd Hn); try assumption.
    unfold zlen in *. lia. }
  split; [exact Hhv|].
  split.
  { split.
    - split; [exact (GzZrC2fU.wok_pass g0 n W Hs0 ltac:(lia))|].
      exact (GzZrC2fU.wokx_frame g0 _ eq_refl eq_refl eq_refl eq_refl WX).
    - intros _. exists b, s1, k. split; [exact Ein|]. split; [exact Ek|].
      pose proof (GzZrC2fU.gz_cells_ni m' p _ pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc L1 L2) as H136.
      cbn [gz_set_next_in gz_set_avail_in gz_avail_in gz_next_in] in H136 |- *.
      rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)) in H136. rewrite Eka. exact H136. }
  exact HIH.
Qed.

Lemma zwh_zupd : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (n : Z)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gz_mode g = GZ_WRITE -> gz_have g = 0 -> GzCallP.gz_whinv PS m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g LBL ->
  gzrep PS DR IR m (Lof d LBL) p g -> gzrest PS DR IR m (Lof d LBL) p g pa ma ia oa -> gz_ranges g ->
  (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
  0 <= n - gz_avail_in g <= gz_skip g ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, ~ (p + 16 <= a < p + 24 \/ p + 112 <= a < p + 120) -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (GzZrW4U.zupd n g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  GzZrC0U.ZWH m' d LBL p (GzZrW4U.zupd n g).
Proof.
  intros m m' d LBL p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hmd Hhv [[W WX] H136] HIH
         Hrep Hrest Hr Hbf Hk L1 L2 L3 L4 WM Ha Hc.
  split; [exact Hmd|].
  split.
  { apply (GzZrC2eU.gzrep_zupd m m' (Lof d LBL) p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
             Hrep Hrest Hr Hbf Hmd Hk L1 L2 L3 L4 WM); [| exact Hc].
    intros a _ Hw. apply Ha. unfold gz_state_w in Hw. lia. }
  split; [exact Hhv|].
  split.
  { split.
    - split; [exact (GzZrC2fU.wok_zupd g n W Hk)|].
      exact (GzZrC2fU.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
    - intros Hs. destruct (H136 Hs) as (b & s & k & Ein & Ek & Hc136).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (rw_cells_agree PS m m' (p + 136) _ Hc136 WM). intros a Har. apply Ha.
      cbn [cells_size csize c8] in Har. lia. }
  exact HIH.
Qed.

Lemma zwh_fail : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b : N) (s : list Z),
  gz_mode g = GZ_WRITE -> gz_have g = 0 -> GzCallP.gz_whinv PS m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g LBL ->
  gzrep PS DR IR m (Lof d LBL) p g -> gzrest PS DR IR m (Lof d LBL) p g pa ma ia oa -> gz_ranges g ->
  (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_size g <> 0 -> gz_bufs g = true ->
  gz_in g = Some (b, s) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) pa ma ia oa nx st jk hw ef rs fn ia no ao
                      pad1 pad2 zr1 zr2) ->
  GzZrC0U.ZWH m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
Proof.
  intros m m' d LBL p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 b s Hmd Hhv [[W WX] _] HIH
         Hrep Hrest Hr Hbf Hs0 Bf Ein L1 L2 L3 L4 WM Ha Hc.
  pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hbuf & _).
  destruct (Hbuf Bf) as [Hbi _]. rewrite Ein in Hbi. destruct Hbi as ((k & Ek & Eka & _) & _).
  split; [exact Hmd|].
  split; [exact (GzZrC2eU.gzrep_fail m m' (Lof d LBL) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   Hrep Hrest Hr Hbf Hmd L1 L2 L3 L4 WM Ha Hc)|].
  split; [exact Hhv|].
  split.
  { split.
    - split; [exact (GzZrC2fU.wok_fail g W Hs0)|].
      exact (GzZrC2fU.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
    - intros _. exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      pose proof (GzZrC2fU.gz_cells_ni m' p _ pa ma ia oa nx st jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2 Hc L1 L2) as H136.
      cbn [gz_set_next_in gz_set_avail_in gz_avail_in gz_next_in Z.eqb gz_ptr_val] in H136 |- *.
      rewrite Eka, Z.add_0_r. exact H136. }
  exact HIH.
Qed.
