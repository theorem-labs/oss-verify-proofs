(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DR := U.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := U.GzRepsC.gz_infrepC.

Lemma buf_ok_widen : forall (m : mem) (L : N -> option block) (b : N) (s1 : list Z) (ia n : Z),
  buf_ok PS m L (Some (b, s1)) ia 0 0 -> 0 <= n <= zlen s1 ->
  bytes_at PS m ia (zbytes (firstn (Z.to_nat n) s1)) ->
  buf_ok PS m L (Some (b, s1)) ia 0 n.
Proof.
  intros m L b s1 ia n (Hblk & _ & Hh & j1 & j2 & Hc) Hn Hz. unfold zlen in Hn.
  apply GzZrC2U.rw_cells_cb3 in Hc. destruct Hc as ((L1 & L2 & L3) & Hb & Hw).
  assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite L1; reflexivity). subst j1.
  assert (Esl : gz_slice s1 0 0 = []) by reflexivity. rewrite Esl in Hb. cbn [zbytes map app] in Hb.
  set (N := Z.to_nat n) in *.
  assert (Esl' : gz_slice s1 0 n = firstn N s1) by (unfold gz_slice; rewrite Z.sub_0_r; reflexivity).
  split; [exact Hblk|]. split; [lia|]. split; [lia|].
  exists [], (skipn N j2).
  apply GzZrC2U.rw_cells_cb3. rewrite Esl'.
  assert (LF : length (zbytes (firstn N s1)) = N) by (unfold zbytes; rewrite map_length, firstn_length_le; lia).
  split; [split; [reflexivity| split; [rewrite LF, Z.sub_0_r; reflexivity| rewrite skipn_length; lia]]|].
  split.
  - cbn [app]. apply bytes_at_app. split; [exact Hz|]. rewrite LF.
    rewrite <- (firstn_skipn N j2) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb2].
    rewrite firstn_length_le in Hb2 by lia. exact Hb2.
  - replace (Z.of_nat (Z.to_nat 0 + (Z.to_nat (n - 0) + (length s1 - Z.to_nat n))))
      with (Z.of_nat (Z.to_nat 0 + (Z.to_nat (0 - 0) + (length s1 - Z.to_nat 0)))) by lia.
    exact Hw.
Qed.

Lemma gzrep_pass : forall (m m' : mem) (L : N -> option block) (p : Z) (g0 : gzst) (b : N) (s1 : list Z) (n : Z)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  gzrep PS DR IR m L p g0 -> gzrest PS DR IR m L p g0 pa ma ia oa -> gz_ranges g0 ->
  gz_in g0 = Some (b, s1) -> gz_in_live g0 = (0, 0) -> gz_bufs g0 = true -> gz_mode g0 = GZ_WRITE ->
  0 < n < 2^31 -> n <= zlen s1 ->
  bytes_at PS m ia (zbytes (firstn (Z.to_nat n) s1)) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono PS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g0) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) pa ma ia oa nx st jk hw ef rs fn ni no ao
                      pad1 pad2 zr1 zr2) ->
  gzrep PS DR IR m' L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)).
Proof.
  intros m m' L p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest Hr Ein Hlive Bf Hmd
         Hn Hns Hz L1 L2 L3 L4 WM Ha Hc.
  set (g1 := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) in *.
  destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
  destruct (Hbuf Bf) as [Hbi Hbo]. rewrite Ein, Hlive in Hbi. cbn [fst snd] in Hbi.
  apply (GzStateRebuildP.gzrep_rebuild PS DR IR m m' L p g0 g1 pa ma ia oa nx st jk hw ef rs fn ni no ao
           pad1 pad2 zr1 zr2 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep).
  - unfold GzStateRebuildP.gz_same_blocks, g1. cbn [gz_set_next_in gz_set_avail_in gz_self gz_path_blk gz_path gz_in
      gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
  - split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hst].
    intros _. split; [| exact Hbo].
    assert (El : gz_in_live g1 = (0, 0 + n)).
    { unfold gz_in_live, g1. cbn [gz_set_next_in gz_set_avail_in gz_next_in gz_avail_in].
      rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)). reflexivity. }
    change (gz_in g1) with (gz_in g0). rewrite El, Ein. cbn [fst snd]. rewrite Z.add_0_l.
    apply (buf_ok_widen m L b s1 ia n Hbi ltac:(lia) Hz).
  - revert Hr Hn. unfold gz_ranges, g1, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia.
  - intros E. exfalso. change (gz_bufs g1) with (gz_bufs g0) in E. congruence.
  - right. exact Hmd.
  - exact L1.
  - exact L2.
  - exact L3.
  - exact L4.
  - exact WM.
  - exact Ha.
  - exact Hc.
Qed.
