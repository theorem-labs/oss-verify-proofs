(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroModelL GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallAU GzWriteSAU GzStateRewinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU GzLeafStateAU GzLeafKeepAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzZeroRepSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation wmono := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

Lemma rw_cells_nthZ : forall (m : mem) A (cs : list cell) (k : nat) (c : cell),
  nth_error cs k = Some c -> rw_cells psegsAUS m A cs ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros m A cs k c E [[Hwf Hb] Hw].
  destruct (nth_error_split cs k c E) as (l1 & l2 & Ecs & Hl1). subst cs.
  rewrite <- Hl1, firstn_app_exact.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [Wc W2]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact W1.
  split; [split; [cbn [cells_wf]; split; [exact Wc| exact I]|]|].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - rewrite cells_size_app in Hw. cbn [cells_size] in Hw |- *.
    apply (InitMem.wr_at_sub psegsAUS m A _ _ _ Hw); lia.
Qed.

 
Lemma gz_cells_niZ : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsAUS m (p + 136)
    [GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H L1 L2.
  pose proof (rw_cells_nthZ m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26
                (GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))) eq_refl H) as H'.
  replace (Z.of_nat (cells_size (firstn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2
                                               zr1 zr2))))
    with 136 in H' by reflexivity.
  exact H'.
Qed.

Section GzZeroRep2SAU.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GZA_INFREP_HEAP_FRAME gz_infrep.
  #[local] Notation repA := (gzrepA gz_defrep gz_infrep).
  #[local] Notation restA := (gzrestA gz_defrep gz_infrep).
  #[local] Notation whA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).

  Lemma gzrepA_zupdZ : forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (n : Z)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    repA m L p g -> restA m L p g pa ma ia oa -> gz_ranges g ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_mode g = GZ_WRITE ->
    0 <= n - gz_avail_in g <= gz_skip g ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' -> gz_stw_keepA L p g m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (GzZeroModelL.zupd n g) pa ma ia oa nx st jk hw ef rs fn ni no ao
                              pad1 pad2 zr1 zr2) ->
    repA m' L p (GzZeroModelL.zupd n g).
  Proof.
    intros m m' L p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest Hr Hbf Hmd Hk
           L1 L2 L3 L4 WM Ha Hc.
    apply (gzrepA_rebuild gz_defrep gz_infrep m m' L p g (GzZeroModelL.zupd n g) pa ma ia oa nx st jk hw ef rs fn
             ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep).
    - unfold GzStateRebuildP.gz_same_blocks, GzZeroModelL.zupd. cbn [gz_set_skip gz_set_pos gz_self gz_path_blk gz_path
        gz_in gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
    - exact Hrest.
    - unfold GzZeroModelL.zupd. exact (GzZeroModelL.ranges_zupd g (n - gz_avail_in g) Hr Hk).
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

  Lemma gzrepA_failZ : forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    repA m L p g -> restA m L p g pa ma ia oa -> gz_ranges g ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_mode g = GZ_WRITE ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' -> gz_stw_keepA L p g m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) pa ma ia oa nx st jk
                              hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
    repA m' L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
  Proof.
    intros m m' L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest Hr Hbf Hmd
           L1 L2 L3 L4 WM Ha Hc.
    set (g2 := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) in *.
    apply (gzrepA_rebuild gz_defrep gz_infrep m m' L p g g2 pa ma ia oa nx st jk hw ef rs fn
             ia no ao pad1 pad2 zr1 zr2 FDH FIH Hrep).
    - unfold GzStateRebuildP.gz_same_blocks, g2. cbn [gz_set_next_in gz_set_avail_in gz_self gz_path_blk gz_path
        gz_in gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
    - destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
      split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hst].
      intros Bf. destruct (Hbuf Bf) as [Hbi Hbo]. split; [| exact Hbo].
      assert (El : gz_in_live g2 = (0, 0)) by (unfold gz_in_live, g2; reflexivity).
      change (gz_in g2) with (gz_in g). rewrite El. cbn [fst snd].
      exact (GzStateRewinAU.buf_okA_empty m L _ _ _ _ Hbi).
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

  Lemma zwhA_pass : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g0 : gzst) (b : N) (s1 : list Z) (n : Z)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    whA m d LBL p g0 -> restA m (Lof d LBL) p g0 pa ma ia oa -> gz_ranges g0 ->
    gz_in g0 = Some (b, s1) -> gz_in_live g0 = (0, 0) -> GzStateP.gz_bufs g0 = true -> gz_size g0 <> 0 ->
    0 < n < 2^31 -> n <= gz_size g0 ->
    bytes_at psegsAUS m ia (GzStateP.zbytes (firstn (Z.to_nat n) s1)) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' -> gz_stw_keepA (Lof d LBL) p g0 m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) pa ma ia oa nx st jk
                              hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    whA m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)).
  Proof.
    intros m m' d LBL p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
           (Hmd & Hrep & Hhv & [W _] & HIH) Hrest Hr Ein Hlive Bf Hs0 Hn Hns Hz L1 L2 L3 L4 WM Ha Hc.
    pose proof W as [W0 WX].
    pose proof W0 as W'. unfold gz_wok in W'. destruct W' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 Hs0) as (Esw & (b0 & bs0 & Ei0 & Hz0 & _) & _).
    rewrite Ein in Ei0. injection Ei0 as <- <-.
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein, Hlive in Hbi. destruct Hbi as ((k & Ek & Eka & _) & _).
    split; [exact Hmd|].
    split.
    { apply (GzZeroRepSAU.gzrepA_passZ gz_defrep gz_infrep m m' (Lof d LBL) p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn
               ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hrest Hr Ein Hlive Bf Hmd Hn); try assumption.
      unfold zlen in *. lia. }
    split; [exact Hhv|].
    split.
    { split.
      - split; [exact (GzZeroModelL.wok_pass g0 n W0 Hs0 ltac:(lia))|].
        exact (GzCompRunPf.wokx_frame g0 _ eq_refl eq_refl eq_refl eq_refl WX).
      - intros _. exists b, s1, k. split; [exact Ein|]. split; [exact Ek|].
        pose proof (gz_cells_niZ m' p _ pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc L1 L2) as H136.
        cbn [gz_set_next_in gz_set_avail_in gz_avail_in gz_next_in] in H136 |- *.
        rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)) in H136. rewrite Eka. exact H136. }
    exact HIH.
  Qed.

  Lemma zwhA_zupd : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) (n : Z)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    whA m d LBL p g -> restA m (Lof d LBL) p g pa ma ia oa -> gz_ranges g ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    0 <= n - gz_avail_in g <= gz_skip g ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' -> gz_stw_keepA (Lof d LBL) p g m m' ->
    (forall a, p + 136 <= a < p + 144 -> m' (wa a) = m (wa a)) ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (GzZeroModelL.zupd n g) pa ma ia oa nx st jk hw ef rs fn ni no ao
                              pad1 pad2 zr1 zr2) ->
    whA m' d LBL p (GzZeroModelL.zupd n g).
  Proof.
    intros m m' d LBL p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
           (Hmd & Hrep & Hhv & [[W WX] H136] & HIH) Hrest Hr Hbf Hk L1 L2 L3 L4 WM Ha H136k Hc.
    split; [exact Hmd|].
    split; [exact (gzrepA_zupdZ m m' (Lof d LBL) p g n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                     Hrep Hrest Hr Hbf Hmd Hk L1 L2 L3 L4 WM Ha Hc)|].
    split; [exact Hhv|].
    split.
    { split.
      - split; [exact (GzZeroModelL.wok_zupd g n W Hk)|].
        exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
      - intros Hs. destruct (H136 Hs) as (b & s & k & Ein & Ek & Hc136).
        exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
        apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ Hc136 WM). intros a Har. apply H136k.
        cbn [cells_size csize GzStateP.c8] in Har. lia. }
    exact HIH.
  Qed.

  Lemma zwhA_fail : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b : N) (s : list Z),
    whA m d LBL p g -> restA m (Lof d LBL) p g pa ma ia oa -> gz_ranges g ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) -> gz_size g <> 0 -> GzStateP.gz_bufs g = true ->
    gz_in g = Some (b, s) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' -> gz_stw_keepA (Lof d LBL) p g m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) pa ma ia oa nx st jk
                              hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
    whA m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
  Proof.
    intros m m' d LBL p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 b s
           (Hmd & Hrep & Hhv & [[W WX] _] & HIH) Hrest Hr Hbf Hs0 Bf Ein L1 L2 L3 L4 WM Ha Hc.
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein in Hbi. destruct Hbi as ((k & Ek & Eka & _) & _).
    split; [exact Hmd|].
    split; [exact (gzrepA_failZ m m' (Lof d LBL) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                     Hrep Hrest Hr Hbf Hmd L1 L2 L3 L4 WM Ha Hc)|].
    split; [exact Hhv|].
    split.
    { split.
      - split; [exact (GzZeroModelL.wok_fail g W Hs0)|].
        exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
      - intros _. exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
        pose proof (gz_cells_niZ m' p _ pa ma ia oa nx st jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2 Hc L1 L2) as H136.
        cbn [gz_set_next_in gz_set_avail_in gz_avail_in gz_next_in Z.eqb GzStateP.gz_ptr_val] in H136 |- *.
        rewrite Eka, Z.add_0_r. exact H136. }
    exact HIH.
  Qed.
End GzZeroRep2SAU.
