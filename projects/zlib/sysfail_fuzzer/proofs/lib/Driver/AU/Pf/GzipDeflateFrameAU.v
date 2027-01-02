(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.Pf.GzDeflCvPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzStateAU GzCallAU GzCallInstSAU GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipStreamWindowAU GzipDirectMemoryAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section Frame.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma listed_byte L R st LB LBL FK m m' sp X k x :
    let blocks := GzCallAU.gz_blocksA LB LBL FK in
    Heap.AHEAP AI L R st blocks m ->
    GzCallInstSAU.gzc_apresA AI blocks sp (fun x => X x \/
      GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
        (wa GzCallInstSAU.gzc_RATPA) x) m m' ->
    In k LBL -> ab3_addr k <= x < ab3_addr k+ab3_size k -> ~ X x ->
    m' (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None).
  Proof.
    intros blocks heap frame listed range off.
    assert (live : In (GzCallAU.to_ablockS k) blocks).
    { apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    pose proof (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap live) as (lower & _ & upper).
    pose proof (@ATOP_hi rc) as high.
    apply frame.
    - destruct k as [[ptr a] n]. change (0 <= a) in lower. change (a+n <= ATOP) in upper.
      change (a <= x < a+n) in range. lia.
    - exact (GzCallInstSAU.gzc_aclient_heapA AI blocks sp x k live range).
    - intros [bad|system]; [exact (off bad)|].
      apply (GzCallInstSAU.gzc_aheap_off_xsysA AI L R st blocks m (GzCallAU.to_ablockS k) x heap live); [|exact system].
      destruct k as [[ptr a] n]. exact range.
  Qed.

  Lemma listed_cells L R st LB LBL FK m m' sp X k a cs :
    let blocks := GzCallAU.gz_blocksA LB LBL FK in
    Heap.AHEAP AI L R st blocks m ->
    GzCallInstSAU.gzc_apresA AI blocks sp (fun x => X x \/
      GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
        (wa GzCallInstSAU.gzc_RATPA) x) m m' ->
    In k LBL -> ab3_addr k <= a -> a+Z.of_nat (cells_size cs) <= ab3_addr k+ab3_size k ->
    (forall x, a <= x < a+Z.of_nat (cells_size cs) -> ~ X x) ->
    rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs.
  Proof.
    intros blocks allocated frame listed first last off [[valid bytes] (lower & upper & writable)].
    assert (keep : forall x, a <= x < a+Z.of_nat (cells_size cs) ->
      m' (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None)).
    { intros x range. eapply (listed_byte L R st LB LBL FK m m' sp X k x allocated frame listed); [lia|now apply off]. }
    split; [split; [exact valid|]|].
    - apply (GzStateAU.bytes_at_agreeA _ m _ _ _ bytes). intros i hi.
      rewrite (cells_bytes_length cs valid) in hi. apply (proj1 (keep (a+Z.of_nat i) ltac:(lia))).
    - split; [exact lower|]. split; [exact upper|]. intros i hi.
      apply (proj2 (keep (a+i) ltac:(lia))), writable. exact hi.
  Qed.

  Lemma listed_shadow L R st L' R' st' lb lbl fk m m' k n :
    let blocks := GzCallAU.gz_blocksA lb lbl fk in
    Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' ->
    In k lbl -> n <= ab3_size k -> GzStateAU.blk_shA m (ab3_addr k) n -> GzStateAU.blk_shA m' (ab3_addr k) n.
  Proof.
    intros blocks heap heap' listed fits sh.
    assert (live : In (GzCallAU.to_ablockS k) blocks).
    { apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    destruct (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ _ _ k heap heap' live) as (positive & same).
    pose proof (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap live) as (base & _).
    destruct k as [[ptr a] len]. change (0 <= a) in base.
    eapply GzStateAU.blk_shA_agree; [exact base|exact sh|apply same; lia|].
    intros x range. apply same. lia.
  Qed.

  Lemma stream_padding L R st lb lbl fk m k p :
    let blocks := GzCallAU.gz_blocksA lb lbl fk in
    Heap.AHEAP AI L R st blocks m -> In k lbl -> ab3_addr k = p -> 248 <= ab3_size k ->
    exists z1 z2, rw_cells psegsAUS m (p+148) [CB 12 z1] /\ rw_cells psegsAUS m (p+172) [CB 76 z2].
  Proof.
    intros blocks heap listed addr size. subst p.
    assert (live : In (GzCallAU.to_ablockS k) blocks).
    { apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    pose proof (GzipStreamWindowAU.buffer_location L R st blocks m k heap live) as (above & _).
    destruct k as [[ptr a] n]. cbn [ab3_addr ab3_size fst snd] in size,above |- *.
    destruct (Heap.AI_block AI L R st blocks m ptr a n heap live) as (_ & _ & _ & _ & _ & writable & _).
    assert (padding : forall off len, 0 <= off -> off+Z.of_nat len <= n ->
      exists bs, rw_cells psegsAUS m (a+off) [CB len bs]).
    { intros off len valid fits.
      pose proof (InitMem.wr_at_sub psegsAUS m a n (a+off) (Z.of_nat len) writable ltac:(lia) ltac:(lia))
        as (lower & upper & wr).
      set (x := a+off) in *.
      assert (window : Frame.stk psegsAUS m x (x+Z.of_nat len)).
      { split; [exact lower|]. split; [exact upper|]. intros addr interval.
        specialize (wr (addr-x) ltac:(lia)). replace (x+(addr-x)) with addr in wr by lia.
        split; [exact wr|]. rewrite ref_wview_overlay in wr by (rewrite wa_unsigned by lia; unfold x in *; lia).
        rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; unfold x in *; lia).
        destruct (m (wa addr)); [eauto|contradiction]. }
      destruct (Frame.stk_carve psegsAUS m x (x+Z.of_nat len) len window ltac:(lia)) as (_ & bs & cells).
      replace (x+Z.of_nat len-Z.of_nat len) with x in cells by ring. now exists bs. }
    destruct (padding 148 12%nat ltac:(lia) ltac:(lia)) as (z1 & h1).
    destruct (padding 172 76%nat ltac:(lia) ltac:(lia)) as (z2 & h2).
    exists z1,z2. exact (conj h1 h2).
  Qed.

  Lemma window_ranges map p ds outp cap x :
    GzDeflCvSAU.gzd_cv_winA map (p+136) ds outp cap x ->
    p+136 <= x < p+248 \/
    (exists i t, In i (gz_def_blks ds) /\ map i = Some t /\ ab3_addr t <= x < ab3_addr t+ab3_size t) \/
    outp <= x < outp+cap.
  Proof.
    intros win. unfold GzDeflCvSAU.gzd_cv_winA in win. apply GzDeflCvPfA.dcv_app_inA in win as [strm|out].
    - apply GzDeflCvPfA.dcv_strm_inA in strm as [here|other]; [left; lia|now right; left].
    - cbn [MemRel.in_franges] in out. destruct out as [inside|[]]. now right; right.
  Qed.

  Lemma window_in_handle map p g z ds b os k q cap :
    gz_apartA map g p -> blk_isA map (gz_self g) p 248 ->
    gz_strm g = GzDef z ds -> gz_out g = Some (b,os) -> map b = Some k ->
    0 <= q -> q+cap <= ab3_size k ->
    forall x, GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) cap x -> gzfpA map p g x.
  Proof.
    intros apart self stream output found start end_ x win.
    assert (owned : forall i t, In i (GzStateP.gz_owned g) -> map i = Some t ->
      ab3_addr t <= x < ab3_addr t+ab3_size t -> gzfpA map p g x).
    { intros i t member mapped inside. right. exists i,t.
      exact (conj (or_intror member) (conj (GzStateAU.owned_not_selfA map g p i apart self member) (conj mapped inside))). }
    destruct (window_ranges _ _ _ _ _ _ win) as [at_state|[(i & t & member & mapped & inside)|out]].
    - left. lia.
    - apply (owned i t); [apply GzStateP.in_owned_strm; now rewrite stream|exact mapped|exact inside].
    - exact (owned b k (GzStateP.in_owned_out g b os output) found ltac:(lia)).
  Qed.

  Lemma kept_windows L R st lb lbl fk m map g p z ds b os k q cap :
    let X := GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) cap in
    gz_in_heapA map g lbl -> Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m ->
    gz_apartA map g p -> blk_isA map (gz_self g) p 248 ->
    gz_strm g = GzDef z ds -> gz_out g = Some (b,os) -> map b = Some k ->
    0 <= q <= ab3_size k -> q+cap <= ab3_size k ->
    (forall x, p <= x < p+136 -> ~ X x) /\
    (forall i t, In i (GzStateP.gz_owned g) -> ~In i (gz_strm_blks (gz_strm g)) ->
      i <> b -> map i = Some t -> forall x, ab3_addr t <= x < ab3_addr t+ab3_size t -> ~ X x) /\
    (forall x, ab3_addr k <= x < ab3_addr k+q -> ~ X x).
  Proof.
    intros X ownership heap apart self stream output found q0 bound.
    pose proof (GzStateP.in_owned_out g b os output) as owned_out.
    assert (ds_owned : forall i, In i (gz_def_blks ds) -> In i (GzStateP.gz_owned g)).
    { intros i member. apply GzStateP.in_owned_strm. now rewrite stream. }
    split.
    - intros x range bad. destruct (window_ranges map p ds (ab3_addr k+q) cap x bad) as [at_state|[(i & t & ds_i & lookup & in_t)|in_out]].
      + lia.
      + destruct (apart i t (ds_owned i ds_i) lookup); lia.
      + destruct (apart b k owned_out found); lia.
    - split.
      + intros i t owned outside ne lookup x range bad.
        destruct (window_ranges map p ds (ab3_addr k+q) cap x bad) as [at_state|[(j & v & ds_j & mapped & in_v)|in_out]].
        * destruct (apart i t owned lookup); lia.
        * assert (neq : i <> j) by (intros ->; apply outside; rewrite stream; exact ds_j).
          destruct (GzipStreamWindowAU.listed_gap L R st lb lbl fk m map g i j t v ownership heap
            (or_intror owned) (or_intror (ds_owned j ds_j)) neq lookup mapped); lia.
        * destruct (GzipStreamWindowAU.listed_gap L R st lb lbl fk m map g i b t k ownership heap
            (or_intror owned) (or_intror owned_out) ne lookup found); lia.
      + intros x range bad. unfold X,GzDeflCvSAU.gzd_cv_winA in bad.
        apply GzDeflCvPfA.dcv_app_inA in bad as [strm|out].
        * eapply (GzipStreamWindowAU.buffer_misses_stream L R st lb lbl fk m map g p z ds b k os 0 q
            ownership heap self stream (or_intror output) found ltac:(lia)); [| |exact strm].
          -- lia.
          -- lia.
        * cbn [MemRel.in_franges] in out. destruct out as [inside|[]]. lia.
  Qed.
End Frame.
