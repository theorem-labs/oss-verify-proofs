(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzDpostSeqAU GzCallAU GzCallInstFkSAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GlobalShadowAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookMallocReturnAU LookBufferReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLocpinXsysTopAU.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Release := LookBufferReleaseAU.
Section Released.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
  Local Ltac covered := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Local Ltac law := first [solve [covered]|solve [split;covered]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].



  Lemma resume D T L R R' st st' d lb lbl fk ra sp tp fc lo B p id self b addr n m m' cells :
    112<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    LibBlkMapA.bmapA (DState.d_blocks d) lbl id=Some self -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> b<>Some id -> Release.pointer b d lbl addr n ->
    Walk.glk_st_preAU p m R (bv_unsigned sp) lo cells ->
    post D sp tp L R lb lbl fk (Release.window b addr n) lo m st' (Release.after b d) m' (Release.labels b d lbl) fc B R' ->
    rw_cells psegsAUS m' (bv_unsigned sp-112) cells ->
    let d' := Release.after b d in let lbl' := Release.labels b d lbl in
    pre D T L R' m' st' d' lb lbl' fk ra sp tp fc lo B /\ pin m' tp
    /\ LibBlkMapA.bmapA (DState.d_blocks d') lbl' id=Some self
    /\ Walk.glk_st_preAU p m' R' (bv_unsigned sp) lo cells
    /\ (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
        rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
  Proof.
    intros depth entry loc lookup base cap distinct pointed raw step saved d' lbl'.
    pose proof entry as [(heap & relation & unique & _ & _ & _ & _ & _ & floor & _)
      (thread & _ & even & _ & _ & _ & _ & _ & budget & _)].
    pose proof raw as ((aligned & _ & region) & (_ & _ & _ & geometry & _) & apart & _).
    assert (member : forall k, In k lbl -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lbl fk)).
    { intros k live;apply in_or_app;left;apply in_map;apply in_or_app;right;exact live. }
    pose proof (member self (LibBlkMapA.bmapA_In _ _ _ _ lookup)) as listed.
    assert (live : LibBlkMapA.bmapA (DState.d_blocks d') lbl' id=Some self).
    { unfold d',lbl'. destruct b as [outb|];[|exact lookup].
      cbn [Release.labels Release.after DState.sd_blocks DState.d_blocks].
      rewrite LibBlkMapA.bmapA_rem;[exact lookup|exact unique|congruence|exact relation]. }
    assert (window : (forall x, p<=x<p+248 -> ~ Release.window b addr n x) /\
                     (forall x, Release.window b addr n x -> AddrAUS.img_hi<=x)).
    { destruct b as [outb|];[|unfold Release.window;tauto]. destruct pointed as (pid & at_out).
      pose proof (member _ (LibBlkMapA.bmapA_In _ _ _ _ at_out)) as out_list.
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap out_list) as out_min.
      change (AddrAUS.img_hi<=addr) in out_min. split;[|cbn [Release.window];intros;lia].
      assert (unique_ids : List.NoDup (map (fun k=>fst (fst k)) lbl)).
      { pose proof (H.AI_hb_ids AI _ _ _ _ _ heap) as ids.
        unfold GzCallAU.gz_blocksA in ids.
        assert (ap : forall x y, AB.hb_ids (x++y)=AB.hb_ids x++AB.hb_ids y)
          by (intros;unfold AB.hb_ids;apply flat_map_app).
        rewrite ap,GzCallInstFkSAU.gzc_hb_ids_mapA,map_app in ids.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_r _ _ ids)). }
      assert (different : GzCallAU.to_ablockS self<>GzCallAU.to_ablockS (pid,addr,n)).
      { intros same. assert (eq : self=(pid,addr,n)).
        { destruct self as [[selfpid x] len]. inversion same. reflexivity. }
        subst self. pose proof (GzFpKeepSAU.bmapA_inj _ _ _ _ _ relation unique unique_ids lookup at_out). congruence. }
      pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap listed out_list different) as apart_buffers.
      change (LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=addr \/ addr+n<=LibBlkMapA.ab3_addr self) in apart_buffers.
      intros x inside denied. change (addr<=x<addr+n) in denied. lia. }
    destruct window as [handle_window image_window].
    assert (next : pre D T L R' m' st' d' lb lbl' fk ra sp tp fc lo B /\ pin m' tp).
    { eapply (GzDpostSeqAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
        (fun L=>H.aresv_ok L resv) AciLocaleSAU.LOCP_SAU).
      all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_sys_nextA|exact C.gzc_errno_nextA|
        exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|exact C.gzc_errno_zapartA|solve [apply C.gzc_locpin_apresA;law]|solve [apply Z.leb_le;reflexivity]|
        exact entry|exact loc|exact step|exact even|solve [lia]|solve [unfold d';destruct b;cbn [Release.after];first [reflexivity|exact budget|lia]]|idtac].
      intros a hit freed. specialize (image_window _ freed). rewrite thread in hit. unfold GzCallAU.gz_locale_fpA in hit.
      assert (V : bv_unsigned (wz C.gzc_RATPA)<=AddrAUS.img_hi) by (vm_compute;discriminate || reflexivity).
      assert (M : AciLocaleSAU.LOCP_SAU+48<=AddrAUS.img_hi) by (vm_compute;discriminate || reflexivity).
      lia. }
    split;[exact (proj1 next)|]. split;[exact (proj2 next)|]. split;[exact live|].
    pose proof step as [(fpk & inv' & stack' & _ & heap' & _ & pres & _) _].
    assert (member' : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl' fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact (LibBlkMapA.bmapA_In _ _ _ _ live)).
    destruct (LookMallocReturnAU.block _ _ _ _ _ self p heap' member' base cap region aligned) as [mapped cover].
    split.
    - split;[exact mapped|]. split;[|exact (conj apart cover)].
      split;[exact saved|]. split.
      + destruct geometry as (room & _). apply (proj1 (stk_split psegsAUS _ lo (bv_unsigned sp-112) _ stack' ltac:(lia))).
      + split;[exact inv'|]. split;[exact geometry|].
        pose proof (proj1 next) as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & top & _)].
        destruct fp as (full & _ & image & _). split;[exact image|].
        eapply rng_sub;[exact full|destruct geometry;lia|lia].
    - intros a cs low high original.
      eapply (DrvAgree.rw_cells_magree psegsAUS (fun x=>p<=x<p+248));[|exact original|intros;lia].
      intros x range inside. eapply (C.gzc_apres_clientA AI _ _ _ _ _ x pres);[exact range| |].
      + right;right;left;exists (GzCallAU.to_ablockS self);split;[exact listed|].
        change (LibBlkMapA.ab3_addr self<=x<LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia.
      + intros [hit|statics];[exact (handle_window x inside hit)|]. rewrite thread in statics.
        pose proof (C.gzc_xsys_imgA x statics). pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (min & _).
        change (AB.AIMG_HI<=LibBlkMapA.ab3_addr self) in min;lia.
  Qed.
End Released.
