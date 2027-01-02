(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzDpostSeqA GzCallA GzCallInstFkSA GzFpKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookMallocReturnA LookBufferReleaseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfTopLawsA.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Release := LookBufferReleaseA.
Section Released.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
  Local Ltac covered := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
  Local Ltac law := first [solve [covered]|solve [split;covered]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].



  Lemma resume D T L R R' st st' d lb lbl fk ra sp tp fc lo B p id self b addr n m m' cells :
    96<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    LibBlkMapA.bmapA (DState.d_blocks d) lbl id=Some self -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> b<>Some id -> Release.pointer b d lbl addr n ->
    Walk.glk_st_preA p m R (bv_unsigned sp) lo cells ->
    post D sp tp L R lb lbl fk (Release.window b addr n) lo m st' (Release.after b d) m' (Release.labels b d lbl) fc B R' ->
    rw_cells psegsAS m' (bv_unsigned sp-96) cells ->
    let d' := Release.after b d in let lbl' := Release.labels b d lbl in
    pre D T L R' m' st' d' lb lbl' fk ra sp tp fc lo B /\ pin m' tp
    /\ LibBlkMapA.bmapA (DState.d_blocks d') lbl' id=Some self
    /\ Walk.glk_st_preA p m' R' (bv_unsigned sp) lo cells
    /\ (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
        rw_cells psegsAS m a cs -> rw_cells psegsAS m' a cs).
  Proof.
    intros depth entry loc lookup base cap distinct pointed raw step saved d' lbl'.
    pose proof entry as [(heap & relation & unique & _ & _ & _ & _ & _ & floor & _)
      (thread & _ & even & _ & _ & _ & _ & _ & budget & _)].
    pose proof raw as ((aligned & _ & region) & (_ & _ & _ & geometry & _) & apart & _).
    assert (member : forall k, In k lbl -> In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lbl fk)).
    { intros k live;apply in_or_app;left;apply in_map;apply in_or_app;right;exact live. }
    pose proof (member self (LibBlkMapA.bmapA_In _ _ _ _ lookup)) as listed.
    assert (live : LibBlkMapA.bmapA (DState.d_blocks d') lbl' id=Some self).
    { unfold d',lbl'. destruct b as [outb|];[|exact lookup].
      cbn [Release.labels Release.after DState.sd_blocks DState.d_blocks].
      rewrite LibBlkMapA.bmapA_rem;[exact lookup|exact unique|congruence|exact relation]. }
    assert (window : (forall x, p<=x<p+248 -> ~ Release.window b addr n x) /\
                     (forall x, Release.window b addr n x -> AddrAS.img_hi<=x)).
    { destruct b as [outb|];[|unfold Release.window;tauto]. destruct pointed as (pid & at_out).
      pose proof (member _ (LibBlkMapA.bmapA_In _ _ _ _ at_out)) as out_list.
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap out_list) as out_min.
      change (AddrAS.img_hi<=addr) in out_min. split;[|cbn [Release.window];intros;lia].
      assert (unique_ids : List.NoDup (map (fun k=>fst (fst k)) lbl)).
      { pose proof (H.AI_hb_ids AI _ _ _ _ _ heap) as ids.
        unfold GzCallA.gz_blocksA in ids.
        assert (ap : forall x y, AB.hb_ids (x++y)=AB.hb_ids x++AB.hb_ids y)
          by (intros;unfold AB.hb_ids;apply flat_map_app).
        rewrite ap,GzCallInstFkSA.gzc_hb_ids_mapA,map_app in ids.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_r _ _ ids)). }
      assert (different : GzCallA.to_ablockS self<>GzCallA.to_ablockS (pid,addr,n)).
      { intros same. assert (eq : self=(pid,addr,n)).
        { destruct self as [[selfpid x] len]. inversion same. reflexivity. }
        subst self. pose proof (GzFpKeepSA.bmapA_inj _ _ _ _ _ relation unique unique_ids lookup at_out). congruence. }
      pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap listed out_list different) as apart_buffers.
      change (LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=addr \/ addr+n<=LibBlkMapA.ab3_addr self) in apart_buffers.
      intros x inside denied. change (addr<=x<addr+n) in denied. lia. }
    destruct window as [handle_window image_window].
    assert (next : pre D T L R' m' st' d' lb lbl' fk ra sp tp fc lo B /\ pin m' tp).
    { eapply (GzDpostSeqA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
        (fun L=>H.aresv_ok L resv) AciLocaleSA.LOCP_SA).
      all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_sys_nextA|exact C.gzc_errno_nextA|
        exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|exact C.gzc_errno_zapartA|solve [apply C.gzc_locpin_apresA;law]|solve [apply Z.leb_le;reflexivity]|
        exact entry|exact loc|exact step|exact even|solve [lia]|solve [unfold d';destruct b;cbn [Release.after];first [reflexivity|exact budget|lia]]|idtac].
      intros a hit freed. specialize (image_window _ freed). rewrite thread in hit. unfold GzCallA.gz_locale_fpA in hit.
      assert (V : bv_unsigned (wz C.gzc_RATPA)<=AddrAS.img_hi) by (vm_compute;discriminate || reflexivity).
      assert (M : AciLocaleSA.LOCP_SA+48<=AddrAS.img_hi) by (vm_compute;discriminate || reflexivity).
      lia. }
    split;[exact (proj1 next)|]. split;[exact (proj2 next)|]. split;[exact live|].
    pose proof step as [(fpk & inv' & stack' & _ & heap' & _ & pres & _) _].
    assert (member' : In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl' fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact (LibBlkMapA.bmapA_In _ _ _ _ live)).
    destruct (LookMallocReturnA.block _ _ _ _ _ self p heap' member' base cap region aligned) as [mapped cover].
    split.
    - split;[exact mapped|]. split;[|exact (conj apart cover)].
      split;[exact saved|]. split.
      + destruct geometry as (room & _). apply (proj1 (stk_split psegsAS _ lo (bv_unsigned sp-96) _ stack' ltac:(lia))).
      + split;[exact inv'|]. split;[exact geometry|].
        pose proof (proj1 next) as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & top & _)].
        destruct fp as (full & _ & image & _). split;[exact image|].
        eapply rng_sub;[exact full|destruct geometry;lia|lia].
    - intros a cs low high original.
      eapply (DrvAgree.rw_cells_magree psegsAS (fun x=>p<=x<p+248));[|exact original|intros;lia].
      intros x range inside. eapply (C.gzc_apres_clientA AI _ _ _ _ _ x pres);[exact range| |].
      + right;right;left;exists (GzCallA.to_ablockS self);split;[exact listed|].
        change (LibBlkMapA.ab3_addr self<=x<LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia.
      + intros [hit|statics];[exact (handle_window x inside hit)|]. rewrite thread in statics.
        pose proof (C.gzc_xsys_imgA x statics). pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (min & _).
        change (AB.AIMG_HI<=LibBlkMapA.ab3_addr self) in min;lia.
  Qed.
End Released.
