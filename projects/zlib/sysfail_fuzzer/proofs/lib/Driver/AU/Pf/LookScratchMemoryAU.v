(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzDpostSeqAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GlobalShadowAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookMallocReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLocpinXsysTopAU.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Fields.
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


  Lemma rejoin D T L R m st d lb lbl fk ra sp tp fc lo B self p frame m' W :
    112<=D -> Z.of_nat (cells_size frame)=112 ->
    pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) ->
    LibBlkMapA.ab3_addr self=p -> 248<=LibBlkMapA.ab3_size self ->
    Walk.glk_st_preAU p m R (bv_unsigned sp) lo frame -> munch W m m' ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lbl fk) lo (bv_unsigned sp) (fun a=>p<=a<p+248) W ->
    Walk.glk_st_postAU m m' (bv_unsigned sp) lo frame ->
    post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
    /\ pre D T L R m' st d lb lbl fk ra sp tp fc lo B /\ pin m' tp
    /\ Walk.glk_st_preAU p m' R (bv_unsigned sp) lo frame.
  Proof.
    intros depth size start loc member base cap raw change windows stacked.
    destruct raw as ((align & _ & region) & (_ & _ & _ & geom & fp) & apart & _).
    destruct stacked as (saved & valid & below & writable).
    pose proof start as [(heap & _ & _ & _ & _ & sys & _) (thread & _ & even & _ & _ & _ & _ & _ & budget & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
    assert (stack : stk psegsAUS m' lo (bv_unsigned sp)).
    { eapply (stk_merge psegsAUS m' lo (bv_unsigned sp-112) (bv_unsigned sp));[exact below| |lia].
      replace (bv_unsigned sp) with (bv_unsigned sp-112+Z.of_nat (cells_size frame)) at 2 by (rewrite size;ring).
      apply stk_of_rw_cells;exact saved. }
    assert (step : post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R).
    { apply (@GzDpostSeqAU.gz_call_post_wrA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)
        ltac:(apply C.gzc_aheap_wrA;try law) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI)
        ltac:(apply C.gzc_rauxv_wrA;try law) ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
        ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA
        ltac:(apply C.gzc_sys_wrA;try law) ltac:(apply C.gzc_errno_wrA;try law)
        D T L R m m' st d lb lbl fk ra sp tp fc lo B lo _ W start ltac:(lia) change writable windows valid stack). }
    split;[exact step|].
    assert (next : pre D T L R m' st d lb lbl fk ra sp tp fc lo B /\ pin m' tp).
    { eapply (GzDpostSeqAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
        (fun L=>H.aresv_ok L resv) AciLocaleSAU.LOCP_SAU).
      all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_sys_nextA|exact C.gzc_errno_nextA|
        exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|exact C.gzc_errno_zapartA|
        solve [apply C.gzc_locpin_apresA;law]|solve [apply Z.leb_le;reflexivity]|exact start|exact loc|exact step|
        exact even|exact budget|reflexivity|lia|idtac].
      intros a hit inside. rewrite thread in hit. unfold GzCallAU.gz_locale_fpA in hit.
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap member) as above.
      change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr self) in above.
      assert (V : bv_unsigned (wz C.gzc_RATPA)<=AddrAUS.img_hi) by (vm_compute;discriminate || reflexivity).
      assert (M : AciLocaleSAU.LOCP_SAU+48<=AddrAUS.img_hi) by (vm_compute;discriminate || reflexivity).
      lia. }
    split;[exact (proj1 next)|]. split;[exact (proj2 next)|].
    pose proof step as [(_ & _ & _ & _ & heap2 & _) _].
    destruct (LookMallocReturnAU.block _ _ _ _ _ self p heap2 member base cap region align) as [mapped coverage].
    exact (conj mapped (conj (conj saved (conj below (conj valid (conj geom fp)))) (conj apart coverage))).
  Qed.
End Fields.
