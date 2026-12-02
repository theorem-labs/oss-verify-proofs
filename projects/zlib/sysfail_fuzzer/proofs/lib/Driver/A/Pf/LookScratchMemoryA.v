(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzDpostSeqA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookMallocReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfTopLawsA.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Fields.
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


  Lemma rejoin D T L R m st d lb lbl fk ra sp tp fc lo B self p frame m' W :
    96<=D -> Z.of_nat (cells_size frame)=96 ->
    pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk) ->
    LibBlkMapA.ab3_addr self=p -> 248<=LibBlkMapA.ab3_size self ->
    Walk.glk_st_preA p m R (bv_unsigned sp) lo frame -> munch W m m' ->
    GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA lb lbl fk) lo (bv_unsigned sp) (fun a=>p<=a<p+248) W ->
    Walk.glk_st_postA m m' (bv_unsigned sp) lo frame ->
    post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
    /\ pre D T L R m' st d lb lbl fk ra sp tp fc lo B /\ pin m' tp
    /\ Walk.glk_st_preA p m' R (bv_unsigned sp) lo frame.
  Proof.
    intros depth size start loc member base cap raw change windows stacked.
    destruct raw as ((align & _ & region) & (_ & _ & _ & geom & fp) & apart & _).
    destruct stacked as (saved & valid & below & writable).
    pose proof start as [(heap & _ & _ & _ & _ & sys & _) (thread & _ & even & _ & _ & _ & _ & _ & budget & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
    assert (stack : stk psegsAS m' lo (bv_unsigned sp)).
    { eapply (stk_merge psegsAS m' lo (bv_unsigned sp-96) (bv_unsigned sp));[exact below| |lia].
      replace (bv_unsigned sp) with (bv_unsigned sp-96+Z.of_nat (cells_size frame)) at 2 by (rewrite size;ring).
      apply stk_of_rw_cells;exact saved. }
    assert (step : post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R).
    { apply (@GzDpostSeqA.gz_call_post_wrA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)
        ltac:(apply C.gzc_aheap_wrA;try law) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI)
        ltac:(apply C.gzc_rauxv_wrA;try law) ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
        ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA
        ltac:(apply C.gzc_sys_wrA;try law) ltac:(apply C.gzc_errno_wrA;try law)
        D T L R m m' st d lb lbl fk ra sp tp fc lo B lo _ W start ltac:(lia) change writable windows valid stack). }
    split;[exact step|].
    assert (next : pre D T L R m' st d lb lbl fk ra sp tp fc lo B /\ pin m' tp).
    { eapply (GzDpostSeqA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
        (fun L=>H.aresv_ok L resv) AciLocaleSA.LOCP_SA).
      all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_sys_nextA|exact C.gzc_errno_nextA|
        exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|exact C.gzc_errno_zapartA|
        solve [apply C.gzc_locpin_apresA;law]|solve [apply Z.leb_le;reflexivity]|exact start|exact loc|exact step|
        exact even|exact budget|reflexivity|lia|idtac].
      intros a hit inside. rewrite thread in hit. unfold GzCallA.gz_locale_fpA in hit.
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap member) as above.
      change (AddrAS.img_hi<=LibBlkMapA.ab3_addr self) in above.
      assert (V : bv_unsigned (wz C.gzc_RATPA)<=AddrAS.img_hi) by (vm_compute;discriminate || reflexivity).
      assert (M : AciLocaleSA.LOCP_SA+48<=AddrAS.img_hi) by (vm_compute;discriminate || reflexivity).
      lia. }
    split;[exact (proj1 next)|]. split;[exact (proj2 next)|].
    pose proof step as [(_ & _ & _ & _ & heap2 & _) _].
    destruct (LookMallocReturnA.block _ _ _ _ _ self p heap2 member base cap region align) as [mapped coverage].
    exact (conj mapped (conj (conj saved (conj below (conj valid (conj geom fp)))) (conj apart coverage))).
  Qed.
End Fields.
