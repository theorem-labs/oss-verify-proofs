(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzStackDepthsSA GzRepsCA
  GzCallInstFkSA GzRclientInstSA GzRepsCKeepA GzVprintfSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AMallocTailI AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA AciRowsSA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintfPinA GzipPrintfHeadFrameA
  GzipPrintfHeadEntryA GzipPrintfAdvanceA GzipPrintfTailCutA GzipPrintfStallA GzipPrintfVacateA
  GzVprintfPhasesA GzVprintfTopLawsA GzVprintfDepthsA GlobalShadowA.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Module E := GzipPrintfHeadFrameA.
Module M := GzVprintfPhasesA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation cut := (GzVprintfSA.GZVACATE_TICKS_A+GzOpenS.GZERROR_TICKS).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Driver.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Ltac region := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
Local Ltac geometry := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA
  |solve [region]|solve [split;region]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
Local Notation ready law := (ltac:(eapply law;geometry)) (only parsing).

Local Definition native resv (comp:PinnedGzipCloseA.compress resv) :=
  GzipPrintfTailCutA.gzv_tail_okA (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L=>Heap.aresv_ok L resv) AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzRhinvCA.gz_rhinvCA (C.gzc_aclientA AI)
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA D.GZERROR_STACK_SA
    D.MEMSET_STACK_SA D.MEMCPY_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA (fun _ _=>True)
    D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA GzipPrintfFormats.format_result
    C.gzc_sys_pre_lawA (C.gzc_aheap_fp_lawA AI) C.gzc_errno_cell_lawA C.gzc_sys_pushA C.gzc_errno_pushA
    C.gzc_sys_nextA C.gzc_errno_nextA (C.gzc_aheap_wrA AI) (ready C.gzc_rauxv_wrA) (ready C.gzc_sched_wrA)
    (ready C.gzc_sys_wrA) (ready C.gzc_errno_wrA) (ready C.gzc_rt_wrA) (ready C.gzc_glob_wrA)
    (C.gzc_stksh_wrA AI) (ready C.gzc_locale_wrA) (C.gzc_apres_wr_lawA AI) (C.gzc_apres_transA AI)
    (C.gzc_apres_monoA AI) (C.gzc_apres_listA AI) (C.gzc_apres_shiftA AI) (C.gzc_aclient_stkshA AI)
    (C.gzc_aclient_heapA AI) C.gzc_xsys_off_stkshA (ready C.gzc_locpin_apresA) GzVprintfTopLawsA.gzv_top_locpin_xsysA
    C.gzc_errno_zapartA (C.gzc_aheap_off_xsysA AI) (C.gzc_aheap_id_eqA AI) GzipPrintfAdvanceA.guard_cells
    (ready GzRclientInstSA.gzc_apres_nonclientA) (fun m s cells=>SysCellsP.sys_cells_wf _ _ _ _ cells)
    (GzipPrintfVacateA.run resv comp) (C.gzc_aheap_below_lawA AI)
    (ltac:(apply GzipRuntimePinA.outside_heap;eapply C.gzc_aheap_off_localeA;geometry))
    (ready C.gzc_aheap_off_localeA) GzRepsCKeepA.gz_defrepCA_keepA GzRepsCKeepA.gz_infrepCA_keepA
    (ltac:(apply Z.leb_le;reflexivity)) eq_refl (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
    C.gzc_xsys_belowA (C.gzc_aheap_off_shadowA AI) (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI)
    (ready GzRclientInstSA.gzc_aclient_freshA) (GzCallInstFkSA.gzc_aheap_fk_apartA AI) AI
    (fun _ _ _ _ _ allocated=>allocated) AMallocTailI.AI_SA_tail8 (C.gzc_aheap_above_imgA AI)
    GzVprintfDepthsA.gzv_top_depthsA (GzipPrintfStallA.run resv GzipPrintfFormats.format_result).

Theorem run resv (comp:PinnedGzipCloseA.compress resv)
    ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn
    rax u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 u3 u4 u5 u6 F fy my sy dy bys gy Ry :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  E.state resv (fun h=>gz_size h<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
    fmt slots args r cut my sy dy bys gy fy Ry ->
  bv_unsigned e0=r -> 0<r -> r<gz_size gy -> M.gzv_inlive my dy bys gy r ->
  I.implMDA Ry (lift resv (fun hk=>GzPrintf_m.gzv_tail hk gy r) dy) sy
    (GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d)
    (M.gzv_msA 0x40c p rax sp gp tp u0 u1 u2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 x4 x6
       (wz (p+144)) (wz (shadow_of (p+144))) u3 u4 u5 u6 F fy my).
Proof.
  intros input original state result positive bounded live.
  pose proof input as (_ & _ & _ & _ & _ & ((old_rep & _) & old_owned) & _ & _ & [(old_heap & _) _] & _).
  pose proof state as (_ & _ & (_ & rep & _ & _ & owned) & _ & [(_ & _ & _ & _ & _ & _ & agree & _) _]
    & _ & _ & _ & _ & [(heap & _) (thread & _)] & _).
  eapply (native resv comp ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK
    p g lo B A VA fmt slots args ps r cn rax u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 u3 u4 u5 u6 F fy my sy dy bys gy Ry);
    [exact original| |exact input|exact state|exact result|exact positive|exact bounded|exact live].
  eapply GzipPrintfPinA.after_phase; [exact thread|exact old_heap|exact old_rep|exact old_owned|exact heap
    |exact rep|exact owned|exact agree|exact original].
Qed.
End Driver.
