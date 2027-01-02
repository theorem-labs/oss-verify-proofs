(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ACntKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU
  GzCallInstFkSAU GzRclientInstSAU GzRepsCKeepAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AMallocTailI AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintfPinAU GzipPrintfHeadFrameAU
  GzipPrintfHeadEntryAU GzipPrintfAdvanceAU GzipPrintfTailCutAU GzipPrintfStallAU GzipPrintfVacateAU
  GzVprintfPhasesAU GzLocpinXsysTopAU GzVprintfDepthsAU GlobalShadowAU.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Module E := GzipPrintfHeadFrameAU.
Module M := GzVprintfPhasesAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation cut := (GzVprintfSAU.GZVACATE_TICKS_A+GzOpenS.GZERROR_TICKS).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Driver.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
Local Ltac geometry := first [exact ACntKeepSAU.AI_SA_tp16|exact GlobalShadowAU.gs_frame_AI_SA
  |solve [region]|solve [split;region]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
Local Notation ready law := (ltac:(eapply law;geometry)) (only parsing).

Local Definition native resv (comp:PinnedGzipCloseAU.compress resv) :=
  GzipPrintfTailCutAU.gzv_tail_okA (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>Heap.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzRhinvCAU.gz_rhinvCA (C.gzc_aclientA AI)
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA
    D.MEMSET_STACK_SA D.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA (fun _ _=>True)
    D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA GzipPrintfFormats.format_result
    C.gzc_sys_pre_lawA (C.gzc_aheap_fp_lawA AI) C.gzc_errno_cell_lawA C.gzc_sys_pushA C.gzc_errno_pushA
    C.gzc_sys_nextA C.gzc_errno_nextA (C.gzc_aheap_wrA AI) (ready C.gzc_rauxv_wrA) (ready C.gzc_sched_wrA)
    (ready C.gzc_sys_wrA) (ready C.gzc_errno_wrA) (ready C.gzc_rt_wrA) (ready C.gzc_glob_wrA)
    (C.gzc_stksh_wrA AI) (ready C.gzc_locale_wrA) (C.gzc_apres_wr_lawA AI) (C.gzc_apres_transA AI)
    (C.gzc_apres_monoA AI) (C.gzc_apres_listA AI) (C.gzc_apres_shiftA AI) (C.gzc_aclient_stkshA AI)
    (C.gzc_aclient_heapA AI) C.gzc_xsys_off_stkshA (ready C.gzc_locpin_apresA) GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
    C.gzc_errno_zapartA (C.gzc_aheap_off_xsysA AI) (C.gzc_aheap_id_eqA AI) GzipPrintfAdvanceAU.guard_cells
    (ready GzRclientInstSAU.gzc_apres_nonclientA) (fun m s cells=>SysCellsP.sys_cells_wf _ _ _ _ cells)
    (GzipPrintfVacateAU.run resv comp) (C.gzc_aheap_below_lawA AI)
    (ltac:(apply GzipRuntimePinAU.outside_heap;eapply C.gzc_aheap_off_localeA;geometry))
    (ready C.gzc_aheap_off_localeA) GzRepsCKeepAU.gz_defrepCA_keepA GzRepsCKeepAU.gz_infrepCA_keepA
    (ltac:(apply Z.leb_le;reflexivity)) eq_refl (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
    C.gzc_xsys_belowA (C.gzc_aheap_off_shadowA AI) (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI)
    (ready GzRclientInstSAU.gzc_aclient_freshA) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) AI
    (fun _ _ _ _ _ allocated=>allocated) AMallocTailI.AI_SA_tail8 (C.gzc_aheap_above_imgA AI)
    GzVprintfDepthsAU.gzv_top_depthsA (GzipPrintfStallAU.run resv GzipPrintfFormats.format_result).

Theorem run resv (comp:PinnedGzipCloseAU.compress resv)
    ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn
    rax u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 u3 u4 u5 u6 F fy my sy dy bys gy Ry :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  E.state resv (fun h=>gz_size h<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
    fmt slots args r cut my sy dy bys gy fy Ry ->
  M.gzv_saved_avail my sp p -> bv_unsigned e0=r -> 0<r -> r<gz_size gy -> M.gzv_inlive my dy bys gy r ->
  I.implMDA Ry (lift resv (fun hk=>GzPrintf_m.gzv_tail hk gy r) dy) sy
    (GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d)
    (M.gzv_msA 0x470 p rax sp gp tp u0 u1 u2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 (wz (shadow_of (p+144))) x6
       x4 (wz (shadow_of (p+136))) u3 u4 u5 u6 F fy my).
Proof.
  intros input original state saved result positive bounded live.
  pose proof input as (_ & _ & _ & _ & _ & ((old_rep & _) & old_owned) & _ & _ & [(old_heap & _) _] & _).
  pose proof state as (_ & _ & (_ & rep & _ & _ & owned) & _ & [(_ & _ & _ & _ & _ & _ & agree & _) _]
    & _ & _ & _ & _ & [(heap & _) (thread & _)] & _).
  eapply (native resv comp ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK
    p g lo B A VA fmt slots args ps r cn rax u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 u3 u4 u5 u6 F fy my sy dy bys gy Ry);
    [exact original| |exact input|exact state|exact saved|exact result|exact positive|exact bounded|exact live].
  eapply GzipPrintfPinAU.after_phase; [exact thread|exact old_heap|exact old_rep|exact old_owned|exact heap
    |exact rep|exact owned|exact agree|exact original].
Qed.
End Driver.
