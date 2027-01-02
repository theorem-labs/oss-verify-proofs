(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState Walk FP RunConst ZBridge Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcNoRoom GzipUngetcOperation GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA Sp.ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU DriverAstrCallsAU BufferContractAU GzipFreadInertAU
  GzipGetcCallerAU GzipUngetcRoomWalkAU DriverAstrUngetcRoomModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcRoomSiteAU GzipUngetcServicesAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Site := DriverAstrUngetcSiteAU.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcContinuation GzUngetcRunS GzBoundS GzRdSFuel GzReadM GzRunS GzRunFacts GzReadRun GzReadRunL GzStateBlkA LibBlkMapA ZHooksS StrError GzReadFuel GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadSkipW GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzCallAU GzReadSAUW2 GzReadSAUW2C GzWriteSAU GzRepsCAU GzDpostMonoAU ZliftTblA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU SAU_s0kit DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeSkipAU GzipGetsNativeFetchAU DriverAstrUngetcServiceSiteAU
  GzipRuntimePinAU GzipUngetcRoomPrepareAU GzipOpenReturnAU WriterHandleAU GzRdOpsNrPfAU GzipGetcIdleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame ZBridge.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Native := GzipGetsNativeSkipAU.
Module C := GzCallInstSAU.
Module W := GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation go := (Service.link Service.Seek).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation program := gzgets_siteP_prefix.skl.
Local Notation time := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation slot_saves F FB low := (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (Qtop F)
  (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))).
Section Seek.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pre := (GzipGetcCallerAU.pre resv).
Local Notation post := GzipGetcIdleAU.native_post.
Definition depth := ARM_STACK_A-SAU_DS_FRAME.
Definition child := depth-64.

Lemma frame F FB R Rx d s m la lib ra fc p g sx dx mm libx fcx cells :
  pre depth time (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ra (Qtop F) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> Z.of_nat (cells_size cells)=64 -> bv_unsigned (Qtop F)=ac_s1 F ->
  rw_cells psegsAUS m (ac_s1 F + -64) cells ->
  post child (wz(ac_s1 F-64)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
    (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx ->
  rw_cells psegsAUS mm (ac_s1 F + -64) cells /\
  post depth (Qtop F) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (GzStateBlkA.gzfpA (table d lib) p g)
    (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx.
Proof.
  intros parent hand size top old result. set (X:=GzStateBlkA.gzfpA (table d lib) p g) in *.
  assert (inner:post child (wz(ac_s1 F-64)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) X (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact result|intros a [hit|never];tauto]. }
  pose proof parent as [(hp0 & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread0 & _ & even & _ & limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & deep). change (ATOP+4096<=ac_lo F) in floor.
  pose proof GzRdOpsNrPfAU.atop_geoA as (above & _).
  assert (occupied:forall x,X x -> exists k,In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA (ac_lb F++la) lib (win F FB)) /\
    LibBlkMapA.ab3_addr k<=x<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros x hit. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) hit)
    as (k & listed & band). exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact band]. }
  pose proof (GzipOpenReturnAU.caller_with_effect resv child X 64 depth time (ac_L F) R Rx m m mm s sx d dx (ac_lb F++la) lib libx
    (win F FB) ra (Qtop F) thread fc fcx (ac_lo F) (ac_ab F) cells ltac:(lia) eq_refl
    ltac:(unfold child,depth,ARM_STACK_A,SAU_DS_FRAME;lia) eq_refl ltac:(unfold child;lia) size parent
    (Frame.munch_refl _ _) (Frame.wmono_refl _ _) ltac:(rewrite top;exact old)) as pop.
  rewrite top in pop.
  eapply pop.
  - intros a band hit. destruct (occupied a hit) as (k & mapped & used).
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp0 mapped) as (_ & _ & boundk).
    change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in boundk.
    rewrite top in cap,deep. unfold depth,ARM_STACK_A,SAU_DS_FRAME in *;lia.
  - intros a band hit. destruct (occupied (shadow_of a) hit) as (k & mapped & used).
    eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a hp0 mapped);[rewrite top in cap,deep;unfold LayoutA.HIGHMEM_LO,depth,ARM_STACK_A,SAU_DS_FRAME in *;lia|exact used].
  - exact inner.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcSkipRoom GzipUngetcTail.
Definition returned F FB R d s m c p g ch low s8 s9 s10 (output:(Z*gzst)*dstate AsanCtrl.aptr zt zobj) sx Rx ms :=
 let '(r,dx):=output in let '(code,h):=r in
 exists la lib libx fc fcx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr mm gh es,
   ms=MS (mkR go (wz(ac_s1 F-64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) (wz code) a1 a2 a3 a4 a5 a6 a7
     (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
     fr go fcx None mm (seg_rom psegsAUS) /\
   program fuel (sf g) g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) /\
   ZHooksS.gs_log gh=rev es /\ GzReadRun.rrelI GzReadSkipW.INVW g (code,h) (GzRunS.gz_kept (gz_blks g) es) /\
   GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es /\ Z.of_nat (GzRunS.gz_ntick es)<=GzReadLoopDS.nsk GzReadRunL.gz_psiL g (code,h) /\
   ZHooksS.gs_tick gh=GzRunFacts.gz_tick_end (d_alloc_n d) es /\ GzipGetsNativeFetchAU.fresh_blocks d dx /\
   GzipGetsNativeFetchAU.kept_blocks d dx g /\ (code=0 -> GzipUngetcTail.space h) /\ (code=(-1) \/ (code=0 /\ gz_skip h=0)) /\
   d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=ZHooksS.gs_tick gh /\
   M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) /\
   pre depth time (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F) /\
   GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread /\ GzBoundS.gz_lowU h /\ gz_pos h+gz_skip h<=gz_pos g+gz_skip g /\
   handle m d lib p g /\
   rw_cells psegsAUS mm (ac_s1 F + -64) (slot_saves F FB low) /\
   post depth (Qtop F) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (GzStateBlkA.gzfpA (table d lib) p g)
     (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx /\
   GzCallAU.gz_lkeepA d dx lib libx /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\ W.rd_f2sA h dx /\ handle mm dx libx p h.

Definition resumed_from accepts Q := forall F FB R (d:dstate AsanCtrl.aptr zt zobj) s m c sv idx e g p ch low
    (s8 s9 s10:word) fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> Service.called Service.Seek g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  forall r dx sx Rx final,accepts F FB R d s m c p g ch low s8 s9 s10 (r,dx) sx Rx final ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift (GzUngetcRunS.ug_tail ch r) dx) sx
      (Q F FB R d s m c sv idx e g p ch s9 s10) final.

Definition resumed_to := resumed_from returned.
Definition resumed := resumed_to Service.arm_post.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Theorem call_to Q : GzipSkipLayoutEntryAU.indexed resv child -> resumed_to Q -> Service.entry_to resv Service.Seek Q.
Proof.
  intros native finish F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory saved_driver fake inv cursor alloc frm range src steps current file reserved kit
    absent called top valid lower geo foot saved.
  pose proof called as (mode & conditions & bypass & again & allocated & pending).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain held].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p plain inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target_law.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct target_law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  assert (file_fuel:W.rd_f2sA g d).
  { split;[|exact (conj wf errno)]. intro desc. unfold SysState.sysm_file_size in file. now rewrite (proj1 absent (gz_fd g) desc) in file. }
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg. destruct ((proj1 (proj2 (proj1 hand))) mode) as (read & wq & ui & wb & copy).
  assert (read_inv:GzReadSkipW.INVW g) by exact (conj (conj read msg) (conj wb (conj wq ui))).
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc depth time ok sp fp opened inv
    ltac:(unfold depth,ARM_STACK_A,SAU_DS_FRAME;lia) ltac:(unfold time,ARM_TICKS_MAX in *;lia) frm eq_refl reserved kit) as [parent _].
  assert (spword:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  assert (pinned:GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread).
  { exact (proj2 (proj2 (GzipUngetcRoomPrepareAU.prepare resv F FB R d s m c la lib ret fc
      ok sp fp opened inv alloc frm eq_refl reserved kit))). }
  pose proof (GzBoundS_proof.gz_runU_bnd (d_steps d-1) g) as bounded.
  pose proof (di_wf _ inv) as state_wf. pose proof (vw_steps _ state_wf);pose proof (vw_budget _ state_wf);pose proof (vw_step_max _ state_wf).
  specialize (bounded ltac:(unfold GzBoundS.GZ_STEPS_MAX;lia) current). destruct bounded as (gz_low & gz_high).
  unfold Site.push. eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (program fuel (sf g) g hk) (fun r=>GzUngetcRunS.ug_tail ch r hk)).
  { symmetry;exact (GzipUngetcContinuation.seeking (sf g) fuel ch g _ _ mode bypass again allocated pending). }
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (program fuel (sf g) g)
    (GzUngetcRunS.ug_tail ch) d 6 6 1 1 (gz_blks g) (fun r kept=>GzReadSkipW.INVW (snd r) /\ Permutation (gz_blks (snd r)) kept)
    (fun r=>gz_blks (snd r)) (fun _ _ _=>True) s (returned F FB R d s m c p g ch low s8 s9 s10) _ _).
  - exact wf.
  - pose proof (GzUngetcRunS.ug_skp_runL (sf g) fuel g read_inv) as skip_run.
    unfold GzUngetcRunS.ug_skp in skip_run;rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)) in skip_run;exact skip_run.
  - intros r kept [rhi _]. exact (GzUngetcRunS.ug_tail_runL ch r rhi).
  - apply GzUngetcRunS.ug_tail_lfr.
  - change (ac_s1 F + -64) with (ac_s1 F-64) in lower |- *.
    rewrite <-spword in lower |- *. eapply (GzipSkipLayoutEntryAU.call_from resv 64 ltac:(lia) eq_refl go eq_refl depth time child (ac_L F) R m s d (ac_lb F++la)
      lib (win F FB) ret (Qtop F) (wz(ac_gp F)) thread fc (ac_lo F) (ac_ab F) p g fuel (sf g)).
    + exact native.
    + exact (GzipFetchIndexedAU.driver F FB ok block).
    + unfold child,depth,ARM_STACK_A,SAU_DS_FRAME;lia.
    + unfold GzReadSAUW2C.GZSKIP_TICKS_WAU,time;lia.
    + exact parent.
    + exact valid.
    + exact lower.
    + exact pinned.
    + exact hand.
    + exact (proj1 src).
    + exact mode.
    + exact pending.
    + exact conditions.
    + exact gz_low.
    + unfold GzBoundS.GZ_STEP;lia.
    + exact file_fuel.
    + lia.
    + lia.
    + intros code h gh es dx sx Rx v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 frx fcx mm libx
        execution log relation events costs tick fresh survivors outcome count order config counted child_post lkeep bkeep file_h post_handle.
      rewrite spword in child_post |- *.
      destruct (frame F FB R Rx d s m la lib ret fc p g sx dx mm libx fcx (slot_saves F FB low) parent hand eq_refl spword saved child_post)
        as (restored & outer).
      pose proof (proj1 (GzGrowS_proof.rhinv_have g read)) as have.
      destruct (GzGrowS_proof.skip_loop_grow fuel (sf g) g (ZHooksS.gs0 d) (code,h) gh (gz_pos g+gz_skip g)
        (conj read msg) (conj wb (conj wq ui)) wf gz_low (Z.le_refl _) ltac:(unfold GzBoundS.gz_sum,GzBoundS.GZ_BND in gz_high;lia)
        execution) as (lower_h & upper_h & _).
      pose proof (GzipUngetcSkipRoom.success fuel (sf g) g (ZHooksS.gs0 d) code h gh read_inv wf pending allocated execution (proj1 relation)) as room.
      unfold returned;cbn zeta. exists la,lib,libx,fc,fcx,v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,frx,mm,gh,es.
      repeat first [solve [assumption|reflexivity]|split].
  - intros r dx sx Rx final state. eapply finish;try eassumption.
Qed.
Theorem call : GzipSkipLayoutEntryAU.indexed resv child -> resumed -> Service.entry resv Service.Seek.
Proof. exact (call_to Service.arm_post). Qed.
End Seek.
