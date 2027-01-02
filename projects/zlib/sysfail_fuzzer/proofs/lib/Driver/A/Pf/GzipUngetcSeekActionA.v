(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation GzRdOpsM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipUngetcDriverA SA_A37_proof SA_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipUngetcSiteA.
Module Walk := GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzBoundS GzipUngetcNoRoom GzipUngetcPosition.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzUngetcWalkA GzUngetcWalkLookA
  GzUngetcWalkChkA GzipUngetcReadyWalkA GzUngetcCutsA GzipUngetcBufferedSiteA GzipUngetcNegativeA GzipUngetcModeA GzipUngetcCallA GzipUngetcRoomModelA GzUngetcWalkSeekA GzUngetcWalkMainA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
Module Driver := GzipUngetcDriverA.
Module Checks := SA_A37_proof.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcClearDispatchA GzipGetcInvokeA.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcContinuation GzUngetcRunS GzErrorRun GzReadM GzRdSFuel GzErrorS ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzOpenSA GzLiftSeqA ZliftTblA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcServiceSiteA GzipUngetcDiagnosticFrameA GzipGetcIdleA.
Module Service := GzipUngetcServiceSiteA.
Module C := GzCallInstSA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Definition depth := ARM_STACK_A-SA_DS_FRAME.
Definition child := depth-192.
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation slot_saves F FB p ch low s8 s9 s10 s11 := (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F))
    (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSkipSetupA GzipUngetcSkipInvokeA GzSkipWalkA GzipGetsNativeFetchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSkipTraceA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation regs F FB p ch s8 s9 s10 s11 := [C8 s11;C8 s10;C8 s9;C8 s8;C8(wz ch);C8(wz p);C8(wz(FB+224));C8(wz(V_A F));
  C8(wz(shadow_of FB));C8(wz FB);C8(Qtop F);C8(wz(ac_sp F));C8 ret].
Local Notation slots F FB p ch low s8 s9 s10 s11 := (GzSkipWalkA.gua_spillA (GzipUngetcSkipSetupA.slot low 0) p (wz ch)++regs F FB p ch s8 s9 s10 s11).
Local Notation program := gzgets_siteP_prefix.skl.
Local Notation Native := GzipUngetcSkipInvokeA.returned.
Section Seek.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pre := (GzipGetcCallerA.pre resv).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcSkipRoom GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_closePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftDexitA.

Lemma observe_space f turns R (d:DS) g st ms Q :
  GzReadSkipW.INVW g -> SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d)) -> 0<gz_skip g -> 0<gz_size g ->
  impl R (lift (program f turns g) d) st Q ms ->
  impl R (lift (program f turns g) d) st (fun '((code,h),dx) sx Rx last=>
    (code=0 -> GzipUngetcTail.space h) /\ Q ((code,h),dx) sx Rx last) ms.
Proof.
  intros input sys pending size run. destruct input as [read words].
  destruct (gzgets_siteP_closePf.gz_skip_runWd_f g turns f read words (ZHooksS.gs0 d) sys)
    as ([code h] & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & wf & relation).
  eapply ImplAKit.implMDA_mono.
  - exact (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 (program f turns g)
      d (code,h) gh st _ _ execution run).
  - intros [[k y] dx] sx Rx last (exit & value & _). cbn [fst] in value;injection value as -> ->.
    split;[|exact exit]. exact (GzipUngetcSkipRoom.success f turns g _ code h gh (conj read words) sys pending size execution (proj1 relation)).
Qed.

Definition returned F FB R d s m c sv p g ch low s8 s9 s10 s11 fc (output:(Z*gzst)*DS) sx Rx last :=
  exists la lib start,
    MemInvAc lr hp AI (arm_ctxA F FB) R d s start c /\ (exists lo mid,dframeA F FB lo mid sv start) /\ dfkA FB start /\
    M.MemInvAo lr hp AI (arm_ctxA F FB) R d s start c la lib (wz(zt_errno (d_t d))) /\
    munch [(ac_s1 F + -192,ac_s1 F)] m start /\ wmono psegsAS m start /\ kept F FB m start /\
    handle start d lib p g /\ pre depth 0 (ac_L F) R start s d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F) /\
    rw_cells psegsAS start (ac_s1 F + -192) (slots F FB p ch low s8 s9 s10 s11) /\
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA start thread /\ GzipGetsSkipTraceA.result d g (snd output) (snd (fst output)) /\
    (fst (fst output)=0 -> GzipUngetcTail.space (snd (fst output))) /\
    Native child (ac_s1 F) (wz(ac_gp F)) (wz 0) (wz 0) (ac_L F) R (ac_lb F++la) lib (win F FB) (ac_lo F) (ac_ab F) p
      (slots F FB p ch low s8 s9 s10 s11) start d g output sx Rx last.
Definition resumed_from accepts Q := forall F FB R (d:DS) s m c sv idx e g p ch low
   (s8 s9 s10 s11:word) fc,
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  Service.called Service.Seek g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_s1 F + -192) ->
  Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> Walk.nrl_fpA R 192 (ac_s1 F) ->
  rw_cells psegsAS m (ac_s1 F + -192) (slot_saves F FB p ch low s8 s9 s10 s11) ->
  (rw_cells psegsAS m (ac_s1 F + -112) [C8 (wz(p+120))] /\
    rw_cells psegsAS m (ac_s1 F + -128) [C8 (wz(Z.shiftr p 3+SHB+15))]) ->
  forall h dx sx Rx final,accepts F FB R d s m c sv p g ch low s8 s9 s10 s11 fc (h,dx) sx Rx final ->
    impl Rx (lift (GzUngetcRunS.ug_tail ch h) dx) sx
      (Q F FB R d s m c sv idx e g p ch s9 s10 s11) final.

Definition resumed_to := resumed_from returned.
Definition resumed := resumed_to Service.arm_post.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Theorem call_to Q : GzipFetchIndexedA.specification resv child -> resumed_to Q -> Service.entry_to resv Service.Seek Q.
Proof.
  intros refill finish F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp memory saved_driver fake inv cursor alloc frm range src steps current file absent reserved kit
    called top valid lower geo foot saved spill_at.
  pose proof called as (mode & conditions & bypass & again & allocated & pending).
  destruct (spill_at ltac:(discriminate)) as [spill shadow]. destruct saved_driver as (lo & mid & driver_frame).
  pose proof src as (pos & slot & number & kind & payload & selected & pointer).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzErrorCallA.handle_cells F FB R d s m c idx g p block memory inv (proj1 pos) slot point pointer) as (_ & _ & gzblock & _ & below & _).
  pose proof ok as (align & floor & deep & hi & ceil & _ & _ & atop & _).
  assert (room:ac_lo F+4096<=ac_s1 F-192) by (unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  apply Checks.implMDA_prefix37. eapply (GzipUngetcSkipSetupA.run _ R (ac_s1 F) (ac_lo F) p m low
    ret (wz(ac_sp F)) (Qtop F) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11).
  - exact top.
  - lia.
  - exact valid.
  - exact lower.
  - exact geo.
  - exact foot.
  - exact gzblock.
  - exact saved.
  - exact spill.
  - exact shadow.
  - intros start b0 b1 b2 changed writes shape middle. pose proof middle as (cells & free & vm & _).
    pose proof (stk_release _ _ _ _ _ free cells ltac:(lia)) as stack_out.
    change (cells_size (slots F FB p ch low s8 s9 s10 s11)) with 192%nat in stack_out.
    replace (ac_s1 F + -192 + Z.of_nat 192) with (ac_s1 F) in stack_out by ring.
    destruct (ArmReadKitSA.arm_minv_stackSA lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB R d s m start c lo mid sv 192 ok sp block len fp memory driver_frame fake
      ltac:(lia) room changed writes vm stack_out) as (memory1 & df1 & fake1 & preserved1).
    destruct (GzipGetcCallerA.source F FB R d s start c idx e g p memory1 inv src) as (la & lib & opened & hand).
    pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
    pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as law.
    assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
    assert (system:C.gzc_sys_cellsA start (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
    assert (file_fuel:GzReadSAW2.rd_f2sA g d).
    { split;[|exact (conj wf errno)]. intro desc. unfold SysState.sysm_file_size in file. now rewrite (proj1 absent (gz_fd g) desc) in file. }
    pose proof (GzipGetcInvokeA.msgok start d lib p g hand) as msg.
    destruct ((proj1 (proj2 (proj1 hand))) mode) as (read & wq & ui & wb & copy).
    assert (read_inv:GzReadSkipW.INVW g) by exact (conj (conj read msg) (conj wb (conj wq ui))).
    assert (bound:GzBoundS.gz_bndU g).
    { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact current]. pose proof (di_wf _ inv) as state_wf.
      pose proof (vw_steps _ state_wf);pose proof (vw_budget _ state_wf);pose proof (vw_step_max _ state_wf);unfold GzBoundS.GZ_STEPS_MAX;lia. }
    assert (runtime1:exists m0,DriverRuntimeKitA.kit m0 /\ kept F FB m0 start).
    { destruct kit as (m0 & runtime & kept0). exists m0;split;[exact runtime|eapply Checks.presFA_trans37;eassumption]. }
    destruct (GzipGetcCallerA.ready resv F FB R d s start c la lib ret fc depth 0 ok sp fp opened inv
      ltac:(unfold depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold ARM_TICKS_MAX in *;lia) frm eq_refl reserved runtime1) as [parent _].
    destruct (GzipUngetcDiagnosticFrameA.prepare resv F FB R d s start c la lib ret fc
      ok sp fp opened inv alloc frm eq_refl reserved runtime1) as (_ & _ & pinned).
    destruct (GzErrorCallA.handle_cells F FB R d s start c idx g p block memory1 inv (proj1 pos) slot point pointer)
      as (_ & _ & blk1 & hf1 & below1 & _).
    assert (away:p+248<=ac_s1 F-192 \/ ac_s1 F<=p) by (left;lia).
    assert (topw:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
    apply ExecF.evtF_done. unfold Site.push.
    eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (program fuel (sf g) g hk) (fun r=>GzUngetcRunS.ug_tail ch r hk)).
    { symmetry;exact (GzipUngetcContinuation.seeking (sf g) fuel ch g _ _ mode bypass again allocated pending). }
    eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (program fuel (sf g) g)
      (GzUngetcRunS.ug_tail ch) d 6 6 1 1 (gz_blks g) (fun r kept=>GzReadSkipW.INVW (snd r) /\ Sorting.Permutation.Permutation (gz_blks (snd r)) kept)
      (fun r=>gz_blks (snd r)) (fun _ _ _=>True) s (returned F FB R d s m c sv p g ch low s8 s9 s10 s11 fc) _ _).
    + exact wf.
    + pose proof (GzUngetcRunS.ug_skp_runL (sf g) fuel g read_inv) as skip_run.
      unfold GzUngetcRunS.ug_skp in skip_run;rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)) in skip_run;exact skip_run.
    + intros r xs [rhi _]. exact (GzUngetcRunS.ug_tail_runL ch r rhi).
    + apply GzUngetcRunS.ug_tail_lfr.
    + eapply ImplAKit.implMDA_mono.
      { pose proof (proj2 parent) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & [old unique] & _).
        eapply (GzipGetsSkipTraceA.observe resv fuel (sf g) R start d lib p g s);try eassumption;[unfold ARM_TICKS_MAX in alloc;lia|pose proof (GzReadM.gz_rhinv_want g read);lia|exact (proj2 conditions)|].
        eapply (observe_space fuel (sf g) R d g);[exact read_inv|exact wf|exact pending|exact allocated|].
        eapply (GzipUngetcLayoutInvokeA.run resv depth child p (ac_s1 F) (ac_lo F) (ac_ab F) g d s (ac_L F) R
        (ac_lb F++la) lib (win F FB) start (wz 0) (wz 0) ret (wz(ac_gp F)) t0 t1 t2 b0 b1 b2 a3 (wz(p+120)) a5 a6 a7
        t3 t4 t5 t6 fr fc (slots F FB p ch low s8 s9 s10 s11));try solve [eassumption|exact eq_refl|exact (GzipFetchIndexedA.driver F FB ok block)].
        - unfold child,depth,ARM_STACK_A,SA_DS_FRAME;lia.
        - unfold GzStackDepthsSA.GZERROR_STACK_SA,child,depth,ARM_STACK_A,SA_DS_FRAME;lia.
        - unfold ARM_TICKS_MAX in alloc;lia.
        - exact (conj blk1 (conj middle (conj away hf1))). }
      intros [[k h] dx] sx Rx last [owned exit]. exists la,lib,start.
      split;[exact memory1|]. split;[now exists lo,mid|]. split;[exact fake1|].
      exact (conj opened (conj changed (conj writes (conj preserved1 (conj hand (conj parent (conj cells (conj pinned (conj owned exit))))))))).
    + intros h dx sx Rx final state. eapply finish;try eassumption. exists lo,mid;exact driver_frame. now split.
Qed.
Theorem call : GzipFetchIndexedA.specification resv child -> resumed -> Service.entry resv Service.Seek.
Proof. exact (call_to Service.arm_post). Qed.
End Seek.
