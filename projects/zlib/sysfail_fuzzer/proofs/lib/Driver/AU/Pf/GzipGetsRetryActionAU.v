(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsOneInputsAU GzipGetsPublicEntryAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryEntryAU GzipGetsRetryCallAU GzipGetsNativeFetchAU
  GzipGetcIdleAU GzipGetcCallerAU BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+268)).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryTraceAU GzipGetsSkipTraceAU GzipFetchCallerFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Module Saved := GzipFetchCallerFrameAU.
Module Trace := GzipGetsSkipTraceAU.
Module Entry := GzipGetsRetryEntryAU.
Module Call := GzipGetsRetryCallAU.
Module Fetch := GzipGetsNativeFetchAU.
Module C := GzCallInstSAU.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation raw := (@GzOpenSAU.gz_error_postDA _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
  (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA gd gi GzStackDepthsSA.GZERROR_STACK_SA).
Definition returned {rc:runConstT} resv D F FB R d s m c p g n fc (result:gzst*DS) sx Rx ms :=
  let '(h,dx):=result in let top:=ac_s1 F in let sp:=wz top in let L:=ac_L F in let fk:=ac_fk (arm_ctxA F FB) in
  let lo:=ac_lo F in let B:=ac_ab F in
  exists la lib er junk s9 m1 fr libx fcx old,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\
    handle m d lib p g /\ munch [(top-144,top)] m m1 /\ wmono psegsAUS m m1 /\
    h=gz_error_m g 0 None None /\
    raw back (wz (top-144)) (wz (ac_gp F)) thread (wz n) (wz 0) (wz p) (wz (shadow_of FB)) (wz FB) (wz io) (wz SHB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) fr fc L R (ac_lb F++la) lib fk lo B p g
      (table d lib) m1 d (h,dx) sx Rx ms /\
    GzipGetcIdleAU.native_post D sp thread L R (ac_lb F++la) lib fk (GzStateBlkA.gzfpA (table d lib) p g) lo m1 sx dx (ms_mem ms) libx fcx B Rx /\
    pre resv D 1 L Rx (ms_mem ms) sx dx (ac_lb F++la) libx fk ret sp thread fcx lo B /\
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU (ms_mem ms) thread /\ handle (ms_mem ms) dx libx p h /\
    rw_cells psegsAUS (ms_mem ms) (top-144) (Entry.outer F FB p n junk s9) /\
    rw_cells psegsAUS m io [CB 32769 old] /\ Fetch.read_buffer (ms_mem ms) ([],old) /\
    d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=d_alloc_n d /\
    zt_sys (d_t dx)=zt_sys (d_t d) /\ zt_errno (d_t dx)=zt_errno (d_t d) /\
    pre resv D 1 L R m1 s d (ac_lb F++la) lib fk ret sp thread fc lo B /\ handle m1 d lib p g /\
    Saved.saved Saved.gzgets p m1 R top lo (Entry.outer F FB p n junk s9) /\ bv_unsigned sp=top /\
    GzCallAU.gz_lkeepA d dx lib libx /\ fcx=ms_fcsr ms.

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  32768+144<=D<=ARM_STACK_A-SAU_DS_FRAME -> DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  1<=n<=32768 -> frm0 fc -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) s (returned resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload mode retry width form runtime site.
  apply BufferContractAU.implMDA_prefix37. eapply evtF_cut.
  - exact (Entry.run resv D F FB R d0 d s m c sv i e g p n fc ms ltac:(lia) ctx state room slot payload mode retry width form runtime site).
  - intros initial (la & lib & er & junk & s9 & m1 & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & actual &
      opened & hand0 & before & pin1 & hand & saved & length_saved & topw & edits & mono & old & buffer0 & buffer).
    set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
    set (lb:=ac_lb F++la) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
    assert (enough:d_alloc_n d+1<2^31).
    { pose proof room as (((_ & cap & _) & _) & _ & effect & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect).
      unfold ARM_TICKS_MAX in cap;lia. }
    assert (pre1:pre resv D 1 L R m1 s d lb lib fk ret sp thread fc lo B).
    { destruct before as [machine (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
      exact (conj machine (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj enough tail)))))))))). }
    pose proof saved as (block & (slots & free & good & _) & _).
    assert (input_buffer:Fetch.read_buffer m1 ([],old)).
    { split;[cbn;lia|]. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_io_proof.rw_cells_CB_prefixA m1 io 0 32769 old buffer)|exact buffer]. }
    pose proof (proj1 slot) as ptr. apply evtF_done. rewrite actual.
    pose proof (Call.run resv D 1 L R m1 s d lb lib fk ret back sp (wz (ac_gp F)) thread fc lo B p g
      t0 t1 t2 (wz n) (wz 0) a3 a4 a5 a6 a7 (wz p) (wz (shadow_of FB)) (wz FB) (wz io) (wz SHB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr (returned resv D F FB R d s m c p g n fc)) as call.
    cbv zeta in call;rewrite topw in call. eapply call;try solve [eassumption|exact eq_refl|lia].
    all: try solve [change (32768<=D-144);lia].
    all: try solve [change (1<=1);lia].
    all: try solve [change (bv_unsigned back mod 2=0);vm_compute;reflexivity].
    + intros dx sx Rx final raw_result schedule config count sys err.
      destruct raw_result as (frx & fcx & floating & z0 & z1 & z2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 &
        z3 & z4 & z5 & z6 & mx & libx & physical & child & kept & listed & rep & blocks & lookup).
      assert (native:raw back (wz (top-144)) (wz (ac_gp F)) thread (wz n) (wz 0) (wz p) (wz (shadow_of FB)) (wz FB) (wz io) (wz SHB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) fr fc L R lb lib fk lo B p g
        (table d lib) m1 d (gz_error_m g 0 None None,dx) sx Rx final).
      { exists frx,fcx. split;[exact floating|]. do 17 eexists;exact (conj physical (conj child (conj kept (conj listed (conj rep (conj blocks lookup)))))). }
      pose proof (Call.restore resv D 1 L R m1 s d lb lib fk ret sp thread fc lo B p g sx dx Rx mx libx fcx
        (Entry.outer F FB p n junk s9) initial final [] old) as frame_call.
      rewrite topw in frame_call. destruct (frame_call mode ltac:(change (32768<=D-144);lia) slots length_saved pre1 pin1 hand child rep blocks schedule config count
        ltac:(rewrite actual;reflexivity) ltac:(rewrite physical;reflexivity) input_buffer) as (words & after & next & pinned & updated & entire).
      exists la,lib,er,junk,s9,m1,fr,libx,fcx,old. rewrite physical in *;cbn [ms_mem] in *.
      exact (conj opened (conj hand0 (conj edits (conj mono (conj eq_refl (conj native (conj after (conj next
        (conj pinned (conj updated (conj words (conj buffer0 (conj entire (conj schedule (conj config (conj count (conj sys (conj err (conj pre1 (conj hand (conj saved (conj topw (conj listed eq_refl))))))))))))))))))))))).
Qed.

From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzErrorRun GzReadM GzRdSFuel ZHooksS GzGetsM StrError GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.

Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRetryModel.
Local Notation tail := GzipGetsRetryModel.tail.

Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Theorem sequence {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms Q :
  32768+144<=D<=ARM_STACK_A-SAU_DS_FRAME -> DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (ZO_gz g) -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  1<=n<=32768 -> frm0 fc -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms -> GzBoundS.gz_lowU g -> GzReadSzPf.SZ0 g ->
  (forall h dx sx Rx final,Trace.result d g dx h /\ returned resv D F FB R d s m c p g n fc (h,dx) sx Rx final ->
    impl Rx (lift resv (tail n g h) dx) sx Q final) ->
  impl R (Op.mGG43 resv n g d) s Q ms.
Proof.
  intros depth ctx entry room slot payload mode retry width form runtime site low stationary finish.
  pose proof room as (_ & _ & _ & inv).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 entry))) as [ordinary format].
  destruct (I.selected_handle F FB R d s m c i e g p ordinary inv slot payload)
    as (la & lib & er & opened & hand).
  assert (cells:C.gzc_sys_cellsA m (zt_sys (d_t d)))
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as wf.
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as message.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  assert (valid:GzReadSkipW.INVW g) by exact (conj (conj rh message) (conj wb (conj wq ui))).
  pose proof room as (((_ & cap & _) & _) & _ & effect & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as count.
  assert (er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;
    repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  pose proof ctx as (ok & ds & fb & slen & reserved).
  pose proof (proj1 (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc D 1 ok ds (proj1 entry) opened inv ltac:(lia)
    ltac:(unfold ARM_TICKS_MAX in cap;lia) form eq_refl reserved runtime)) as parent.
  pose proof (proj2 parent) as (_ & _ & _ & _ & _ & _ & _ & nonneg & bounded & _ & [old unique] & _).
  unfold Op.mGG43. eapply ZliftTblA.zliftS_eqrunA with
    (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>tail n g h hk)).
  - apply GzipGetsRetryModel.split_retry;[lia|exact mode|exact retry].
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk=>GzErrorS.gz_error_h hk g 0 None) (tail n g) d 0 0 20 20 (gz_blks g) _ gz_blks
      (fun _ _ _=>True) s (fun '(h,dx) sx Rx last=>Trace.result d g dx h /\ returned resv D F FB R d s m c p g n fc (h,dx) sx Rx last) Q ms).
    + exact wf.
    + exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) message (Permutation_refl _)).
    + intros h kept [_ ->]. apply gzgets_siteP_prefix.run_K1;[lia|].
      apply GzReadReadW.rdl_INVW_error;[exact valid|now left].
    + apply gzgets_siteP_prefix.lfr_K1.
    + apply (GzipGetsRetryTraceAU.observe resv R m d lib p g s ms);try solve [assumption|lia].
      exact (run resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx entry room slot payload mode retry width form runtime site).
    + exact finish.
Qed.
