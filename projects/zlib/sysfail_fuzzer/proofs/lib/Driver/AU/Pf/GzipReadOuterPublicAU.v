(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk FP Cells Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA LibBlkMapA GzRdSFuel ZHooksS GzReadRun DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame ShadowA RTlsA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU LocPin0InstSAU
  D_DISPATCH_proofSAU ZliftTblA GzReadSAUW2 PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU AFpZoneSAU ArmFrameKitSA SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcEffectSiteAU
  DriverAstrRepAU DriverAstrReadAU DriverAstrReadOperationAU DriverAstrScopedOperationAU GzipReadIdleAU GzipReadFiledAU
  GzipReadOuterAU GzipReadRetryEntryAU GzipReadAfterAU GzipReadRetryInputAU GzipReadRetryFrameAU
  GzipReadRetryReportAU GzipReadRetryLeaveAU GzipGetcIdleAU GzipGetcRetryComposeAU GzipGetcRegistrationAU GzipGetcInvokeAU
  GzipReadStaticCallAU GzipReadRetryTraceAU GzipReadRetrySequenceAU GzipGetcReadTraceAU GzipReadRetryFactsAU
  GzipRuntimePinAU GzipLocaleAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz (AddrAUS.f_dsl_step+9952)).
Local Notation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Local Notation io := AddrAUS.d_sc_io.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation thread := (wz RATP_A).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation pinned := (GzipRuntimePinAU.pin psegsAUS loc).
Local Notation tab d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation touched d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation cleared g := (gz_error_m g 0 None None).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Definition reads_at D n := forall g, DriverAstrReadAU.needs_read g -> GzipGetcInvokeAU.conditions g ->
  GzipReadStaticCallAU.at_handle_pinned resv D (GzipGetcRegistrationAU.read_handle g) n.
Theorem read_pinned D (fits:dp<=D-80) (ceiling:D<=ARM_STACK_A-SAU_DS_FRAME)
    n (positive:0<n<=32768) (reads:reads_at (D-80) n) :
  DriverAstrReadOperationAU.read_with_file_data resv n
    (fun g=>DriverAstrReadAU.needs_read g /\ GzipGetcInvokeAU.conditions g).
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep_flag t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned ln initial_fp fp actual frame fake inv frm kept effect cursor room alloc reserved kit steps run program src
    [[cap absent] [[mode active] cond]].
  assert (width:0<=n<=32768) by lia.
  assert (depth:0<D<=ARM_STACK_A-SAU_DS_FRAME) by (unfold dp in fits;lia).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) actual) as [mem _].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  destruct (GzipGetcEffectSiteAU.environment F FB R d s m c sv g 0 ln inv ltac:(lia) la lib opened steps run cap absent)
    as [bounded dpre].
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc D tx ok sp fp opened inv depth
    ltac:(unfold tx,ARM_TICKS_MAX in *;lia) frm eq_refl reserved ltac:(exists m;split;[exact kit|apply ASpPresSAU.presFA_refl]))
    as [entry _].
  assert (buffers:sbufs_cellsA m) by (unfold GzipReadFiledAU.Opened.MemInvAo in opened;tauto).
  assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold GzipReadFiledAU.Opened.MemInvAo in opened;tauto).
  assert (pin:pinned m thread).
  { apply GzipRuntimePinAU.make_pin.
    - exact (GzipLocaleAU.pin0_after (arm_ctxA F FB) (winArmSAU F FB) m m (ASpPresSAU.presFA_refl AI _ _ m) (proj1 kit)).
    - exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
    - exact (proj2 kit). }
  set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (q:=bv_unsigned (wz (ac_s1 F))-80). set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (L:=ac_L F) in *.
  set (Q:=GzipReadFiledAU.returned_at F FB R d m g p keep_flag n D la lib).
  eapply (GzipReadFiledAU.join_at F FB R d m g p keep_flag n width resv s c sv idx e D la lib);
    try solve [eassumption|unfold ARM_TICKS_MAX in alloc;lia].
  apply GzipReadFiledAU.reader_lift.
  pose proof (reads g (conj mode active) cond) as spec.
  unfold GzipGetcRegistrationAU.read_handle in spec.
  destruct (Z.eq_dec (gz_again g) 0) as [idle|retry].
  { rewrite idle,Z.eqb_refl in spec. assert (ready:(GzReadM.gz_serious g && (gz_have g=?0))%bool=false).
    { unfold GzipReadIdleAU.stopped in active. destruct (GzReadM.gz_serious g) eqn:serious;
      [destruct (Z.eqb_spec (gz_have g) 0);[exfalso;apply active;auto|reflexivity]|reflexivity]. }
  unfold arm_regsSAU. eapply (GzipReadOuterAU.enter resv D L R m s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g)
    ret (wz (ac_s1 F)) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz (Z.b2z keep_flag)) (wz n) (wz p) (wz (FB+272)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fc Q);
    try solve [eassumption|exact (proj1 src)|unfold dp in fits;lia].
  intros first u3 above changed wm saved entered present scbuf. fold q in above,changed,saved,entered |- *.
  assert (pin1:pinned first thread).
  { eapply (GzipRuntimePinAU.across_stack GzCallInstSAU.gzc_RATPA loc ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity)
      m first q (bv_unsigned (wz (ac_s1 F))) pin);[exact above|].
    split;[exact wm|]. intros x out;apply changed;exact (conj out I). }
  pose proof entered as [(_ & relation & unique & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _ & ids & _)].
  set (stage:=fun (r:(list Z*gzst)*DS) sx Rx mx=>GzipReadRetryTraceAU.after g d (snd (fst r)) (snd r) ->
     impl Rx (lift (GzipReadRetrySequenceAU.finish (fst r)) (snd r)) sx Q mx).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=GzipReadRetrySequenceAU.tail n fuel (GzRdSFuel.GZ_RD_SFUEL g) g);[symmetry;apply GzipReadRetrySequenceAU.idle_equal;assumption|].
  eapply (GzipReadRetrySequenceAU.read resv R first d lib p g n fuel (GzRdSFuel.GZ_RD_SFUEL g) s _
     (fun r sx Rx mx=>stage r sx Rx mx /\ GzipReadRetryTraceAU.after g d (snd (fst r)) (snd r) /\
        exists gh,GzipGetcReadTraceAU.read_n n g fuel (GzRdSFuel.GZ_RD_SFUEL g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (fst r,gh)) Q);
    first [exact present|exact mode|exact width|exact (proj1 (proj2 dpre))|idtac].
  - eapply GzipReadRetryTraceAU.read with (m:=first)(lib:=lib)(p:=p);first [exact width|exact present|exact mode|exact dpre|exact low|unfold tc in budget;lia|exact unique|idtac].
    eapply (GzipReadStaticCallAU.run_pinned resv F (D-80) L R first s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g));
      first [eassumption|exact (proj1 src)|unfold dp in fits;lia|exact pin1|apply Nat.le_refl|idtac].
    intros bytes gx dx sx Rx i0 i1 i2 v1 v2 v3 v4 v5 v6 v7 i3 i4 i5 i6 frx fcx final libx readpost keep owned blocks repr data mapped window count trace.
    change (GzipReadRetryTraceAU.after g d gx dx) in trace. pose proof trace as (_ & _ & wb & _).
    pose proof (GzipGetcReadTraceAU.returned_handle dx libx final p bytes gx repr owned wb) as hout.
    replace (ret_pc (pc 268)) with (pc 268) by (apply bv_eq;vm_compute;reflexivity).
    cbn [fst snd] in *. destruct (GzipReadRetrySequenceAU.report bytes gx) eqn:route.
    + destruct bytes as [|b bs];[|discriminate]. apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
      eapply (GzipReadRetryReportAU.report resv (D-80) L R Rx first final s sx d dx lb lib libx fk (pc 268) (wz q) fc fcx lo B p g gx n);
        first [exact fits|exact width|exact (proj1 src)|exact entered|exact pin1|exact present|exact readpost|exact keep|exact blocks|
         exact hout|exact (proj1 (proj2 (proj1 repr)))|exact trace|exact route|exact window|idtac].
      intros answer dy sy Ry c0' c1' c2' a0' a1' a2' a3' a4' a5' a6' a7' c3' c4' c5' c6' fry fcy mm liby joined listed bkeep fresh' live fields win.
      pose proof joined as [(_ & _ & _ & _ & hp & relation' & _) _].
      pose proof (GzipReadRetryFactsAU.map L Ry sy mm d dy lb lib liby fk g answer hp relation relation' ids (proj2 present) live listed fresh') as mapping.
      eapply evtF_mono;[eapply (GzipReadRetryLeaveAU.reported_with resv D tx L R Ry m first mm s sy d dy lb lib liby fk fc lo B p g n);
          first [exact width|exact entry|exact hand|exact changed|exact wm|exact saved|exact joined|unfold dp in fits;lia]|].
      intros ms (-> & outer). exists c0',c1',c2',a1',a2',a3',a4',a5',a6',a7',c3',c4',c5',c6',fry,fcy,mm,liby.
      split;[reflexivity|]. split;[exact outer|]. split;[exact listed|]. split;[exact live|]. split;[exact bkeep|]. split;[exact fields|].
      split;[|exact (conj mapping win)]. split;[split;[cbn;tauto|apply bytes_at_nil;split;num]|].
      unfold wr_at;split;[num|]. split;[num|]. intros j r;cbn in r;lia.
    + eapply GzipReadRetrySequenceAU.returned;[exact route|]. eapply evtF_mono.
      { eapply (GzipReadAfterAU.finish resv D tx L R Rx m first final s sx d dx lb lib libx fk fc lo B p g gx n);
          try solve [eassumption|unfold dp in fits;lia].
        intros empty good. apply (GzipReadRetrySequenceAU.ordinary bytes gx route);[destruct bytes;[reflexivity|cbn in empty;lia]|exact good]. }
      intros ms (a1' & -> & full). exists i0,i1,i2,a1',v2,v3,v4,v5,v6,v7,i3,i4,i5,i6,frx,fcx,final,libx.
      split;[reflexivity|]. exact (conj full (conj keep (conj owned (conj blocks (conj repr (conj data (conj mapped window))))))).
  - intros [bs gx] dx sx Rx mx [continuation [facts _]]. exact (continuation facts).
  }
  rewrite (proj2 (Z.eqb_neq _ _) retry) in spec. set (h:=cleared g).
  unfold arm_regsSAU. eapply (GzipReadRetryEntryAU.start resv D L R m s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g)
    ret (wz (ac_s1 F)) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz (Z.b2z keep_flag)) (wz n) (wz p) (wz (FB+272)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fc Q);
    try solve [eassumption|exact (proj1 src)].
  intros first now s1 d1 lib1 R1 i0 i1 i2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr1 fc1 changed wm saved child present whole k1 lk1 b1 fresh1
    tick sys errno resumed pin1 buf1 updated. fold q in changed,saved,child,whole,resumed |- *. fold h in resumed,updated |- *.
  assert (fp1:fpA F R1).
  { change (fpA (arm_ctxA F FB) R1). eapply (AFpZoneSAU.fpA_fpk_minvc AI _ _ (arm_ctxA F FB) R R1 R d s m c);
       first [exact mem|exact fp|exact (proj1 (proj1 whole))|exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA _ _ ok block))]. }
  pose proof (GzipReadRetryInputAU.read_state g d d1 sys errno dpre) as dpre1. fold h in dpre1.
  pose proof resumed as [(heap1 & rel1 & nd1 & _) (_ & _ & _ & _ & _ & _ & _ & low1 & budget1 & _)].
  pose proof child as [(_ & rel & _ ) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  assert (folded:forall sy dy Ry final lib' fc' v,
    GzipGetcIdleAU.native_post (D-80) (wz q) thread L R1 lb lib1 fk (fun a=>touched d1 lib1 p h a \/ GzReadP.in_buf io n a)
      lo now sy dy final lib' fc' B Ry ->
    GzCallAU.gz_lkeepA d1 dy lib1 lib' -> GzCallAU.gz_bkeepA d1 dy lib1 (touched d1 lib1 p h) -> GzipReadRetryFactsAU.fresh d1 dy ->
    GzStateBlkA.gz_in_heapA (tab dy lib') v lib' ->
    GzipGetcIdleAU.native_post (D-80) (wz q) thread L R lb lib fk (fun a=>touched d lib p g a \/ GzReadP.in_buf io n a)
      lo first sy dy final lib' fc' B Ry /\ GzCallAU.gz_lkeepA d dy lib lib' /\ GzCallAU.gz_bkeepA d dy lib (touched d lib p g) /\
      GzReadSAUW2.blk_mkeepA g v (tab d lib) (tab dy lib')).
  { intros sy dy Ry final lib' fc' v step keep blocks fresh owned.
    destruct (GzipGetcRetryComposeAU.compose_for resv (D-80) tc L R R1 Ry first now final s s1 sy d d1 dy lb lib lib1 lib' fk
      (pc 244) (wz q) thread fc fc1 fc' lo B p g (GzReadP.in_buf io n) child present whole k1 lk1 tick step keep fresh) as (joined & listed).
    split;[exact joined|]. split;[exact listed|]. split.
    - exact (GzipReadRetryFrameAU.cleared_blocks resv (D-80) tc L R R1 first s d lb lib fk (pc 244) (wz q) thread fc lo B p g
        s1 d1 now lib1 fc1 dy child present whole k1 lk1 b1 blocks).
    - pose proof step as [(_ & _ & _ & _ & hp & relation & _) _].
      apply (GzipReadRetryFactsAU.map L Ry sy final d dy lb lib lib' fk g v hp rel relation ids (proj2 present) owned listed).
      intros x a hit. destruct (fresh x a hit) as [kept1|high];[apply fresh1;exact kept1|right;lia]. }
  set (stage:=fun (r:(list Z*gzst)*(dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj)) sx Rx mx=>GzipReadRetryTraceAU.after h d1 (snd (fst r)) (snd r) ->
     impl Rx (lift (GzipReadRetrySequenceAU.finish (fst r)) (snd r)) sx Q mx).
  eapply (GzipReadRetrySequenceAU.read resv R1 now d1 lib1 p h n fuel (GzRdSFuel.GZ_RD_SFUEL g) s1 _
     (fun r sx Rx mx=>stage r sx Rx mx /\ GzipReadRetryTraceAU.after h d1 (snd (fst r)) (snd r) /\
        exists gh,GzipGetcReadTraceAU.read_n n h fuel (GzRdSFuel.GZ_RD_SFUEL g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)=Prog.MRet (fst r,gh)) Q);
    first [exact updated|exact mode|exact width|exact (proj1 (proj2 dpre1))|idtac].
  - eapply GzipReadRetryTraceAU.read with (m:=now)(lib:=lib1)(p:=p);first [exact width|exact updated|exact mode|exact dpre1|exact low1|unfold tc in budget1;lia|exact nd1|idtac].
    eapply (GzipReadStaticCallAU.run_pinned resv F (D-80) L R1 now s1 d1 lb lib1 fk lo B p h n fuel (GzRdSFuel.GZ_RD_SFUEL g));
      first [exact spec|exact width|exact (proj1 src)|unfold dp in fits;lia|exact resumed|exact fp1|exact buf1|exact pin1|
        exact updated|exact mode|exact (GzipGetcInvokeAU.clear g cond)|exact bounded|exact dpre1|apply Nat.le_refl|idtac].
    intros bytes gx dx sx Rx u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 frx fcx final libx readpost keep owned blocks repr data mapx window count trace.
    change (GzipReadRetryTraceAU.after h d1 gx dx) in trace. pose proof trace as (fresh & self & wb & owned_new & sch & cfg & ticks & wf & erange).
    pose proof (GzipGetcReadTraceAU.returned_handle dx libx final p bytes gx repr owned wb) as hout.
    change (ret_pc (pc 268)) with (pc 268) || replace (ret_pc (pc 268)) with (pc 268) by (apply bv_eq;vm_compute;reflexivity).
    cbn [fst snd] in *. destruct (GzipReadRetrySequenceAU.report bytes gx) eqn:route.
    + destruct bytes as [|b bs];[|discriminate]. apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
      eapply (GzipReadRetryReportAU.report resv (D-80) L R1 Rx now final s1 sx d1 dx lb lib1 libx fk (pc 268) (wz q) fc1 fcx lo B p h gx n);
        first [exact fits|exact width|exact (proj1 src)|exact resumed|exact pin1|exact updated|exact readpost|exact keep|exact blocks|
         exact hout|exact (proj1 (proj2 (proj1 repr)))|exact trace|exact route|exact window|idtac].
      intros answer dy sy Ry c0' c1' c2' a0' a1' a2' a3' a4' a5' a6' a7' c3' c4' c5' c6' fry fcy mm liby second k2 b2 fresh' live fields win.
      destruct (folded sy dy Ry mm liby fcy answer second k2 b2 fresh' live) as (joined & listed & bkeep & mapped).
      eapply evtF_mono;[eapply (GzipReadRetryLeaveAU.reported resv D tx L R Ry m first mm s sy d dy lb lib liby fk fc lo B p g n);
          first [exact width|exact entry|exact hand|exact changed|exact wm|exact saved|exact joined|unfold dp in fits;lia]|].
      intros ms (-> & outer). exists c0',c1',c2',a1',a2',a3',a4',a5',a6',a7',c3',c4',c5',c6',fry,fcy,mm,liby.
      split;[reflexivity|]. split;[exact outer|]. split;[exact listed|]. split;[exact live|]. split;[exact bkeep|]. split;[exact fields|].
      split;[|exact (conj mapped win)]. split;[split;[cbn;tauto|apply bytes_at_nil;split;num]|].
      unfold wr_at;split;[num|]. split;[num|]. intros j r;cbn in r;lia.
    + eapply GzipReadRetrySequenceAU.returned;[exact route|]. destruct (folded sx dx Rx final libx fcx gx readpost keep blocks fresh owned) as (joined & listed & bkeep & mapped).
      eapply evtF_mono.
      { eapply (GzipReadRetryLeaveAU.settled resv D tx L R Rx m first final s sx d dx lb lib libx fk fc lo B p g gx n);try solve [eassumption|unfold dp in fits;lia].
        intros empty good. apply (GzipReadRetrySequenceAU.ordinary bytes gx route);[destruct bytes;[reflexivity|cbn in empty;lia]|exact good]. }
      intros ms (a1' & -> & full). exists u0,u1,u2,a1',v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,frx,fcx,final,libx.
      split;[reflexivity|]. exact (conj full (conj listed (conj owned (conj bkeep (conj repr (conj data (conj mapped window))))))).
  - intros [bs gx] dx sx Rx mx [continuation [facts _]]. exact (continuation facts).
Qed.
Theorem from_pinned D (fits:dp<=D-80) (ceiling:D<=ARM_STACK_A-SAU_DS_FRAME)
    (reads:forall n, 0<n<=32768 -> reads_at (D-80) n) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 39%N.
Proof. apply DriverAstrReadAU.from_read_reached. intros n width. exact (read_pinned D fits ceiling n width (reads n width)). Qed.
Theorem from_inner D (fits:dp<=D-80) (ceiling:D<=ARM_STACK_A-SAU_DS_FRAME)
    (spec:GzipGetcInvokeAU.specification resv (D-80)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 39%N.
Proof.
  apply (from_pinned D fits ceiling).
  intros n width g mode conditions. exact (GzipReadStaticCallAU.from_public resv _ _ _ spec).
Qed.
End Caller.
