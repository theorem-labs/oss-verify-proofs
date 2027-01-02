(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadReturnA GzipReadSiteA GzipReadInvokeA GzipReadOuterA
  GzipReadStaticCallA GzipReadRegularA GzipGetcReadTraceA GzipGetcInvokeA GzipReadOperationA GzipReadRetrySiteA
  GzipReadWrongModeA GzipReadSeriousA GzipReadBufferedSiteA SA_A39_model SA_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Cells FP PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ZliftTblA GzStackDepthsSA GzCallInstSA LocPin0InstSA PenvA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryPositiveA GzipReadRetryReportA GzipReadRetryLeaveA
  GzipReadRetryFactsA GzipReadRetryTraceA GzipReadRetrySequenceA GzipReadAfterA GzipRuntimePinA GzipLocaleA
  GzipGetcRegistrationA GzipReadFileCasesA GzipReadFileReportedCasesA GzipReadFileLoopCasesA GzipReadSmallCopyCasesA GzipReadSmallCopyServicesA GzipReadAtCopyA GzipReadCopyCasesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
Module Seq := GzipReadRetrySequenceA.
Module Tr := GzipReadRetryTraceA.
Module Read := GzipGetcReadTraceA.
Module C := GzCallInstSA.
Import ListNotations. Local Open Scope Z_scope.
Module Site := GzipReadSiteA.
Module Model := SA_A39_model.
Module Trace := GzipReadRegularA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition ordinary (d:DS) n g := gz_mode g=GZ_READ /\ gz_again g=0 /\
  (GzReadM.gz_serious g && (gz_have g=?0))%bool=false /\ GzipGetcInvokeA.conditions g /\
  forall bytes g' gh, GzipGetcReadTraceA.read_n n g fuel (GzRdSFuel.GZ_RD_SFUEL g)
      (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 (Model.rd39_d4 d))=Prog.MRet ((bytes,g'),gh) -> Trace.ordinary bytes g'.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtPendingFileA GzipReadPendingSkipCasesA.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition from_inner d n g := exists D, 80<D<=ARM_STACK_A-SA_DS_FRAME /\
  GzipReadStaticCallA.at_handle resv (D-80) g n /\ ordinary d n g.

Lemma call d0 : Site.call_at resv (from_inner d0) d0.
Proof.
  intros F FB R s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip cap bits state kept found kit pin frm src width cursor
    (D & fits & inner & mode & idle & route & cond & outcomes).
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *.
  set (n:=Z.of_N (Model.rd39_b d0)) in *.
  assert (fits0:0<D<=ARM_STACK_A-SA_DS_FRAME) by lia.
  destruct (GzipReadInvokeA.prepare resv D F FB R d0 s m c0 sv idx e g p fc ctx inv0 room gzip cap
    state kit frm src cursor fits0) as (la & lib & prefix & inv & opened & hand & bounded & dpre & entered & scbuf).
  fold d in prefix,inv,opened,hand,dpre,entered. fold c in opened.
  destruct state as (fp & mem & frame & fake).
  eapply (GzipReadReturnA.join F FB R d m g p n s6 s10 s11 resv d0 s m0 c sv idx e D la lib);
    try solve [eassumption|apply Site.handles].
  apply GzipReadReturnA.reader_lift.
  unfold arm_regsSA. eapply (GzipReadOuterA.regular resv F D (ac_L F) R m s d (ac_lb F++la) lib
    (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F) p g n fuel (GzRdSFuel.GZ_RD_SFUEL g)
    ret (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
    a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
    s6 (wz p) (wz n) (wz (FB+272)) s10 s11 t3 t4 t5 t6 fr fc);
    try solve [assumption|exact (proj1 src)|exact (proj1 (proj2 (proj1 kit)))|lia].
  intros bytes g' dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib' after keep owned blocks rep data ids window.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr',fc',final,lib'.
  split;[reflexivity|]. repeat first [exact after|exact keep|exact owned|exact blocks|exact rep|exact data|exact ids|exact window|split].
Qed.

Definition covered d n g := gz_mode g<>GZ_READ \/ GzipReadWrongModeA.serious n g \/
  n=0 \/ GzipReadBufferedSiteA.available n g \/ from_inner d n g.

Theorem operation d : Site.accesses d (covered d) -> GzipReadOperationA.on_input resv d.
Proof.
  apply Site.operation_on_at.
  intros F FB R s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzip cap bits state kept found kit pin frm src width cursor [wrong|[serious|[zero|[buffered|inner]]]].
  - eapply GzipReadWrongModeA.call;eassumption.
  - eapply GzipReadSeriousA.call;eassumption.
  - eapply GzipReadRetrySiteA.call;eassumption.
  - eapply GzipReadBufferedSiteA.call;eassumption.
  - eapply (call d);eassumption.
Qed.

Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz RATP_A).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation pinned := (GzipRuntimePinA.pin psegsAS loc).
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Lemma idle_call D : dp<=D-80 -> D<=ARM_STACK_A-SA_DS_FRAME ->
  Site.call resv (fun n g=>gz_mode g=GZ_READ /\ gz_again g=0 /\
    (GzReadM.gz_serious g && (gz_have g=?0))%bool=false /\ GzipGetcInvokeA.conditions g /\ GzipReadStaticCallA.at_handle_pinned resv (D-80) g n).
Proof.
  intros fits ceiling F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip cap bits state kept found kit locale frm src width cursor (mode & idle & ready & cond & spec).
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *. set (n:=Z.of_N (Model.rd39_b d0)) in *.
  assert (depth:0<D<=ARM_STACK_A-SA_DS_FRAME) by (unfold dp in fits;lia).
  destruct (GzipReadInvokeA.prepare resv D F FB R d0 s m c0 sv idx e g p fc ctx inv0 room gzip cap state kit frm src cursor depth)
     as (la & lib & prefix & inv & opened & hand & bounded & dpre & entry & buffers). fold d in prefix,inv,opened,hand,dpre,entry. fold c in opened.
  destruct state as (fp & mem & frame & fake).
  assert (pin:pinned m thread).
  { eapply GzipRuntimePinA.make_pin.
    - exact (GzipLocaleA.pin0_after (arm_ctxA F FB) (winArmSA F FB) m m (ASpPresSA.presFA_refl AInstanceFSA.AI_SA _ _ m) (proj1 kit)).
    - assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA R m) by (unfold GzipReadReturnA.Opened.MemInvAo in opened;tauto).
      exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))). }
  set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *. set (q:=bv_unsigned (wz (ac_s1 F))-80).
  set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (L:=ac_L F) in *.
  set (Q:=GzipReadReturnA.returned F FB R d m g p n s6 s10 s11 D la lib).
  eapply (GzipReadReturnA.join F FB R d m g p n s6 s10 s11 resv d0 s m0 c sv idx e D la lib);
    try solve [eassumption|apply Site.handles].
  apply GzipReadReturnA.reader_lift.
  unfold arm_regsSA. eapply (GzipReadOuterA.enter resv D L R m s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g)
    ret (wz (ac_s1 F)) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 (wz p) (wz n) (wz (FB+272)) s10 s11 t3 t4 t5 t6 fr fc Q);
    try solve [eassumption|exact (proj1 src)|unfold dp in fits;lia].
  intros first u3 above changed wm saved entered present scbuf. fold q in above,changed,saved,entered |- *.
  assert (pin1:pinned first thread).
  { eapply (GzipRuntimePinA.across_stack C.gzc_RATPA loc ltac:(apply LocPin0InstSA.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity)
      m first q (bv_unsigned (wz (ac_s1 F))) pin);[exact above|].
    split;[exact wm|]. intros x out;apply changed;exact (conj out I). }
  pose proof entered as [(_ & relation & unique & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _ & ids & _)].
  set (stage:=fun (r:(list Z*gzst)*DS) sx Rx mx=>Tr.after g d (snd (fst r)) (snd r) ->
     impl Rx (lift (Seq.finish (fst r)) (snd r)) sx Q mx).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=Seq.tail n fuel (GzRdSFuel.GZ_RD_SFUEL g) g);[symmetry;apply Seq.idle_equal;assumption|].
  eapply (Seq.read resv R first d lib p g n fuel (GzRdSFuel.GZ_RD_SFUEL g) s _
     (fun r sx Rx mx=>stage r sx Rx mx /\ Tr.after g d (snd (fst r)) (snd r) /\
        exists gh,Read.read_n n g fuel (GzRdSFuel.GZ_RD_SFUEL g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (fst r,gh)) Q);
    first [exact present|exact mode|exact width|exact (proj1 (proj2 dpre))|idtac].
  - eapply Tr.read with (m:=first)(lib:=lib)(p:=p);first [exact width|exact present|exact mode|exact dpre|exact low|unfold tc in budget;lia|exact unique|idtac].
    eapply (GzipReadStaticCallA.run_pinned resv F (D-80) L R first s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g));
      first [eassumption|exact (proj1 src)|unfold dp in fits;lia|exact pin1|apply Nat.le_refl|idtac].
    intros bytes gx dx sx Rx i0 i1 i2 v1 v2 v3 v4 v5 v6 v7 i3 i4 i5 i6 frx fcx final libx readpost keep owned blocks repr data mapped window count trace.
    change (Tr.after g d gx dx) in trace. pose proof trace as (_ & _ & wb & _).
    pose proof (Read.returned_handle dx libx final p bytes gx repr owned wb) as hout.
    replace (ret_pc (pc 260)) with (pc 260) by (apply bv_eq;vm_compute;reflexivity).
    cbn [fst snd] in *. destruct (Seq.report bytes gx) eqn:route.
    + destruct bytes as [|b bs];[|discriminate]. apply D_DISPATCH_proofSA.implMDA_evtF_postSA.
      eapply (GzipReadRetryReportA.report resv (D-80) L R Rx first final s sx d dx lb lib libx fk (pc 260) (wz q) fc fcx lo B p g gx n);
        first [exact fits|exact width|exact (proj1 src)|exact entered|exact pin1|exact present|exact readpost|exact keep|exact blocks|
         exact hout|exact (proj1 (proj2 (proj1 repr)))|exact trace|exact route|exact window|idtac].
      intros answer dy sy Ry c0' c1' c2' a0' a1' a2' a3' a4' a5' a6' a7' c3' c4' c5' c6' fry fcy mm liby joined listed bkeep fresh' live fields win.
      pose proof joined as [(_ & _ & _ & _ & hp & relation' & _) _].
      pose proof (GzipReadRetryFactsA.map L Ry sy mm d dy lb lib liby fk g answer hp relation relation' ids (proj2 present) live listed fresh') as mapping.
      eapply evtF_mono;[eapply (GzipReadRetryLeaveA.reported_with resv D tx L R Ry m first mm s sy d dy lb lib liby fk fc lo B p g n);
          first [exact width|exact entry|exact hand|exact changed|exact wm|exact saved|exact joined|unfold dp in fits;lia]|].
      intros ms (-> & outer). exists c0',c1',c2',a1',a2',a3',a4',a5',a6',a7',c3',c4',c5',c6',fry,fcy,mm,liby.
      split;[reflexivity|]. split;[exact outer|]. split;[exact listed|]. split;[exact live|]. split;[exact bkeep|]. split;[exact fields|].
      split;[|exact (conj mapping win)]. split;[split;[cbn;tauto|apply bytes_at_nil;split;num]|].
      unfold wr_at;split;[num|]. split;[num|]. intros j r;cbn in r;lia.
    + eapply Seq.returned;[exact route|]. eapply evtF_mono.
      { eapply (GzipReadAfterA.finish resv D tx L R Rx m first final s sx d dx lb lib libx fk fc lo B p g gx n);
          try solve [eassumption|unfold dp in fits;lia].
        intros empty good. apply (Seq.ordinary bytes gx route);[destruct bytes;[reflexivity|cbn in empty;lia]|exact good]. }
      intros ms (a1' & -> & full). exists i0,i1,i2,a1',v2,v3,v4,v5,v6,v7,i3,i4,i5,i6,frx,fcx,final,libx.
      split;[reflexivity|]. exact (conj full (conj keep (conj owned (conj blocks (conj repr (conj data (conj mapped window))))))).
  - intros [bs gx] dx sx Rx mx [continuation [facts _]]. exact (continuation facts).
Qed.

Definition needed D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadFileCasesA.needed_pinned resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Lemma on_selected D d : dp<=D-80 -> D<=ARM_STACK_A-SA_DS_FRAME ->
  (forall idx g, DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) ->
    gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious 0 g -> GzipGetcInvokeA.conditions g) ->
  Site.accesses d (fun n g=>gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
    GzipReadStaticCallA.at_handle_pinned resv (D-80) (GzipGetcRegistrationA.read_handle g) n) ->
  GzipReadOperationA.on_input resv d.
Proof.
  intros fits ceiling table. apply Site.operation_on_at.
  intros F FB R s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzip cap bits state kept found kit locale frm src width cursor residual.
  set (n:=Z.of_N (Model.rd39_b d)) in *.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong];[|eapply GzipReadWrongModeA.call;eassumption].
  destruct (Z.eq_dec n 0) as [zero|positive];[eapply GzipReadRetrySiteA.call;eassumption|].
  assert (status:GzipReadWrongModeA.serious n g \/ ~GzipReadWrongModeA.serious n g).
  { unfold GzipReadWrongModeA.serious. destruct (GzReadM.gz_serious g),(Z.eq_dec (gz_again g) 0),(Z.eq_dec (gz_have g) 0);intuition congruence. }
  destruct status as [reject|accepted];[eapply GzipReadSeriousA.call;eassumption|].
  pose proof found as (_ & slot & _ & payload & _).
  assert (cond:GzipGetcInvokeA.conditions g).
  { eapply (table idx);[now rewrite <-slot|exact mode|exact accepted]. }
  pose proof (residual mode accepted) as inner.
  unfold GzipGetcRegistrationA.read_handle in inner. destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
  - assert (route:(GzReadM.gz_serious g && (gz_have g=?0))%bool=false).
    { unfold GzipReadWrongModeA.serious in accepted. destruct (GzReadM.gz_serious g),(Z.eqb_spec (gz_have g) 0);cbn;intuition congruence. }
    eapply (idle_call D fits ceiling);try eassumption. exact (conj mode (conj idle (conj route (conj cond inner)))).
  - eapply GzipReadRetryPositiveA.call;try eassumption. split;[exact mode|]. split;[exact pending|]. split;[exact cond|].
    exists D;exact (conj fits (conj ceiling inner)).
Qed.

Lemma on_model D d : dp<=D-80 -> D<=ARM_STACK_A-SA_DS_FRAME ->
  GzipGetcRegistrationA.model_table (d_h d) -> Site.accesses d (needed D) -> GzipReadOperationA.on_input resv d.
Proof.
  intros fits ceiling table selected. apply (on_selected D d fits ceiling).
  - intros idx g payload mode _. exact (GzipGetcRegistrationA.read_of_model _ idx g table payload mode).
  - unfold Site.accesses in *. destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
    intros mode accepted. apply GzipReadFileCasesA.reduce_pinned;[unfold dp in fits;lia|apply Site.request_bound|exact (selected mode accepted)].
Qed.

Definition dispatch_at_depth D (fits:dp<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed D))
    (fun d guard=>on_model D d fits ceiling (proj1 guard) (proj2 guard)).
Definition dispatch := dispatch_at_depth (dp+80) ltac:(lia) ltac:(unfold dp,ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_after_report D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadFileReportedCasesA.needed resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Lemma on_model_after_report D d : GzipReadFileReportedCasesA.depth<=D-80 -> D<=ARM_STACK_A-SA_DS_FRAME ->
  GzipGetcRegistrationA.model_table (d_h d) -> Site.accesses d (needed_after_report D) -> GzipReadOperationA.on_input resv d.
Proof.
  intros fits ceiling table selected. apply (on_model D d);[unfold GzipReadFileReportedCasesA.depth in fits;lia|exact ceiling|exact table|].
  unfold Site.accesses in selected |- *. destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. apply GzipReadFileReportedCasesA.cover_reported;[exact fits|pose proof (Site.request_bound d);lia|exact (selected mode accepted)].
Qed.
Definition dispatch_after_report_at_depth D (fits:GzipReadFileReportedCasesA.depth<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_after_report D))
    (fun d guard=>on_model_after_report D d fits ceiling (proj1 guard) (proj2 guard)).
Definition dispatch_after_report := dispatch_after_report_at_depth (GzipReadFileReportedCasesA.depth+80)
  ltac:(lia) ltac:(unfold GzipReadFileReportedCasesA.depth,dp,ARM_STACK_A,SA_DS_FRAME;lia).

Definition needed_after_reload D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadFileReportedCasesA.needed_after_reload resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma after_reload_access D d : 4416<=D-80 ->
  Site.accesses d (needed_after_reload D) -> Site.accesses d (needed_after_report D).
Proof.
  intros fits selected. unfold Site.accesses in selected |- *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. apply GzipReadFileReportedCasesA.cover_reload;
    [exact fits|pose proof (Site.request_bound d);lia|exact (selected mode accepted)].
Qed.

Definition dispatch_after_reload_at_depth D (fits:GzipReadFileReportedCasesA.depth<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_after_reload D))
    (fun d guard=>on_model_after_report D d fits ceiling (proj1 guard) (after_reload_access D d
      ltac:(unfold GzipReadFileReportedCasesA.depth,GzStackDepthsSA.GZERROR_STACK_SA in fits;lia) (proj2 guard))).
Definition dispatch_after_reload := dispatch_after_reload_at_depth (GzipReadFileReportedCasesA.depth+80)
  ltac:(lia) ltac:(unfold GzipReadFileReportedCasesA.depth,dp,ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_after_loop D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadFileLoopCasesA.needed resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma after_loop_access D d : 33040<=D-80 ->
  Site.accesses d (needed_after_loop D) -> Site.accesses d (needed D).
Proof.
  intros depth selected. unfold Site.accesses in selected |- *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. apply GzipReadFileLoopCasesA.cover;[exact depth|pose proof (Site.request_bound d);lia|exact (selected mode accepted)].
Qed.

Definition dispatch_after_loop_at_depth D (fits:33040<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_after_loop D))
    (fun d guard=>on_model D d ltac:(unfold dp;lia) ceiling (proj1 guard) (after_loop_access D d fits (proj2 guard))).
Definition dispatch_after_loop := dispatch_after_loop_at_depth (33040+80)
  ltac:(lia) ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_copy D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadFileLoopCasesA.needed_copy resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma copy_access D d : 33040<=D-80 -> Site.accesses d (needed_copy D) -> Site.accesses d (needed D).
Proof.
  intros depth selected. unfold Site.accesses in selected |- *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. apply GzipReadFileLoopCasesA.cover_copy;[exact depth|pose proof (Site.request_bound d);lia| |exact (selected mode accepted)].
  exact (GzipReadFileLoopCasesA.public_status g accepted).
Qed.

Definition dispatch_copy_at_depth D (fits:33040<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_copy D))
    (fun d guard=>on_model D d ltac:(unfold dp;lia) ceiling (proj1 guard) (copy_access D d fits (proj2 guard))).
Definition dispatch_copy := dispatch_copy_at_depth (33040+80) ltac:(lia) ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_outside_copy D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadSmallCopyCasesA.outside resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma outside_copy_access D d : 4624<=D-80 ->
  (forall n,0<n<=32768 -> GzipReadSmallCopyServicesA.reported resv (D-80) n) ->
  Site.accesses d (needed_outside_copy D) -> Site.accesses d (needed_copy D).
Proof.
  intros depth report residual. unfold Site.accesses in residual |- *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. pose proof (Site.request_bound d) as bound.
  apply GzipReadSmallCopyServicesA.cover;[exact depth|lia|intros positive;apply report;lia|exact (residual mode accepted)].
Qed.

Definition dispatch_small_copy_at_depth D (fits:33248<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME)
    (report:forall n,0<n<=32768 -> GzipReadSmallCopyServicesA.reported resv (D-80) n) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_outside_copy D))
    (fun d guard=>on_model D d ltac:(unfold dp;lia) ceiling (proj1 guard)
      (copy_access D d ltac:(lia) (outside_copy_access D d ltac:(lia) report (proj2 guard)))).
Definition dispatch_empty_copy_at_depth D (fits:33248<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  dispatch_small_copy_at_depth D fits ceiling (fun n width=>GzipReadAtCopyA.reported resv (D-80) n fits width).
Definition dispatch_empty_copy := dispatch_empty_copy_at_depth (33248+80) ltac:(lia)
  ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_outside_file D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadCopyCasesA.outside resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma file_access D d : 33248<=D-80 -> Site.accesses d (needed_outside_file D) -> Site.accesses d (needed D).
Proof.
  intros depth residual. apply copy_access;[lia|]. apply outside_copy_access;[lia|intros n size;exact (GzipReadAtCopyA.reported resv (D-80) n depth size)|].
  unfold Site.accesses in residual |- *. destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. apply GzipReadCopyCasesA.cover;[exact depth|pose proof (Site.request_bound d);lia|exact (residual mode accepted)].
Qed.

Definition dispatch_file_copy_at_depth D (fits:33248<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_outside_file D))
    (fun d guard=>on_model D d ltac:(unfold dp;lia) ceiling (proj1 guard) (file_access D d fits (proj2 guard))).
Definition dispatch_file_copy := dispatch_file_copy_at_depth (33248+80) ltac:(lia) ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia).
Definition needed_outside_seek D n g :=
  gz_mode g=GZ_READ -> ~GzipReadWrongModeA.serious n g ->
  GzipReadPendingSkipCasesA.outside resv (D-80) (GzipGetcRegistrationA.read_handle g) n.

Local Lemma seek_access D d : 33248<=D-80 ->
  (forall n,0<n<=32768 -> GzipReadAtPendingFileA.services resv (D-80) n) ->
  Site.accesses d (needed_outside_seek D) -> Site.accesses d (needed D).
Proof.
  intros depth leaves residual. apply file_access;[exact depth|]. unfold Site.accesses in residual |- *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  intros mode accepted. pose proof (Site.request_bound d) as width.
  apply GzipReadPendingSkipCasesA.cover;[exact depth|lia|intros;apply leaves;lia|exact (residual mode accepted)].
Qed.

Definition dispatch_pending_copy_at_depth D (fits:33248<=D-80) (ceiling:D<=ARM_STACK_A-SA_DS_FRAME)
    (leaves:forall n,0<n<=32768 -> GzipReadAtPendingFileA.services resv (D-80) n) :=
  GzipReadOperationA.dispatch_on resv (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d (needed_outside_seek D))
    (fun d guard=>on_model D d ltac:(unfold dp;lia) ceiling (proj1 guard) (seek_access D d fits leaves (proj2 guard))).
End Read.
