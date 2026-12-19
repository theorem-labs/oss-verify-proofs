(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk FP Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSiteA GzipReadReturnA GzipReadOperationA SA_A39_model SA_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcIdleA GzipRuntimePinA GzipLocaleA GzipGetcInvokeA GzipGetcRetryComposeA GzipReadRetryFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Site := GzipReadSiteA.
Module Model := SA_A39_model.
Module After := GzipReadReturnA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Module C := GzCallInstSA.
Local Notation io := AddrAS.d_sc_io.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation AI := AInstanceFSA.AI_SA.

Module Facts := GzipReadRetryFactsA.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation thread := (wz RATP_A).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation pinned := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation tab d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation touched d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryEntryA GzipReadRetryInputA GzipReadRetryTraceA
 GzipReadRetrySequenceA GzipReadRetryFrameA GzipReadRetryReportA GzipReadRetryLeaveA GzipReadAfterA GzipReadInvokeA GzipReadStaticCallA GzipGetcReadTraceA
 GzipGetcRegistrationA GzipReadAtBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AFpZoneSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation cleared g := (gz_error_m g 0 None None).
Module Seq := GzipReadRetrySequenceA.
Module Tr := GzipReadRetryTraceA.
Module Read := GzipGetcReadTraceA.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Definition from_inner n g := gz_mode g=GZ_READ /\ gz_again g<>0 /\ GzipGetcInvokeA.conditions g /\
  exists depth, dp<=depth-80 /\ depth<=ARM_STACK_A-SA_DS_FRAME /\ GzipReadStaticCallA.at_handle_pinned resv (depth-80) (cleared g) n.

Theorem call : Site.call resv from_inner.
Proof.
  intros F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip cap bits state kept found kit locale frm src width cursor (mode & retry & cond & D & fits & maxdepth & spec).
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *. set (n:=Z.of_N (Model.rd39_b d0)) in *.
  assert (depth:0<D<=ARM_STACK_A-SA_DS_FRAME) by (unfold dp in fits;lia).
  destruct (GzipReadInvokeA.prepare resv D F FB R d0 s m c0 sv idx e g p fc ctx inv0 room gzip cap state kit frm src cursor depth)
     as (la & lib & prefix & inv & opened & hand & bounded & dpre & entry & buffers). fold d in prefix,inv,opened,hand,dpre,entry. fold c in opened.
  destruct state as (fp & mem & frame & fake). pose proof ctx as (ok & stack & block & len & reserved).
  assert (pin:pinned m thread).
  { eapply GzipRuntimePinA.make_pin.
    - exact (GzipLocaleA.pin0_after (arm_ctxA F FB) (winArmSA F FB) m m (ASpPresSA.presFA_refl AI _ _ m) (proj1 kit)).
    - assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA R m) by (unfold After.Opened.MemInvAo in opened;tauto).
      exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))). }
  set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *. set (q:=bv_unsigned (wz (ac_s1 F))-80).
  set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (L:=ac_L F) in *. set (h:=cleared g).
  set (Q:=After.returned F FB R d m g p n s6 s10 s11 D la lib).
  eapply (After.join F FB R d m g p n s6 s10 s11 resv d0 s m0 c sv idx e D la lib);
    try solve [eassumption|apply Site.handles].
  apply After.reader_lift.
  unfold arm_regsSA. eapply (GzipReadRetryEntryA.start resv D L R m s d lb lib fk lo B p g n fuel (GzRdSFuel.GZ_RD_SFUEL g)
    ret (wz (ac_s1 F)) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 (wz p) (wz n) (wz (FB+272)) s10 s11 t3 t4 t5 t6 fr fc Q);
    try solve [eassumption|exact (proj1 src)].
  intros first now s1 d1 lib1 R1 i0 i1 i2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr1 fc1 changed wm saved child present whole k1 lk1 b1 fresh1
    tick sys errno resumed pin1 buf1 updated. fold q in changed,saved,child,whole,resumed |- *. fold h in resumed,updated |- *.
  assert (fp1:fpA F R1).
  { change (fpA (arm_ctxA F FB) R1). eapply (AFpZoneSA.fpA_fpk_minvc AI _ _ (arm_ctxA F FB) R R1 R d s m c);
       first [exact mem|exact fp|exact (proj1 (proj1 whole))|exact (proj1 (ArmFrameKitSA.arm_site_ofSA _ _ ok block))]. }
  pose proof (GzipReadRetryInputA.read_state g d d1 sys errno dpre) as dpre1. fold h in dpre1.
  pose proof resumed as [(heap1 & rel1 & nd1 & _) (_ & _ & _ & _ & _ & _ & _ & low1 & budget1 & _)].
  pose proof child as [(_ & rel & _ ) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  assert (folded:forall sy dy Ry final lib' fc' v,
    GzipGetcIdleA.native_post (D-80) (wz q) thread L R1 lb lib1 fk (fun a=>touched d1 lib1 p h a \/ GzReadP.in_buf io n a)
      lo now sy dy final lib' fc' B Ry ->
    GzCallA.gz_lkeepA d1 dy lib1 lib' -> GzCallA.gz_bkeepA d1 dy lib1 (touched d1 lib1 p h) -> Facts.fresh d1 dy ->
    GzStateBlkA.gz_in_heapA (tab dy lib') v lib' ->
    GzipGetcIdleA.native_post (D-80) (wz q) thread L R lb lib fk (fun a=>touched d lib p g a \/ GzReadP.in_buf io n a)
      lo first sy dy final lib' fc' B Ry /\ GzCallA.gz_lkeepA d dy lib lib' /\ GzCallA.gz_bkeepA d dy lib (touched d lib p g) /\
      GzReadSAW2.blk_mkeepA g v (tab d lib) (tab dy lib')).
  { intros sy dy Ry final lib' fc' v step keep blocks fresh owned.
    destruct (GzipGetcRetryComposeA.compose_for resv (D-80) tc L R R1 Ry first now final s s1 sy d d1 dy lb lib lib1 lib' fk
      (pc 236) (wz q) thread fc fc1 fc' lo B p g (GzReadP.in_buf io n) child present whole k1 lk1 tick step keep fresh) as (joined & listed).
    split;[exact joined|]. split;[exact listed|]. split.
    - exact (GzipReadRetryFrameA.cleared_blocks resv (D-80) tc L R R1 first s d lb lib fk (pc 236) (wz q) thread fc lo B p g
        s1 d1 now lib1 fc1 dy child present whole k1 lk1 b1 blocks).
    - pose proof step as [(_ & _ & _ & _ & hp & relation & _) _].
      apply (Facts.map L Ry sy final d dy lb lib lib' fk g v hp rel relation ids (proj2 present) owned listed).
      intros x a hit. destruct (fresh x a hit) as [kept1|high];[apply fresh1;exact kept1|right;lia]. }
  set (stage:=fun (r:(list Z*gzst)*(dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj)) sx Rx mx=>Tr.after h d1 (snd (fst r)) (snd r) ->
     impl Rx (lift (Seq.finish (fst r)) (snd r)) sx Q mx).
  eapply (Seq.read resv R1 now d1 lib1 p h n fuel (GzRdSFuel.GZ_RD_SFUEL g) s1 _
     (fun r sx Rx mx=>stage r sx Rx mx /\ Tr.after h d1 (snd (fst r)) (snd r) /\
        exists gh,Read.read_n n h fuel (GzRdSFuel.GZ_RD_SFUEL g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)=Prog.MRet (fst r,gh)) Q);
    first [exact updated|exact mode|exact width|exact (proj1 (proj2 dpre1))|idtac].
  - eapply Tr.read with (m:=now)(lib:=lib1)(p:=p);first [exact width|exact updated|exact mode|exact dpre1|exact low1|unfold tc in budget1;lia|exact nd1|idtac].
    eapply (GzipReadStaticCallA.run_pinned resv F (D-80) L R1 now s1 d1 lb lib1 fk lo B p h n fuel (GzRdSFuel.GZ_RD_SFUEL g));
      first [exact spec|exact width|exact (proj1 src)|unfold dp in fits;lia|exact resumed|exact fp1|exact buf1|exact pin1|
        exact updated|exact mode|exact (GzipGetcInvokeA.clear g cond)|exact bounded|exact dpre1|apply Nat.le_refl|idtac].
    intros bytes gx dx sx Rx u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 frx fcx final libx readpost keep owned blocks repr data mapx window count trace.
    change (Tr.after h d1 gx dx) in trace. pose proof trace as (fresh & self & wb & owned_new & sch & cfg & ticks & wf & erange).
    pose proof (Read.returned_handle dx libx final p bytes gx repr owned wb) as hout.
    change (ret_pc (pc 260)) with (pc 260) || replace (ret_pc (pc 260)) with (pc 260) by (apply bv_eq;vm_compute;reflexivity).
    cbn [fst snd] in *. destruct (Seq.report bytes gx) eqn:route.
    + destruct bytes as [|b bs];[|discriminate]. apply D_DISPATCH_proofSA.implMDA_evtF_postSA.
      eapply (GzipReadRetryReportA.report resv (D-80) L R1 Rx now final s1 sx d1 dx lb lib1 libx fk (pc 260) (wz q) fc1 fcx lo B p h gx n);
        first [exact fits|exact width|exact (proj1 src)|exact resumed|exact pin1|exact updated|exact readpost|exact keep|exact blocks|
         exact hout|exact (proj1 (proj2 (proj1 repr)))|exact trace|exact route|exact window|idtac].
      intros answer dy sy Ry c0' c1' c2' a0' a1' a2' a3' a4' a5' a6' a7' c3' c4' c5' c6' fry fcy mm liby second k2 b2 fresh' live fields win.
      destruct (folded sy dy Ry mm liby fcy answer second k2 b2 fresh' live) as (joined & listed & bkeep & mapped).
      eapply evtF_mono;[eapply (GzipReadRetryLeaveA.reported resv D tx L R Ry m first mm s sy d dy lb lib liby fk fc lo B p g n);
          first [exact width|exact entry|exact hand|exact changed|exact wm|exact saved|exact joined|unfold dp in fits;lia]|].
      intros ms (-> & outer). exists c0',c1',c2',a1',a2',a3',a4',a5',a6',a7',c3',c4',c5',c6',fry,fcy,mm,liby.
      split;[reflexivity|]. split;[exact outer|]. split;[exact listed|]. split;[exact live|]. split;[exact bkeep|]. split;[exact fields|].
      split;[|exact (conj mapped win)]. split;[split;[cbn;tauto|apply bytes_at_nil;split;num]|].
      unfold wr_at;split;[num|]. split;[num|]. intros j r;cbn in r;lia.
    + eapply Seq.returned;[exact route|]. destruct (folded sx dx Rx final libx fcx gx readpost keep blocks fresh owned) as (joined & listed & bkeep & mapped).
      eapply evtF_mono.
      { eapply (GzipReadRetryLeaveA.settled resv D tx L R Rx m first final s sx d dx lb lib libx fk fc lo B p g gx n);try solve [eassumption|unfold dp in fits;lia].
        intros empty good. apply (Seq.ordinary bytes gx route);[destruct bytes;[reflexivity|cbn in empty;lia]|exact good]. }
      intros ms (a1' & -> & full). exists u0,u1,u2,a1',v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,frx,fcx,final,libx.
      split;[reflexivity|]. exact (conj full (conj listed (conj owned (conj bkeep (conj repr (conj data (conj mapped window))))))).
  - intros [bs gx] dx sx Rx mx [continuation [facts _]]. exact (continuation facts).
Qed.
Theorem operation d : Site.accesses d from_inner -> GzipReadOperationA.on_input resv d.
Proof. exact (Site.operation_on resv _ call d). Qed.
Definition dispatch := GzipReadOperationA.dispatch_on resv (fun d=>Site.accesses d from_inner) operation.
Definition pending n g := gz_mode g=GZ_READ /\ gz_again g<>0 /\
  exists depth,dp<=depth-80 /\ depth<=ARM_STACK_A-SA_DS_FRAME /\ GzipReadStaticCallA.at_handle_pinned resv (depth-80) (cleared g) n.

Lemma on_model d : GzipGetcRegistrationA.model_table (d_h d) -> Site.accesses d pending -> GzipReadOperationA.on_input resv d.
Proof.
  intros table selected. apply operation. unfold Site.accesses,GzRdArmsS.gz_of in selected |- *.
  destruct (Model.rd39_w d) as [[slot e]|] eqn:found;[|exact I].
  destruct (DslState.h_p e) as [o|] eqn:payload;[|exact I]. destruct o;try exact I.
  destruct selected as (mode & retry & spec). split;[exact mode|]. split;[exact retry|]. split;[|exact spec].
  apply (GzipGetcRegistrationA.read_of_model (d_h d) slot _ table);[rewrite <- (Site.selected_handle d slot e found);exact payload|exact mode].
Qed.
Definition buffered n g := gz_mode g=GZ_READ /\ gz_again g<>0 /\ gz_skip g=0 /\ 0<n<=gz_have g.
Lemma buffered_on_model d : GzipGetcRegistrationA.model_table (d_h d) -> Site.accesses d buffered -> GzipReadOperationA.on_input resv d.
Proof.
  intros table selected. apply on_model;[exact table|]. unfold Site.accesses in *.
  destruct (GzRdArmsS.gz_of (Model.rd39_w d)) as [[[i e] g]|];[|exact I].
  destruct selected as (mode & retry & skip & take). split;[exact mode|]. split;[exact retry|].
  exists (dp+80). split;[lia|]. split;[unfold dp,ARM_STACK_A,SA_DS_FRAME;lia|].
  apply GzipReadStaticCallA.add_runtime,GzipReadAtBufferA.at_handle;[unfold dp;lia|pose proof (Site.request_bound d);lia|exact skip|exact (proj2 take)].
Qed.
Definition dispatch_on_model := GzipReadOperationA.dispatch_on resv
  (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d pending) (fun d guard=>on_model d (proj1 guard) (proj2 guard)).
Definition buffered_dispatch := GzipReadOperationA.dispatch_on resv
  (fun d=>GzipGetcRegistrationA.model_table (d_h d) /\ Site.accesses d buffered) (fun d guard=>buffered_on_model d (proj1 guard) (proj2 guard)).
End Caller.
