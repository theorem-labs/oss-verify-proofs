(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzErrorS GzReadM GzReadRun GzReadFacts DslZlibS ZHooksS StrError GzipAvailModel GzipAvailFailedModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP SysCellsP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU GzOpenSAU AddrAUS GzRepsCAU GzCallAU GzCallInstSAU ArmStmtSAU GzReadSAUW2 GzReadSAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadRetryFactsAU GzipAvailReportedAU GzipAvailFailedReturnAU GzipAvailDiagnosticKeepAU PublicWriteFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module F:=GzipAvailFrameAU.
Module H:=GzipAvailFailedModel. Module E:=GzipAvailFailedRepresentationAU. Module X:=GzipAvailEffectAU.
Module A:=GzipAvailKeepAU. Module K:=GzipReadRetryFactsAU.
Module J:=GzipAvailReportedAU. Module I:=GzipAvailInputAU.
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).
Lemma read_post p h m table :
  GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m table p h -> GzReadM.gz_rhinv h ->
  GzReadRun.gz_wq h -> GzReadRun.gz_ui h -> gz_how h<>COPY ->
  S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (-1,h) m table.
Proof.
  intros handle read wq ui nc. unfold S.rd_hpostW2A,GzReadSAU.rd_hpostA;cbn [snd].
  split;[exact (conj handle read)|]. split;[exact wq|]. split;[exact ui|]. contradiction.
Qed.

Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rd:=(S.rdo_contractBKDHA (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition reporting (g:gzst) (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) :=
  let n:=gz_size g-gz_avail_in g in let '(r,got,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0 in
  r= -1 /\ GzipReadFileErrorModel.report er got.
Theorem call D p g a1 a2 : 208+depth<=D -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  rd D GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (reporting g) (fun m _ tp=>strong m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       S.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a))).
Proof.
  intros deep errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B (addr & _ & _) entry represented owned (read & size & wq & ui & nc) cases pin _ _.
  set (sys:=DslZlibS.zt_sys (DState.d_t d)) in *. set (n:=gz_size g-gz_avail_in g) in *.
  unfold reporting in cases;fold n sys in cases.
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] er] eqn:eval. destruct cases as [-> failed].
  pose proof (J.call resv D L R m st d lb lib fk p g lo B ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
     s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc got sy er deep addr size errors eof entry pin represented owned read eval failed) as run.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in run |- *.
  eapply SysStepF.implF_epost_evtF;[exact run|].
  intros [[[code h] dx] sx] Rx ms (-> & mf & bi & ii & obj & self & nin & off & bs & j & input & blocks & pre & prefix &
    repr & own & read0 & frame & spans & mono & service & fresh & alloc & shape).
  set (table:=tbl d lib) in *. set (staged:=F.state d sy er) in *. set (prior:=H.before g bi ii got er) in *.
  eapply evtF_mono.
  { exact (GzipAvailFailedReturnAU.call resv D L R mf st staged lb lib fk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       f fc lo B p prior (gz_avail_in g) (ab3_addr obj) (gz_size g) (Z.of_nat (length got)) er j h dx sx Rx ms deep pre repr own frame service). }
  intros last (fx & fcx & libx & back & post & bk & listed & final & living & lookup).
  set (mx:=ms_mem last) in *. pose proof input as [ident hit _ fit _ _ _ _ _ _ _ _ _ _ _].
  assert (names:gz_blks prior=gz_blks g) by (unfold prior;rewrite H.before_set;unfold gz_blks;rewrite ident;reflexivity).
  assert (fp:forall a,GzStateBlkA.gzfpA table p prior a <-> GzStateBlkA.gzfpA table p g a).
  { intros a;unfold GzStateBlkA.gzfpA;rewrite names. unfold prior;rewrite H.before_set;reflexivity. }
  assert (parent:F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA table p g a \/ False) lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|
       exact prefix|exact post].
    - intros a [already|change];[exact already|left]. apply (proj1 (fp a)).
      exact (PublicWriteFrameAU.w0_errx_fpA table p prior a (proj1 own) change). }
  pose proof represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  assert (wide:munch (X.writes (bv_unsigned sp-D) (bv_unsigned sp) p (ab3_addr obj) (gz_size g) tp) m mf).
  { eapply munch_weaken;[|exact spans]. intros at_byte away;unfold E.writes,X.writes,GzipAvailFinishAU.stores,F.writes in *;
    cbn [outside List.app] in *;tauto. }
  destruct (A.preserve resv D GzReadP.GZAVAIL_TICKS_S L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self entry blocks owned apart ident hit fit wide mono)
    as (fields & bufs & _).
  destruct (GzipAvailDiagnosticKeepAU.output resv D GzReadP.GZAVAIL_TICKS_S L R mf st staged lb lib fk ra sp tp fc lo B p prior sx dx mx libx fcx Rx
      pre repr own post) as (cursor & buf).
  pose proof pre as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof post as [(_ & _ & _ & _ & heapx & relationx & _) _].
  pose proof (K.map L Rx sx mx staged dx lb lib libx fk prior h heapx relation relationx ids own living listed fresh) as mapped.
  assert (rd:GzReadM.gz_rhinv h) by (rewrite shape;eapply GzReadFacts.rhinv_error_m;[exact read0|right;right;left;reflexivity]).
  assert (invs:GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY).
  { rewrite shape;unfold prior;rewrite H.before_set;destruct alloc;exact (conj wq (conj ui nc)). }
  destruct back as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & equal).
  exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fx,fcx,mx,libx. split;[exact equal|]. split;[exact parent|]. split;[exact listed|].
  split;[|split;[exact Logic.I|]]. 
  - destruct living as (uniq & members & distinct). split;[exact uniq|]. split;[|exact distinct].
    intros id present;destruct (members id present) as (k & known & member). exists k;split;[exact known|apply in_or_app;now right].
  - destruct invs as (wq' & ui' & nc');split;[exact (read_post p h mx (tbl dx libx) final rd wq' ui' nc')|].
    split;[unfold S.blk_mkeepA in *;rewrite names in mapped;exact mapped|]. split.
    + intros a band;rewrite (cursor a band). apply fields;[lia|unfold GzipAvailCellsAU.kept;lia].
    + intros bo oo k out mapped0 a inside. rewrite (buf bo oo k ltac:(unfold prior;rewrite H.before_set;exact out) mapped0 a inside).
      exact (bufs bo oo k out mapped0 a inside).
Qed.
End Public.
