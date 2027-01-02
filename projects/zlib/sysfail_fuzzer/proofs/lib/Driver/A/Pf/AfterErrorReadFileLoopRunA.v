(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileModel GzipReadFileRetryModel
  GzipReadFileReloadModel GzipReadFileErrorModel GzipReadFileEofModel GzipReadFileLoopModel SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzWriteSA GzRepsCA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileStartFrameA GzipReadFileHandleA
  GzipReadFileFrameA GzipReadFileLoopLiftA AfterErrorReadFileLoopSuccessA AfterErrorReadFileLoopReportA AfterErrorReadFileReportedReturnA
  GzipReadFileRetryStepA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Module Model := GzipReadFileLoopModel.
Module Reload := GzipReadFileReloadModel.
Module Retry := GzipReadFileRetryModel.
Module File := GzipReadFileModel.
Module Lift := GzipReadFileLoopLiftA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation impl := ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ticks := GzipReadAfterErrorBudgetA.remaining.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation err d := (DslZlibS.zt_errno (DState.d_t d)).

Definition frame_at {rc:runConstT} resv D T pc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g prior ms :=
  let offset:=count prior in let len:=n-offset in let top:=bv_unsigned sp in
  exists suffix j0 j8 j56 r2 r4 r9 link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    ms=F.grd_ms2A pc p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9 link gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
    Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B /\ pin m tp /\ handle m d lib p g /\
    F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    GzReadSA.buf_bytesA io prior m /\ rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix].

Definition frame {rc:runConstT} resv D := @frame_at rc resv D ticks (AddrAS.f_gz_read+848).

Definition header {rc:runConstT} resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g prior ms :=
  let offset:=count prior in let len:=n-offset in
  0<=offset<n /\ gz_mode g=GZ_READ /\ gz_how g=COPY /\ gz_have g=0 /\ gz_eof g=0 /\ gz_skip g=0 /\
  GzipReadFileHandleA.room g len /\ frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms.

Definition result {rc:runConstT} D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v :=
  AfterErrorReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (fst (fst v)) (snd (fst v)) (snd v).

 
Definition buffered {rc:runConstT} resv D n ff extra out : Prop :=
  match out with
  | Model.Buffered fuel len prior g system errno =>
    forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d ms,
      sy d=system -> err d=errno -> 0<len<=Z.of_nat fuel -> len=n-count prior -> 0<len<2*gz_size g ->
      header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
      impl R (lift resv (Lift.program (fuel+extra)%nat ff n prior g) d) st
        (result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms
  | _ => True
  end.



Theorem direct_turn {rc:runConstT} resv D n ff fuel L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms :
  33040<=D -> n<=32768 -> 2*gz_size g<=n-count prior ->
  header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
  (forall r bytes next final cut, r<0 -> bytes<>[] -> Reload.load g (n-count prior) (sy d)=(r,bytes,next,SysState.EAGAIN) ->
    let di:=GzipReadFileFrameA.state d next SysState.EAGAIN in let gi:=Retry.resumed g bytes in
    header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 final di gi (prior++bytes) cut ->
    impl R (lift resv (Lift.program fuel ff n (prior++bytes) gi) di) st
      (result D L R final di lb lib fk p gi n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cut) ->
  impl R (lift resv (Lift.program (S fuel) ff n prior g) d) st
    (result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros deep width large ready resume.
  set (offset:=count prior) in *. set (len:=n-offset) in *.
  pose proof ready as (progress & mode & how & empty & eof & skip & room & suffix & j0 & j8 & j56 &
     r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc &
     -> & pre & runtime & hand & frame & prefix & tail). fold offset len in progress,room,frame,tail |- *.
  assert (can_read:File.direct g len) by (unfold File.direct;tauto).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as wf.
  destruct (Reload.load g len (sy d)) as [[[r bytes] next] errno] eqn:trace.
  destruct (Z.ltb_spec r 0) as [negative|nonnegative].
  - destruct ((errno=?SysState.EAGAIN) && negb (length bytes=?0)%nat)%bool eqn:again.
    + apply Bool.andb_true_iff in again as [code data]. apply Z.eqb_eq in code;subst errno.
      assert (nonempty:bytes<>[]) by (intro none;rewrite none in data;discriminate).
      eapply (Lift.retry resv R fuel ff n prior g d st _ _ r bytes next);
        [unfold len,offset in *;lia|exact can_read|exact wf|exact negative|exact nonempty|exact trace|].
      apply A_zallocA.implMDA_prefix.
      eapply evtF_mono;[exact (GzipReadFileRetryStepA.run resv D ticks L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
        ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
        fr fc r bytes next ltac:(lia) progress width large mode how empty eof pre runtime hand frame prefix tail trace negative nonempty room)|].
      intros cut (i0 & i1 & i2 & b1 & b2 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & r9' & final & rest & -> &
        pre' & pin' & hand' & _ & (j8' & j56' & frame') & prefix' & tail' & earlier & _ & advanced & room').
      eapply ImplAKit.implMDA_mono.
      * eapply (resume r bytes next final);[exact negative|exact nonempty|reflexivity|].
        split;[lia|]. do 5 (split;[assumption|]). split;[exact room'|].
           exists rest,j0,j8',j56',(wz len),(wz len),r9',(wz (AddrAS.f_gz_read+1308)),i0,i1,i2,(wz 0),b1,b2,
             (wz (shadow_of (C.gzc_errno_addrA tp))),b4,b5,b6,b7,i3,i4,i5,i6,fr,fc.
           exact (conj eq_refl (conj pre' (conj pin' (conj hand' (conj frame' (conj prefix' tail')))))).
      * intros [[delivered h] dx] sx Rx terminal after.
        eapply AfterErrorReadFileReportedReturnA.prefix with (di:=GzipReadFileFrameA.state d next SysState.EAGAIN)
          (gi:=Retry.resumed g bytes) (first:=final) (fc:=fc) (st:=st);[reflexivity|reflexivity|reflexivity|exact earlier|exact after].
    + assert (report:GzipReadFileErrorModel.report errno bytes).
      { destruct (Z.eq_dec errno SysState.EAGAIN) as [->|other];[right|now left].
        destruct bytes;[reflexivity|]. rewrite Z.eqb_refl in again;discriminate. }
      pose proof (GzipReadFileEofModel.short_result (S (Z.to_nat len)) (gz_fd g) len [] _ 0 r bytes next errno
        ltac:(cbn;unfold len;lia) wf ltac:(lia) trace) as short.
      eapply (Lift.reported resv R fuel ff n prior g d st _ _ r bytes next errno);
        [unfold len,offset in *;lia|exact can_read|exact negative|exact report|exact trace|].
      exact (AfterErrorReadFileLoopReportA.run resv D L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
        ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
        fr fc r bytes next errno ltac:(unfold GzStackDepthsSA.GZERROR_STACK_SA;lia) progress width large mode how empty eof
        pre runtime hand frame prefix tail trace negative report ltac:(unfold GzipReadFileHandleA.room in *;lia)).
  - assert (avail:gz_avail_in g=0) by exact ((proj2 (proj2 (proj2 (proj2 ((proj1 (proj2 (proj1 hand))) mode))))) how).
    pose proof (Reload.last_size g len _ r bytes next errno ltac:(unfold len;lia) wf nonnegative trace) as size.
    eapply (Lift.finished resv R fuel ff n prior g d st _ _ r bytes next errno);
      [unfold len,offset in *;lia|exact can_read|exact wf|exact nonnegative|now intros|exact trace|].
    exact (AfterErrorReadFileLoopSuccessA.run resv D L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      fr fc r bytes next errno ltac:(lia) progress width large mode how empty eof pre runtime hand frame prefix tail trace
      nonnegative (fun _=>avail) ltac:(unfold GzipReadFileHandleA.room in *;destruct (r=?0);lia)).
Qed.

Theorem run {rc:runConstT} resv D n ff extra out L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  33040<=D -> n<=32768 -> buffered resv D n ff extra out ->
  forall fuel m d g prior ms,
    n-count prior<=Z.of_nat fuel ->
    header resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
    Model.scan fuel (n-count prior) prior g (sy d) (err d)=Some out ->
    impl R (lift resv (Lift.program (fuel+extra)%nat ff n prior g) d) st
      (result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros deep width buffered_tail fuel. induction fuel as [|fuel IH];intros m d g prior ms enough ready scan;[discriminate|].
  set (len:=n-count prior) in *. cbn [Model.scan] in scan.
  destruct (Z.ltb_spec len (2*gz_size g)) as [small|large].
  - injection scan as <-. eapply buffered_tail;[reflexivity|reflexivity|pose proof (proj1 ready);unfold len in *;lia|reflexivity|pose proof (proj1 ready);unfold len in *;lia|exact ready].
  - eapply direct_turn;[exact deep|exact width|exact large|exact ready|].
    intros r bytes next final cut negative nonempty trace;cbv zeta;intro revived.
    unfold len in scan. rewrite trace,(proj2 (Z.ltb_lt _ _) negative),Z.eqb_refl in scan.
    assert (some:(length bytes=?0)%nat=false) by (apply Nat.eqb_neq;destruct bytes;[contradiction|cbn;lia]).
    rewrite some in scan;cbn [negb andb] in scan. eapply IH.
    + rewrite Nat2Z.inj_succ in enough. rewrite length_app,Nat2Z.inj_add.
      assert (0<count bytes) by (destruct bytes;[contradiction|cbn;lia]). unfold len in enough;lia.
    + exact revived.
    + rewrite length_app,Nat2Z.inj_add. replace (n-(count prior+count bytes)) with (n-count prior-count bytes) by ring. exact scan.
Qed.
