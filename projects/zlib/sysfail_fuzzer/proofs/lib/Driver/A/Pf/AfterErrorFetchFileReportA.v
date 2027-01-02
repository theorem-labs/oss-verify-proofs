(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM SysState GzipReadFileErrorModel GzipReadSmallCopyModel GzipReadSmallCopyError GzipBufferedRead StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallA GzCallInstSA GzOpenSA GzStateA GzStackDepthsSA
  GzRepsCA GzWriteSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadSmallCopyStepA GzipReadSmallCopyReportedPostA
  GzipReadRetryOwnedA GzipReadRetryFactsA AfterErrorReadFileLoopRunA GzipReadFileFrameA GzipReadFileHandleA
  GzipReadFileStartFrameA GzipFetchFileReportedA GzipFetchFileDiagnosticPostA GzipFetchFileDrainFrameA
  GzipFetchFileDiagnosticA GzipFetchFileDiagnosticShapeA GzipFetchFileA GzipFetchFileStartA GzipFetchFileReturnA GzipReadFrameA GzRdOpsNrLeafPfA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Step := AfterErrorReadSmallCopyStepA.
Module Run := AfterErrorReadFileLoopRunA.
Module Small := GzipReadSmallCopyModel.
Module Error := GzipReadSmallCopyError.
Module F := GzipReadFrameA.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation io := AddrAS.d_sc_io.
Local Notation tc := GzipReadAfterErrorBudgetA.remaining.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation di d sy e := (GzipReadFileFrameA.state d sy e).
Local Notation mapof d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (gzfpA (mapof d lib) p g).
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation change d lib p g := (GzOpenSA.gz_error_xA (mapof d lib) p g).
Local Notation stored g bo oo bytes err := (Small.stored bo oo bytes (Error.flagged g err)).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).

Section Report.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Lemma finish resv D n L R m st d lb lib fk lo B p g prior bo oo bytes sy err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    j0 j8 j56 j suffix fc mf sx dx mx libx fcx Rx h out link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let old:=di d sy err in let gf:=stored g bo oo bytes err in let offset:=count prior in let len:=n-offset in
  let k:=Step.amount len bytes in let SP:=bv_unsigned sp in let top:=SP + -272 in let q:=top + -208 in
  let outer:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let inner:=GzipFetchFileStartA.slots p j++GzipFetchFileReturnA.saved p len (wz (io+offset)) (wz offset) in
  33248<=D -> 0<=offset<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_out g=Some (bo,oo) ->
  pre resv D tc L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st old mf lib fc B R ->
  pre resv D tc L R mf st old lb lib fk ra sp tp fc lo B -> handle mf old lib p gf ->
  F.grd_st_preA p mf R SP lo outer -> rw_cells psegsAS mf q inner -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  (forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  (exists alloc,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) ->
  DState.d_sched32 dx=DState.d_sched32 old -> DState.d_cfg dx=DState.d_cfg old ->
  DState.d_alloc_n old<=DState.d_alloc_n dx<=DState.d_alloc_n old+1 ->
  post depth (wz q) tp L R lb lib fk (change old lib p gf) lo mf sx dx mx libx fcx B Rx ->
  GzCallA.gz_bkeepA old dx lib (change old lib p gf) -> GzCallA.gz_lkeepA old dx lib libx ->
  GzStateA.gzrepA gd gi mx (mapof dx libx) p h -> gz_in_heapA (mapof dx libx) h libx ->
  GzipReadRetryFactsA.fresh old dx ->
  (forall b,In b (gz_blks h) -> In b (gz_blks gf) \/ DState.d_alloc_n old<=Z.of_N b) ->
  gz_self h=gz_self g -> gz_have h=count bytes -> gz_mode h=GZ_READ -> gz_how h=COPY -> gz_skip h=0 ->
  gz_avail_in h=0 -> gz_eof h=0 -> gz_err h<>0 -> GzipBufferedRead.bytes h k=firstn (Z.to_nat k) bytes ->
  GzipReadFileHandleA.room h len ->
  evtF psegsAS Rx (fun ms=>Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Error.drain len prior bytes h,dx) sx Rx ms /\ gz_eof h=0)
    (GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1108) p out (-1) link (wz q) gp tp t0 t1 t2 (C.gzc_errno_addrA tp)
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fcx mx).
Proof.
  intros old gf offset len k SP top q outer inner deep progress width mode allocated entry runtime original first
    child filed caller saved geo foot kept prefix window shape sch cfg clocks report blocks listed represented live fresh ids self
    have mode' how skip avail eof error contents room.
  destruct (GzipFetchFileDiagnosticPostA.restore resv D tc L R m st d lb lib fk p g n ra sp tp fc lo B bo oo bytes sy err mf outer inner
    sx dx mx libx fcx Rx h ltac:(unfold depth;lia) ltac:(lia) mode allocated entry runtime original first child filed
    caller eq_refl saved eq_refl foot kept shape sch cfg clocks report blocks listed represented live)
    as (nextpre & nextpin & hand & restored & rails & footprint & stack & whole & bkeep & lkeep & public).
  eapply evtF_mono.
  - eapply (GzipFetchFileDrainFrameA.run resv D (tc-1) n L Rx sx lb libx fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      mx dx h prior bytes fcx out link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr).
    unfold GzipFetchFileDrainFrameA.ready. fold offset len k top q. repeat first [solve [assumption]|split|lia].
    exists j0,j8,j56,j,suffix. split;[exact restored|]. split;[exact rails|]. split.
    + unfold GzReadSA.buf_bytesA in prefix |-*. apply public;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;fold offset;lia|exact prefix].
    + apply public;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by (unfold len;lia);unfold len;lia|exact window].
  - intros ms last. split;[|exact eof]. unfold Run.result in last |-*. fold gf in ids.
    assert (owner:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b).
    { unfold gf in ids;rewrite (GzipReadRetryOwnedA.stored_blocks g bo oo bytes err allocated) in ids;exact ids. }
    eapply GzipReadSmallCopyReportedPostA.prefix with (resv:=resv)(T:=tc)(st:=st)(fc:=fc)(mid:=mx)(fc1:=fcx)(h:=h);
      [lia|lia|exact entry|exact original|exact whole|exact bkeep|exact lkeep|exact self|exact owner|exact fresh|exact last].
Qed.
Theorem report_allowed resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  33248<=D -> n<=32768 ->
  Step.reported_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Step.eligible.
Proof.
  intros deep width m d g prior ms bo oo r bytes sy err len ready allocated trace failed serious.
  destruct ready as (small & status & margin & head).
  destruct head as (offset & mode & how & empty & eof & skip & _ & suffix & j0 & j8 & j56 & v2 & v4 & v9 & link &
    t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & -> & pre0 & pin0 &
    hand & frame & prefix & tail).
  fold len in small,margin,tail |- *. set (off:=count prior) in *. set (SP:=bv_unsigned sp) in *. set (top:=SP + -272).
  set (q:=top + -208). set (old:=di d sy err). set (gf:=stored g bo oo bytes err).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & no_input).
  assert (allowed:gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0)
    by exact (Step.fetch_status g status).
  apply A_zallocA.implMDA_prefix. eapply evtF_mono.
  - exact (GzipFetchFileReportedA.entry resv D tc L R m st d lb lib fk lo B p g n len (wz (io+off)) (wz off)
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56 v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc r bytes sy err deep ltac:(unfold len;fold off;lia) width (proj2 small) mode how empty eof
      allowed failed serious margin trace pre0 pin0 hand frame).
  - intros cut (b & o & obj & original & mf & j & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
       -> & found & mapped & cap & outer & inner & geo & footprint & nextpre & nextpin & select & held & first &
       errno & used & floor & ceiling & original_out & filled & suffix_out & changes & mono & public).
    rewrite allocated in found;inversion found;subst b o. fold SP top q old gf in outer,inner,geo,footprint,nextpre,select,held,first |- *.
    assert (nested:=select depth GzOpenS.GZERROR_TICKS (wz (AddrAS.f_gz_fetch+1108))
       ltac:(change (0<depth<=D-(272+208));unfold depth;lia) ltac:(unfold tc,GzOpenS.GZERROR_TICKS;lia) ltac:(vm_compute;reflexivity)).
    pose proof nested as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & high & _)].
    change (bv_unsigned (wz q)+16<ABase.al_top L) in high.
    assert (live_mode:gz_mode gf=GZ_READ).
    { unfold gf,Error.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);exact mode. }
    apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply ImplAKit.implMDA_mono.
    + apply (GzipFetchFileDiagnosticA.run resv L R mf st old lb lib fk (wz q) gp tp p gf (ab3_addr obj) (2*gz_size g) lo B
        i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc);
        [lia|exact nested|exact nextpin|exact held|
         pose proof (@ATOP_hi rc);assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity);lia|exact live_mode|change (-2^31<=err<2^31);lia].
    + intros [h dx] sx Rx ms (mx & libx & fx & fcx & u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 &
        u3 & u4 & u5 & u6 & -> & post1 & b1 & l1 & represented & owned & fresh & sch & cfg & clocks & shape & ids).
      change (exists b,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) b) in shape.
      pose proof (proj2 (GzReadM.gz_rhinv_want g rh)) as sized.
      destruct (GzipFetchFileDiagnosticShapeA.facts g bo oo bytes err h len ltac:(lia) ltac:(lia) ltac:(lia)
          mode how skip (no_input how) eof empty margin shape)
        as (have_h & mode_h & how_h & skip_h & avail_h & eof_h & negative_h & contents & space & self).
      eapply (finish resv D n L R m st d lb lib fk lo B p g prior bo oo bytes sy err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        j0 j8 j56 j suffix fc mf sx dx mx libx fcx Rx h (ab3_addr obj) (wz (AddrAS.f_gz_fetch+1108)) u0 u1 u2 z0 z1 z2 z3 z4 z5 z6 z7 u3 u4 u5 u6 fx);
        eassumption.
Qed.

Theorem reported resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  33248<=D -> n<=32768 ->
  Step.reported resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros depth width m d g prior ms bo oo r bytes next err len (small & normal & room & header).
  eapply (report_allowed resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 depth width
    m d g prior ms bo oo r bytes next err).
  split;[exact small|]. split;[unfold Step.eligible;now rewrite normal|exact (conj room header)].
Qed.
End Report.
