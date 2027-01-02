(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel GzBoundS StrError ZHooksS
  GzipFetchCopyRun GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzWriteSA GzRepsCA GzStackDepthsSA GzCallInstSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA GzipFetchFileCallerA GzipFetchFileReportedA GzipFetchFileDiagnosticA GzipFetchFileDiagnosticPostA GzipFetchFileOutcomeA
  GzipReadFileLoopLiftA GzipReadFileReportKeepA GzipReadRetryOwnedA GzipFetchFileA GzipFetchCopyInputA
  GzipFetchCopyFaultA GzipFetchCyclePublicA GzipReadFileFrameA GzipReadFileLiftA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Public:=GzipFetchCyclePublicA. Module F:=GzipAvailFrameA. Module FC:=GzipFetchFileFramesA.
Module Copy:=GzipReadSmallCopyModel. Module W:=GzReadSAW2.
Local Notation image:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation sy d:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation err d:=(DslZlibS.zt_errno (DState.d_t d)).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation diag:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation link:=(wz (AddrAS.f_gz_fetch+1108)).
Theorem run {rc:runConstT} resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R m d st lib g fc fuel t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr bo oo r bytes next e :
  32976<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> pin m tp ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  gz_out g=Some (bo,oo) -> r<0 -> GzipReadFileErrorModel.report e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,e) ->
  Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.

Proof.
  intros depth entry hand pinned enough addr mode empty how positive bound file guard opened failed reports trace.
  set (top:=bv_unsigned sp). set (q:=top + -208). set (old:=GzipReadFileFrameA.state d next e).
  set (gf:=Copy.stored bo oo bytes (GzipReadSmallCopyError.flagged g e)).
  assert (room:GzipReadFileHandleA.room g (Z.of_nat (length bytes))).
  { destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
    pose proof (proj2 (GzReadM.gz_rhinv_want g rh)) as size.
    pose proof (Copy.fill_length g (sy d) r bytes next e positive (proj1 (proj2 file)) trace) as count.
    rewrite (proj2 (Z.ltb_ge 0 r) ltac:(lia)) in count.
    unfold GzipReadFileHandleA.room,GZ_OFF_MAX;change (GzBoundS.gz_sum g<=2^62+2^21) in bound;lia. }
  unfold Public.implementation. eapply (GzipFetchFileOutcomeA.file resv R m d lib p g fuel);[exact hand|exact mode|exact empty|exact file|].
  eapply GzipReadFileLoopLiftA.diagnostic with (g:=gf)(next:=next)(err:=e)(value:=fun h=>(-1,h)).
  - exact (GzipFetchCopyRun.reported fuel g bo oo _ _ _ _ _ r bytes next e enough how opened guard failed reports trace).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA;eapply SysStepF.implF_from_evtF. eapply evtF_mono.
    + pose proof (GzipFetchCopyInputA.frame resv D ticks L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry hand mode) as caller.
      assert (deep:FC.fetch_depth FC.public<=D) by (change (4352<=D);lia).
      pose proof (GzipFetchFileCallerA.load_callee_with_eof (gz_eof g) FC.public resv D ticks L R m st d lb lib fk lo B p g
        1 [] ra sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next e
        deep ltac:(lia) ltac:(lia) mode how empty eq_refl guard trace entry pinned hand caller eq_refl) as load.
      cbn [FC.size] in load;rewrite Z.add_0_r,Z_to_bv_bv_unsigned in load.
      assert (ptr:wz p=a0) by (rewrite <-addr;apply Z_to_bv_bv_unsigned).
      rewrite ptr in load. eapply evtF_cut;[exact load|]. intros at_load loaded.
      eapply (GzipFetchFileReportedA.from_loaded_frame FC.public resv D ticks L R m st d lb lib fk lo B p g 0 [] _ ra sp gp tp fr fc
        r bytes next e at_load);first [eassumption|lia|reflexivity].
    + intros cut (b & o & obj & original & mf & j & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
        -> & found & mapped & cap & outer & inner & geo & footprint & nextpre & nextpin & select & held & first &
        errno & used & floor & ceiling & original_out & filled & suffix_out & changes & mono & public).
      rewrite opened in found;injection found as <- <-.
      cbn [FC.size] in inner,geo,footprint,select |- *;rewrite ?Z.add_0_r in inner,geo,footprint,select |- *.
      fold top q old gf in inner,geo,footprint,nextpre,select,held,first |- *.
      pose proof (select diag GzOpenS.GZERROR_TICKS link ltac:(unfold diag;lia)
        ltac:(unfold ticks,GzReadPW2.GZFETCH_TICKS_W,GzOpenS.GZERROR_TICKS;lia) ltac:(vm_compute;reflexivity)) as nested.
      pose proof nested as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & high & _)].
      assert (mode1:gz_mode gf=GZ_READ) by (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (e=?SysState.EAGAIN);exact mode).
      assert (ptr0:0<p<2^64) by (pose proof (@ATOP_hi rc);assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
      pose proof (GzipFetchFileDiagnosticA.run resv L R mf st old lb lib fk (wz q) gp tp p gf (ab3_addr obj) (2*gz_size g) lo B
        i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc ltac:(lia) nested nextpin held ptr0 mode1
        ltac:(change (-2^31<=e<2^31);lia)) as native.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA in native.
      eapply SysStepF.implF_epost_evtF;[exact native|].
      intros [[h dx] sx] Rx ms (mx & libx & fx & fcx & u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 &
          u3 & u4 & u5 & u6 & -> & report & blocks & lists & represented & owned & fresh & sch & cfg & clocks & [alloc shape] & ids).
        change (h=gz_error_m gf (-1) (Some (StrError.strerror_m e)) alloc) in shape.
        pose proof (GzipReadFileReportKeepA.returned_handle mf old lib p gf mx dx libx e alloc h held mode1 shape represented owned) as final.
        assert (read:gz_mode h=GZ_READ) by (rewrite shape;destruct alloc;exact mode1).
        assert (self:gz_self h=gz_self g) by (rewrite shape;unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;
          destruct (e=?SysState.EAGAIN),alloc;reflexivity).
        pose proof (GzipFetchFileDiagnosticPostA.fetch_frame D ticks resv L R st old lb lib fk mf sx dx mx libx fcx Rx p gf ra sp tp fc lo B _
          ltac:(unfold diag in *;lia) nextpre held geo footprint inner eq_refl report) as (saved & foot & short & full).
        destruct (GzipFetchFileStartA.merge_slots mx q p j _ saved) as (junk & regs).
        pose proof entry as [_ [thread _]]. subst tp.
        destruct (GzipFetchFileDiagnosticPostA.compose resv 208 D ticks L R m st d lb lib fk p g 0 ra sp fc lo B bo oo bytes next e mf
          sx dx mx libx fcx Rx h ltac:(lia) eq_refl ltac:(unfold diag in *;lia) opened first nextpre held report final full blocks) as (whole & kept).
        pose proof report as [(_ & valid & _) _].
        eapply evtF_cut;[eapply GzipFetchFileA.error_return;exact (proj1 foot)|]. intros mid ->.
        eapply evtF_mono.
        -- eapply GzipFetchFileA.leave_with;[exact geo|exact foot|exact valid|exact short|exact regs].
        -- intros last [-> _] filex. rewrite Z_to_bv_bv_unsigned.
           assert (owners:forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).
           { intros id live. specialize (ids id live). unfold gf in ids.
             rewrite (GzipReadRetryOwnedA.stored_blocks g bo oo bytes e opened) in ids;exact ids. }
           eapply GzipFetchCopyFaultA.finish;first [eassumption|exact (proj1 clocks)].
Qed.
