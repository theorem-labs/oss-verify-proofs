(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel GzBoundS StrError ZHooksS
  GzipFetchCopyRun GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel GzReadRunPf SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCopyFetchLoadedAU GzipCopyFileOutcomeAU GzipCopyFetchErrorModelAU
  GzipCopyFetchDiagnoseAU GzipCopyFetchErrorReturnAU GzipReadRetryFactsAU GzipFetchCopyFaultAU GzipFetchCyclePublicAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Public:=GzipFetchCyclePublicAU. Module F:=GzipAvailFrameAU.
Module Copy:=GzipReadSmallCopyModel. Module W:=GzReadSAUW2.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Local Notation sy d:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation err d:=(DslZlibS.zt_errno (DState.d_t d)).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Theorem run {rc:runConstT} resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R m d st lib g fc fuel t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr bo oo r bytes next e :
  320+GzStackDepthsSA.GZERROR_STACK_SA<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> pin m tp ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  gz_out g=Some (bo,oo) -> r<0 -> GzipReadFileErrorModel.report e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,e) ->
  Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros depth entry hand pinned enough addr mode empty how positive bound file guard opened failed reports trace.
  set (top:=bv_unsigned sp). set (q:=top-192). set (old:=F.state d next e).
  set (gf:=Copy.stored bo oo bytes (GzipReadSmallCopyError.flagged g e)).
  change (320+32768<=D) in depth.
  unfold Public.implementation. eapply (GzipCopyFileOutcomeAU.file resv R m d lib p g fuel);[exact hand|exact mode|exact empty|exact file|].
  eapply GzipCopyFetchErrorModelAU.transport with (g:=gf)(next:=next)(err:=e)(value:=fun h=>(-1,h)).
  - exact (GzipFetchCopyRun.reported fuel g bo oo _ _ _ _ _ r bytes next e enough how opened guard failed reports trace).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA;eapply SysStepF.implF_from_evtF; eapply evtF_mono.
    + eapply (GzipCopyFetchLoadedAU.run resv D L R m st d lb lib fk ra sp gp tp fc lo B p g t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr r bytes next e);first [eassumption|lia].
    + intros at_call (mf & pad & b & o & obj & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 &
          state & out & represented & nextpin & call0 & first & outer & geo & foot & inner).
      rewrite opened in out;injection out as <- <-.
      assert (tag:GzipCopyLoadStopAU.reported r e bytes=true).
      { unfold GzipCopyLoadStopAU.reported;rewrite (proj2 (Z.ltb_lt _ _) failed);cbn [andb].
        destruct reports as [other| ->];[change (e<>11) in other;rewrite (proj2 (Z.eqb_neq _ _) other);reflexivity|destruct (e=?11);reflexivity]. }
      rewrite tag in state;specialize (inner tag). fold top q old in state,represented,call0,first,outer,inner.
      unfold GzipCopyLoadStopAU.retry in represented;rewrite (proj2 (Z.ltb_lt _ _) failed),(proj2 (Z.eqb_neq r 0) ltac:(lia)) in represented.
      cbn [andb] in represented;rewrite GzipCopyFetchErrorModelAU.filed in represented;fold gf in represented.
      assert (mode1:gz_mode gf=GZ_READ) by (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (e=?SysState.EAGAIN);exact mode).
      pose proof (GzipCopyFetchErrorModelAU.error_pre resv D L R m mf st d lb lib fk ra sp tp fc lo B p g next e ltac:(lia)
          entry pinned hand first) as parent;fold old in parent.
      pose proof parent as [(hp & _ & unique & _ & _ & sysp & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _)].
      pose proof (SysCellsP.sys_cells_wf image AddrAUS.d_fabsent mf _ (proj1 (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sysp))) as wf.
      set (qword:=wz q). assert (q64:bv_unsigned qword=q) by (unfold qword;apply unsigned_lit;unfold q,top;pose proof geo as (_ & _ & ceiling & lower & _);unfold HIGHMEM_LO in lower;lia).
      assert (pre:F.pre resv (D-192) GzOpenS.GZERROR_TICKS L R mf st old lb lib fk GzipCopyFetchDispatchAU.link qword tp fc lo B).
      { eapply (GzipAvailOuterAU.push resv D GzOpenS.GZERROR_TICKS (D-192) L R st old lb lib fk lo B ra sp tp fc mf q
          GzipCopyFetchDispatchAU.link parent);first [reflexivity|unfold q,top;pose proof (proj2 (proj2 (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sysp)));lia|
          replace (bv_unsigned sp-q) with 192 by (unfold q,top;ring);reflexivity]. }
      pose proof (proj1 (proj1 represented)) as physical. pose proof ((proj1 (proj2 (proj1 represented))) mode1) as (rh & _).
      destruct (GzipCopyObjectAU.inputs L R st d lb lib fk m p g mode ltac:(lia) hand (proj1 (proj1 entry))) as
          (self & data & bid & raw & previous & nx & allocation & _ & _ & _ & _ & end_ & _).
      pose proof allocation as (_ & _ & _ & _ & _ & start & _).
      assert (pos:0<p<2^64) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);pose proof (@ATOP_hi rc);lia).
      assert (err_range:0<=e<2^31) by (eapply GzipReadFileHandleA.errno_after;[exact trace|lia]).
      pose proof (GzipCopyFetchDiagnoseAU.call resv (D-192) L R mf st old lb lib fk p gf lo B GzipCopyFetchDispatchAU.link qword gp tp fr fc
         (ab3_addr obj) (2*gz_size g) at_call ltac:(change (128+32768<=D-192);lia) pre nextpin physical (proj2 represented) rh pos err_range state) as diag.
      rewrite q64 in diag. assert (short:forall txt,Some (StrError.strerror_m e)=Some txt -> (length txt<=40)%nat)
         by (intros txt eq;injection eq as <-;apply GzReadRunPf.strerror_short).
      pose proof (GzipReadRetryFactsAU.outcome_budget resv R gf old mf lib p st at_call _ (-1) (Some (StrError.strerror_m e))
           represented mode1 wf low budget unique short diag) as facts.
      pose proof (GzipCopyOwnedAU.outcome resv R gf old mf lib p st at_call _ (-1) (Some (StrError.strerror_m e))
           represented mode1 wf low budget short facts) as observed.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in observed. eapply SysStepF.implF_epost_evtF;[exact observed|].
      intros [[h dx] sx] Rx returned [[service (fresh & sch & cfg & clocks & alloc & shape)] ids].
      eapply evtF_mono;[eapply (GzipCopyFetchErrorReturnAU.call resv D L R mf st old lb lib fk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        fr fc lo B p gf (ab3_addr obj) (2*gz_size g) e pad k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 h dx sx Rx returned);
        first [eassumption|exact (proj2 represented)|change (320+32768<=D);lia]|].
      intros last (fx & fcx & libx & back & report & blocks & lists & finalrep & owned & _) filex.
      set (mx:=ms_mem last) in *. change (h=gz_error_m gf (-1) (Some (StrError.strerror_m e)) alloc) in shape.
      pose proof (GzipCopyFetchErrorModelAU.handle_after mf old lib p gf mx dx libx e alloc h represented mode1 shape finalrep owned) as final.
      assert (read:gz_mode h=GZ_READ) by (rewrite shape;destruct alloc;exact mode1).
      assert (self_kept:gz_self h=gz_self g) by (rewrite shape;unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;
         destruct (e=?SysState.EAGAIN),alloc;reflexivity).
      assert (owners:forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).
      { intros id live;specialize (ids id live);unfold gf in ids;rewrite (GzipCopyOwnedAU.stored_blocks g bo oo bytes e opened) in ids;exact ids. }
      destruct (GzipCopyFetchErrorModelAU.compose D L R m mf st d lb lib fk sp tp fc lo B p g bo oo bytes next e sx dx mx libx fcx Rx
          opened represented first report blocks) as (whole & kept).
      destruct back as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & equality).
      rewrite equality. eapply GzipFetchCopyFaultAU.finish;first [eassumption|exact (proj1 clocks)].
Qed.
