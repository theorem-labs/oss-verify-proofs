(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM SysState StrError GzipReadSmallCopyModel GzipReadSmallCopyError
  GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzOpenSA GzCallInstSA GzStackDepthsSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA GzipReadSkipLoopA GzipFetchFileCallerA
  GzipReadSkipFileFetchA GzipFetchFileDiagnosticPostA GzipFetchFileReportedA GzipReadRetryFactsA GzipReadRetryOwnedA
  GzipFetchFileDiagnosticA GzipFetchFileStartA GzipReadFrameA GzipReadFileFrameA GzipReadFileHandleA GzipReadAtSkipBufferFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := GzipReadAtSkipBufferFrameA.
Module S := GzipReadSkipLoopA.
Module F := GzipReadFrameA.
Module W := GzipFetchFileA.
Module Native := GzipFetchFileCallerA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gz_read+436)).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzOpenS.GZERROR_TICKS.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation state := GzipReadFileFrameA.state.
Local Notation stored g bo oo bytes err := (GzipReadSmallCopyModel.stored bo oo bytes (GzipReadSmallCopyError.flagged g err)).
Local Notation fp d lib p g := (gzfpA (bmapA (DState.d_blocks d) lib) p g).

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms bo oo r bytes next err :
  let SP:=bv_unsigned sp in let cap:=2*gz_size g in let old:=state d next err in let gf:=stored g bo oo bytes err in
  let regsave:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  33248<=D -> ticks<=T -> 0<n<=32768 -> 0<gz_size g -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  gz_out g=Some (bo,oo) -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> GzipReadFileHandleA.room g (n+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sy d) 0=(r,bytes,next,err) ->
  r<0 -> GzipReadFileErrorModel.report err bytes ->
  S.call resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv gf (-1) (Some (StrError.strerror_m err)) old) st
    (fun v sx Rx cut=>let h:=fst v in let dx:=snd v in
      exists mx libx fcx j t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr,
        cut=F.grd_ms1A (AddrAS.f_gz_read+436) p (wz io) (wz n) back gp tp t0 t1 t2
          (wz (-1)) y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr fcx mx SP /\
        S.saved resv D (T-1) L Rx sx lb libx fk lo B p n ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mx dx h junk fcx j /\
        Frame.post D sp tp L R lb lib fk (Frame.window d lib p g n) lo m sx dx mx libx fcx B Rx /\
        GzCallA.gz_bkeepA d dx lib (fp d lib p g) /\ GzCallA.gz_lkeepA d dx lib libx /\
        GzipReadRetryFactsA.fresh d dx /\ DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+1 /\
        (exists alloc,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) /\
        (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b)) ms.
Proof.
  intros SP cap old gf regsave deep budget width size mode how empty eof allocated allowed room trace neg reports
    (j & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & pre & pinned & hand & caller & dst).
  set (top:=SP + -272). set (q:=top + -208). set (outer:=F.grd_spill1A j p++regsave) in *.
  assert (space:GzipReadFileHandleA.room g (1+131072)) by (unfold GzipReadFileHandleA.room in *;lia).
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  - unfold F.grd_ms1A,F.grd_ms0A. eapply (Native.load_callee resv D T L R m st d lb lib fk lo B p g n outer ra sp)
      with (r:=r)(bytes:=bytes)(next:=next)(errno:=err);first [eassumption|reflexivity|unfold cap;lia].
  - intros ms loaded. eapply evtF_mono.
    + exact (GzipFetchFileReportedA.from_loaded resv D T L R m st d lb lib fk lo B p g n 1 outer (GzipReadSkipFileFetchA.regs p n)
        ra sp gp tp fr fc r bytes next err ms deep width ltac:(lia) mode empty eof neg reports space trace pre pinned hand eq_refl loaded).
    + intros cut (b & o & obj & original & mf & k & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
        -> & opened & mapped & capacity & outer0 & inner0 & geo & foot & ready & runtime & select & filed & first & errno &
        used & above & bound & old_data & fill & suffix & changes & mono & keep).
      rewrite allocated in opened;injection opened as <- <-.
      fold top SP q old gf in ready,select,filed,first,outer0,inner0,geo,foot |- *.
      pose proof (select depth ticks (wz (AddrAS.f_gz_fetch+1108)) ltac:(change (0<depth<=D-(272+208));unfold depth;lia) budget ltac:(vm_compute;reflexivity)) as nested.
      pose proof nested as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & high & _)].
      change (bv_unsigned (wz q)+16<ABase.al_top L) in high.
      assert (reading:gz_mode gf=GZ_READ) by
        (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);exact mode).
      apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply ImplAKit.implMDA_mono.
      * apply (GzipFetchFileDiagnosticA.run resv L R mf st old lb lib fk (wz q) gp tp p gf (ab3_addr obj) cap lo B
          i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc);
          [lia|exact nested|exact runtime|exact filed|
           pose proof (@ATOP_hi rc);assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity);lia|exact reading|change (-2^31<=err<2^31);lia].
      * intros [h dx] sx Rx cut (mx & libx & fx & fcx & u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 &
          u3 & u4 & u5 & u6 & -> & last & blocks & listed & repr & live & fresh & sch & cfg & clocks & shape & ids).
        change (exists b,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) b) in shape.
        destruct (GzipFetchFileDiagnosticPostA.restore resv D T L R m st d lb lib fk p g n ra sp tp fc lo B bo oo bytes next err mf
          outer (GzipFetchFileStartA.slots p k++GzipReadSkipFileFetchA.regs p n) sx dx mx libx fcx Rx h
          ltac:(unfold depth;lia) ltac:(lia) mode allocated pre pinned hand first ready filed outer0 eq_refl inner0 eq_refl foot keep shape
          sch cfg clocks last blocks listed repr live) as (parent & pin' & hand' & outer' & inner' & fpx & short & whole & bkeep & lkeep & public).
        pose proof outer' as (_ & (_ & _ & valid & _ & caller_fp) & _).
        eapply evtF_cut;[eapply W.error_return;exact (proj1 caller_fp)|].
        intros cut ->. eapply evtF_mono;[eapply (GzipReadSkipFileFetchA.resume (-1) p n) with (j:=k)(SP:=SP)(lo:=lo);eassumption|].
        intros cut ->. exists mx,libx,fcx,j,u0,u1,u2,z1,z2,z3,z4,z5,z6,z7,u3,u4,u5,u6,fx.
        split;[reflexivity|]. split.
        -- unfold S.saved. do 4 (split;[assumption|]). apply public;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;lia|exact dst].
        -- fold gf in ids. unfold gf in ids;rewrite (GzipReadRetryOwnedA.stored_blocks g bo oo bytes err allocated) in ids.
           exact (conj whole (conj bkeep (conj lkeep (conj fresh (conj clocks (conj shape ids)))))).
Qed.
