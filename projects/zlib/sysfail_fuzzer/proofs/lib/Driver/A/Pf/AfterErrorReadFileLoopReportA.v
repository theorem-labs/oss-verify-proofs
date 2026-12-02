(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileEofModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadFileRetryStartA
  GzipReadFileStartFrameA GzipReadFileTurnsA GzipReadFileRetryExitA GzipGetcBufferedFrameA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileErrorModel StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadFileReportedReturnA GzipReadFileReportKeepA AfterErrorReadFileErrorContextA
 GzipReadFileHandleA GzipReadFileRetryReturnA GzipReadFileFailureEntryA GzipReadFileFailureA GzipReadFileFrameA GzipReadFileReportA.
Module Model := GzipReadFileErrorModel.
Module Return := AfterErrorReadFileReportedReturnA.
Local Notation count bs := (Z.of_nat (length bs)).
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Section ErrorReturn.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).


Theorem run_budget T (enough_ticks:GzOpenS.GZERROR_TICKS<=T) D L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err :
  let offset:=count prior in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in let dx:=GzipReadFileFrameA.state d sy err in
  let gf:=Model.flagged (gz_set_again 0 g) err in
  GzStackDepthsSA.GZERROR_STACK_SA+272<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  r<0 -> Model.report err bytes -> GzipReadFileHandleA.room g (count bytes) ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv gf (-1) (Some (StrError.strerror_m err)) dx) st
    (fun v sx Rx ms=>Return.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (prior++bytes) (GzipReadFileModel.advance (fst v) (count bytes)) (snd v) sx Rx ms /\ gz_eof (fst v)=0 /\ GzipReadRetryFactsA.fresh d (snd v) /\
         exists alloc,fst v=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved dx gf enough progress width large mode how empty eof pre runtime hand frame prefix tail trace negative reports room.
  assert (deep:4416<=D) by (unfold GzStackDepthsSA.GZERROR_STACK_SA in enough;lia).
  pose proof pre as [(_ & _ & _ & _ & _ & system & _ & _ & floor & _) (thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & stackspace). change (ATOP+4096<=lo) in floor.
  fold top in cap,stackspace. subst tp.
  apply A_zallocA.implMDA_prefix.
  eapply (GzipReadFileRetryReturnA.from_header resv D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
     ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp (wz C.gzc_RATPA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
     r bytes sy err _ deep progress width large mode how empty eof pre runtime hand frame prefix tail trace).
  intros mid ms above bound wf parent pinned clear spill data0 flag0 header _ _ exit.
  eapply evtF_mono;[exact (GzipReadFileFailureEntryA.from_exit_at resv T L R st d lb lib fk lo B p (gz_fd g) prior len r bytes sy err j0
    ra sp gp (wz C.gzc_RATPA) fr fc mid s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ltac:(unfold len;lia) ltac:(unfold len;lia)
    above bound negative spill data0 flag0 exit)|].
  intros next (i0 & i1 & i2 & v1 & v4 & v5 & v6 & v7 & i3 & i4 & i5 & i6 & failed & -> & ready & flag & data & (rest & window) &
    sys' & errno' & stores & wm & erange).
  assert (decision:GzipReadFileFailureA.reports err (count bytes)=true).
  { unfold GzipReadFileFailureA.reports. destruct reports as [other|none].
    - change (err<>11) in other. rewrite (proj2 (Z.eqb_neq err 11) other);reflexivity.
    - now rewrite none,Z.eqb_refl,Bool.orb_true_r. }
  rewrite decision. fold offset top E saved in ready,stores,errno',window |- *.
  set (site:=wz (AddrAS.f_gz_read+1572)).
  assert (changed:munch (GzipReadFileFailureEntryA.writes top (wz C.gzc_RATPA) n p) mid failed).
  { intros a out;apply stores;unfold GzipReadFileFailureEntryA.writes_at,GzipReadFileFailureEntryA.writes,TrampSysStmt.errno_ivl in *;
    cbn [outside] in out |- *;unfold len;clear -out progress;intuition lia. }
  destruct (AfterErrorReadFileErrorContextA.prepare_budget resv T enough_ticks D L R mid failed st (Frame.cleared d) lb lib fk ra sp (wz C.gzc_RATPA) fc lo B p (gz_set_again 0 g) n sy err
      (GzipReadFileEntryA.grd_spill3A j0 p E++saved) site deep ltac:(lia) mode eq_refl eq_refl eq_refl parent pinned clear ready flag sys' errno' changed wm)
    as (first & parent' & nested & pinned' & flagged).
  assert (installed:GzipReadFileFrameA.state (Frame.cleared d) sy err=dx) by (destruct d;reflexivity).
  rewrite <-installed.
  assert (range:272<=top<2^64).
  { pose proof (@ATOP_lo rc). assert (sr:0<=bv_unsigned sp<2^64) by exact (bv_unsigned_in_range 64 sp).
    fold top in sr;unfold ATOP_MIN in *;lia. }
  eapply (GzipReadFileReportA.run_return resv D L R failed st (GzipReadFileFrameA.state (Frame.cleared d) sy err) lb lib fk top gp
    (wz len) (wz (io+offset)) (wz len) (wz len) (wz offset) (wz (count bytes)) i0 i1 i2 v1 (wz E) (wz (ShadowA.shadow_of E)) v4 v5 v6 v7 i3 i4 i5 i6 fr fc lo B p (gz_set_again 0 g));
    try first [exact range|exact nested|exact pinned'|exact flagged|change (gz_mode gf=GZ_READ);unfold gf,Model.flagged;destruct (err=?SysState.EAGAIN);exact mode
    |change (-2^31<=err<2^31);lia|pose proof (@ATOP_hi rc);assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity);lia|lia].
  intros h dy sx Rx fx fcx mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 out fresh shape.
  destruct out as (fx' & fcy & _ & k0 & k1 & k2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & k3 & k4 & k5 & k6
     & final & lib' & same & post & blocks & listed & represented & owned & _).
  pose proof (f_equal ms_mem same) as mem_eq. pose proof (f_equal ms_fcsr same) as fc_eq.
  change (mx=final) in mem_eq. change (fcx=fcy) in fc_eq. subst final fcy.
  assert (short:count bytes<len).
  { eapply (GzipReadFileEofModel.short_result (S (Z.to_nat len)) (gz_fd g) len [] _ 0 r bytes sy err);
      first [exact trace|exact wf|unfold len;cbn;lia]. }
  assert (total:offset+len=n) by (unfold len;ring).
  assert (joined:count (prior++bytes)=offset+count bytes) by (unfold offset;rewrite length_app,Nat2Z.inj_add;reflexivity).
  eapply evtF_mono.
  { eapply (Return.run_window_budget T resv D L R mid st (Frame.cleared d) lb lib fk p (gz_set_again 0 g) len lo B ra sp gp (wz C.gzc_RATPA)
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc sy err failed j0 prior bytes sx dy Rx mx lib' h fx fcx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6);
      fold offset;try rewrite total;first [eassumption|lia|eexists;rewrite joined;replace (io+(offset+count bytes)) with (io+offset+count bytes) by ring;
        replace (n-(offset+count bytes)) with (len-count bytes) by (unfold len;ring);exact window]. }
  intros ret answer. cbn [fst snd]. fold offset in answer. rewrite total in answer.
  destruct shape as [alloc model]. pose proof (GzipReadFileReportKeepA.model (gz_set_again 0 g) err alloc) as (_ & EOF & _).
  change (h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) in model.
  fold gf in EOF. rewrite <-model in EOF. change (gz_eof h=gz_eof g) in EOF. rewrite eof in EOF.
  assert (advanced:Model.after_error h len (count bytes)=GzipReadFileModel.advance h (count bytes)).
  { unfold Model.after_error. change (gz_eof (GzipReadFileModel.advance h (count bytes))) with (gz_eof h).
    rewrite EOF,Z.eqb_refl;cbn [negb];now rewrite Bool.andb_false_r. }
  rewrite advanced in answer. split;[|exact (conj EOF (conj fresh (ex_intro _ alloc model)))].
  eapply Return.prefix with (di:=Frame.cleared d) (gi:=gz_set_again 0 g) (fc:=fc) (st:=st);[reflexivity|reflexivity|reflexivity|exact header|exact answer].
Qed.

Theorem run D L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err :
  let offset:=count prior in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in let dx:=GzipReadFileFrameA.state d sy err in
  let gf:=Model.flagged (gz_set_again 0 g) err in
  GzStackDepthsSA.GZERROR_STACK_SA+272<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D GzipReadAfterErrorBudgetA.remaining L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  r<0 -> Model.report err bytes -> GzipReadFileHandleA.room g (count bytes) ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv gf (-1) (Some (StrError.strerror_m err)) dx) st
    (fun v sx Rx ms=>Return.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (prior++bytes) (GzipReadFileModel.advance (fst v) (count bytes)) (snd v) sx Rx ms /\ gz_eof (fst v)=0)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved dx gf depth head width direct mode how empty eof pre pin held slots prefix tail trace failed reported room.
  eapply ImplAKit.implMDA_mono.
  - eapply (run_budget GzipReadAfterErrorBudgetA.remaining ltac:(unfold GzipReadAfterErrorBudgetA.remaining,GzOpenS.GZERROR_TICKS;lia) D L R m st d lb lib fk
      lo B p g n prior suffix j0 j8 j56 ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err);eassumption.
  - intros [h dy] sx Rx last (physical & zero & _);exact (conj physical zero).
Qed.
End ErrorReturn.
