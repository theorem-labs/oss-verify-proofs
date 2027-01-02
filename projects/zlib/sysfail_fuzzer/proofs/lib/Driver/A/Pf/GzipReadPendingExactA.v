(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadExactModelA.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadRun GzRunS ZHooksS SysState StrError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSkipLoopA GzipReadFileHandleA GzipReadSkipFailureA
  GzipReadPendingReportA GzipReadPendingSkipContractsA GzipReadFileLoopRunA GzipGetcInvokeA GzipGetcReadTraceA
  GzipReadFileReportedReturnA GzipReadSmallCopyReportedPostA GzipReadSkipDiagnosticA GzipReadRetryFactsA AfterErrorReadPendingSkipSeriousA.
Import ListNotations. Local Open Scope Z_scope.
Module S := GzipReadSkipLoopA.
Module Rpt := GzipReadPendingReportA.
Module Contract := GzipReadPendingSkipContractsA.
Module Run := GzipReadFileLoopRunA.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation count bs := (Z.of_nat (length bs)).

Lemma read_fresh {rc:runConstT} resv n R m d lib p v f ff st ms Q :
  0<n<=32768 -> GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d lib p v ->
  gz_mode v=GZ_READ -> SysState.sys_wf (sy d) -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^31 ->
  NoDup (map fst (DState.d_blocks d)) ->
  Native.implMDA R (lift resv (Seek.read f ff n v) d) st Q ms ->
  Native.implMDA R (lift resv (Seek.read f ff n v) d) st (fun r sx Rx cut=>Q r sx Rx cut /\ GzipReadRetryFactsA.fresh d (snd r)) ms.
Proof.
  intros width hand mode wf low limit unique native.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  destruct (run_read f ff n v ltac:(lia) (conj rh (GzipGetcInvokeA.msgok m d lib p v hand)) (conj wb (conj wq ui)) (ZHooksS.gs0 d) wf)
    as (value & gh & es & run & log & _ & _ & events & _ & ticks & _).
  rewrite app_nil_r in log.
  apply (GzipGetcReadTraceA.observe R (lift resv (Seek.read f ff n v)) d st ms Q (fun _ dx=>GzipReadRetryFactsA.fresh d dx));[|exact native].
  eapply (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 _ d value gh (gz_blks v));try assumption;
    rewrite log,rev_involutive;first [exact events|lia].
Qed.

Theorem direct {rc:runConstT} resv D n f ff : 33248<=D -> 0<n<=32768 -> 3*n<=Z.of_nat f -> (0<ff)%nat ->
  Rpt.exact_direct resv D n f ff.
Proof.
  intros deep width fuel fetch sf _ L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g junk fc ms r b bs next err (mode & how & size & skip) empty eof room turns gate trace failed other call exactly large.
  set (bytes:=b::bs) in *. assert (some:0<count bytes) by (unfold bytes;cbn;lia).
  unfold Seek.turn_bound in turns;rewrite empty,eof,Z.eqb_refl in turns.
  destruct sf as [|sf];[cbn in turns;lia|]. destruct ff as [|ff];[lia|].
  pose proof call as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & pre & _ & hand & _).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof rh as (_ & _ & [ [impossible _] | (_ & bi & ii & bo & oo & _ & _ & opened & capacity)] & _);[lia|].
  pose proof pre as [( _ & _ & _ & _ & _ & system & _) _].
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ system))) as wf.
  assert (space:GzipReadFileHandleA.room g (n+131072)) by
    (unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,Contract.margin in *;lia).
  pose proof (Small.fill_length g _ r bytes next err size wf trace) as fits.
  rewrite (proj2 (Z.ltb_ge 0 r) ltac:(lia)) in fits.
  set (gf:=Small.stored bo oo bytes (Error.flagged g err)).
  eapply (compose resv R n sf f ff m d lib p g bo oo bytes next err r st ms);try exact width;try eassumption;[symmetry;exact exactly| |].
  - apply (GzipReadSkipDiagnosticA.run resv D tc L R m st d lb lib fk lo B p g n junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms bo oo r bytes next err);first
      [eassumption|exact (or_introl other)|apply Rpt.permitted;exact gate|unfold tc,GzOpenS.GZERROR_TICKS;lia].
  - intros h dx sx Rx cut (mx & libx & fcx & j & t0 & t1 & t2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & t3 & t4 & t5 & t6 & fr &
      -> & saved & whole & keep & listed & fresh & clocks & (alloc & shape) & ids).
    change (h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) in shape.
    destruct (Tail.shape g bo oo bytes err alloc rh empty opened ltac:(lia) other) as
      (live & have & sk & pos & md & H & sz & ended & av & ag & serious & self).
    fold gf in live,have,sk,pos,md,H,sz,ended,av,ag,serious,self.
    rewrite <-shape in live,have,sk,pos,md,H,sz,ended,av,ag,serious,self.
    assert (signed:0<gz_have h<2^31) by (pose proof (GzReadM.gz_rhinv_want g rh);lia).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
    + exact (GzipReadSkipFailureA.buffered resv D (tc-1) L Rx mx sx dx lb libx fk lo B p h n junk ra sp gp tp
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr fcx
         ltac:(congruence) signed ltac:(lia) saved).
    + intros landing frame. eapply evtF_mono.
      * exact (S.done resv D (tc-1) L Rx sx lb libx fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          mx dx h junk fcx landing ltac:(lia) width ltac:(congruence) ltac:(lia) frame).
      * intros resume (mid & ready & first). set (v:=Skip.skipped h) in *.
        pose proof ready as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & local & _ & hv & _).
        pose proof local as [(_ & _ & unique & _ & _ & sys & _) (_ & _ & _ & _ & _ & _ & _ & low & lim & _)].
        pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys))) as local_wf.
        pose proof saved as (_ & _ & handleh & _).
        pose proof (proj1 (proj1 handleh)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          _ & _ & _ & _ & _ & _ & ranges & _).
        assert (covered:gz_skip h=gz_have h) by lia.
        pose proof (GzUngetcRepP.s64_skip_have h ranges) as advance. rewrite Z.min_r in advance by lia.
        assert (margin:Contract.margin v n).
        { unfold Contract.margin in *. change (SysState.s64 (gz_pos h+gz_skip h)+0+n+262144<=GZ_OFF_MAX).
          rewrite advance;lia. }
        assert (readmode:gz_mode v=GZ_READ) by (change (gz_mode h=GZ_READ);congruence).
        assert (final:Native.implMDA Rx (lift resv (Seek.read f (S ff) n v) dx) sx
          (Run.result D L Rx mid dx lb libx fk p v n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) resume).
        { apply (AfterErrorReadPendingSkipSeriousA.read_serious resv D n f (S ff) deep width fuel fetch
            L Rx sx lb libx fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mid dx v resume);first
            [exact readmode|change (gz_how h=COPY);congruence|change (0<gz_size h);lia|reflexivity|change (gz_have h-gz_skip h=0);lia|
             change (gz_eof h=0);congruence|exact serious|exact margin|exact ready]. }
        eapply Kit.implMDA_mono;[exact (read_fresh resv n Rx mid dx libx p v f (S ff) sx resume _ width hv readmode local_wf low
          ltac:(unfold tc in lim;lia) unique final)|].
        intros [[out k] dy] sy' Ry machine [last new]. unfold Run.result in *;cbn [fst snd] in *.
        eapply GzipReadSmallCopyReportedPostA.prefix_after with (resv:=resv)(T:=tc)(st:=st)(fc:=fc)(mid:=mx)(fc1:=fcx)(h:=h);
          first [exact keep|exact listed|exact self|exact ids|exact fresh|exact new|exact whole|exact pre|exact hand|lia|idtac].
        eapply GzipReadFileReportedReturnA.prefix with (di:=dx)(gi:=v)(first:=mid)(fc:=fcx)(st:=sx);
          [reflexivity|reflexivity|reflexivity|exact first|exact last].
Qed.

Theorem nonempty {rc:runConstT} resv D n f ff : 33248<=D -> 0<n<=32768 -> 3*n<=Z.of_nat f -> (0<ff)%nat ->
  Rpt.nonempty resv D n f ff.
Proof.
  intros deep width fuel fetch. apply Rpt.from_exact;[exact deep|exact width|lia|exact fetch|now apply direct].
Qed.
