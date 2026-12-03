(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM ZHooksS SysState GzipReadPendingSkipModel
  GzipReadSmallCopyModel GzipReadAtSkipBufferModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingSkipContractsA GzipReadPendingSkipReadA
  GzipReadFileLoopRunA GzipReadSkipLoopA GzipReadSkipLoopEndA GzipReadSkipFileFetchA GzipReadFileReportedReturnA
  GzipReadFileFrameA GzipReadFileLiftA GzipReadSmallCopyOrdinaryA GzipReadSmallCopyCasesA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadPendingSkipModel.
Module Buffer := GzipReadAtSkipBufferModel.
Module Small := GzipReadSmallCopyModel.
Module Contract := GzipReadPendingSkipContractsA.
Module Skip := GzipReadSkipLoopA.
Module Run := GzipReadFileLoopRunA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation state := GzipReadFileFrameA.state.

Lemma consume_margin g n : gz_ranges g -> Contract.margin g n -> Contract.margin (GzReadM.gz_skip_have_m g) n.
Proof.
  intros ranges margin. pose proof (GzUngetcRepP.s64_skip_have g ranges) as pos.
  unfold Contract.margin in margin. set (k:=Z.min (gz_have g) (gz_skip g)) in pos |- *.
  change (SysState.s64 (gz_pos g+k)+(gz_skip g-k)+n+262144<=GZ_OFF_MAX). rewrite pos;lia.
Qed.

Theorem run {rc:runConstT} resv D n f ff : 33248<=D -> 0<n<=32768 -> 3*n<=Z.of_nat f -> (0<ff)%nat ->
  GzipReadSmallCopyCasesA.services resv D n -> Contract.services resv D n f ff ->
  forall sf, Contract.at_frame resv D n f ff sf.
Proof.
  intros depth width fuel fetch cases (guarded & reported & serious).
  destruct ff as [|ff];[lia|]. induction sf as [|sf IH];intros L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms (mode & how & size & pending) margin enough initial.
  { pose proof (Model.positive_bound g pending);cbn in enough;lia. }
  pose proof initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & pre & pin & hand & _).
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & ranges & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof rh as (_ & _ & _ & nonnegative & _).
  assert (wide:=GzipReadPendingSkipReadA.wide_room g n rh margin).
  destruct (Z.eq_dec (gz_have g) 0) as [empty|have].
  - destruct (Z.eq_dec (gz_eof g) 0) as [readable|ended].
    + apply A_zallocA.implMDA_prefix. eapply evtF_mono;[apply (Skip.fetch resv D tc);[exact mode|exact empty|exact readable|exact initial]|].
      intros cut call. destruct (GzReadM.gz_serious g && (gz_again g=?0))%bool eqn:guard.
      * apply (guarded sf L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc cut);
          first [assumption|exact I|unfold Contract.pending;tauto].
      * destruct (GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0)
          as [[[r bytes] next] errno] eqn:trace.
        assert (outcome:Small.ordinary r errno bytes \/ (r<0 /\ GzipReadFileErrorModel.report errno bytes)).
        { unfold Small.ordinary,GzipReadFileErrorModel.report. destruct (Z_lt_dec r 0),(Z.eq_dec errno SysState.EAGAIN),bytes;
            intuition (try discriminate;lia). }
        destruct outcome as [ordinary|(failed & reports)].
        -- assert (allowed:gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0).
           { change ((negb ((gz_err g=?0)||(gz_err g=? -5)) && (gz_again g=?0))%bool=false) in guard. destruct (Z.eqb_spec (gz_err g) 0),(Z.eqb_spec (gz_err g) (-5)),
               (Z.eqb_spec (gz_again g) 0);cbn in guard;intuition congruence. }
           apply A_zallocA.implMDA_prefix;eapply evtF_mono.
           ++ eapply (GzipReadSkipFileFetchA.ordinary resv D tc L R m st d lb lib fk lo B p g n junk ra sp gp tp
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc cut r bytes next errno);first [eassumption|lia].
           ++ intros result (mid & bo & oo & storage & next_frame & after).
              set (h:=Small.fetched g bo oo r bytes) in *.
              destruct (GzipReadSmallCopyOrdinaryA.fetched_fields g bo oo r bytes storage) as (self & blocks & total).
              eapply (GzipReadFileLiftA.transport resv R _ (Model.program sf f (S ff) n h) d next errno).
              ** apply Model.ordinary_refill;assumption.
              ** eapply ImplAKit.implMDA_mono.
                 --- apply (IH L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        mid (state d next errno) h junk fc result);[| | |exact next_frame].
                     +++ unfold Contract.pending,h,Small.fetched;destruct (r<?0),(r=?0);exact (conj mode (conj how (conj size pending))).
                     +++ unfold Contract.margin,h,Small.fetched;destruct (r<?0),(r=?0);exact margin.
                     +++ pose proof pre as [(_ & _ & _ & _ & _ & sys & _) _].
                         pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys))) as wf.
                         destruct (Model.refill_bound g bo oo (sy d) r bytes next errno pending empty readable size wf ordinary trace) as (_ & less).
                         fold h in less;rewrite Nat2Z.inj_succ in enough;lia.
                 --- intros [[out hv] dx] sx Rx mx final;eapply GzipReadFileReportedReturnA.prefix
                       with (di:=state d next errno)(gi:=h)(first:=mid)(fc:=fc);
                       [reflexivity|exact blocks|exact self|exact after|exact final].
        -- apply (reported sf IH L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc cut);
             [unfold Contract.pending;tauto|exact empty|exact readable|exact margin|exact enough|exact guard|
              exists r,bytes,next,errno;tauto|exact call].
    + apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ ([],Model.eof_handle g) d st).
      * rewrite Model.eof by (first [eassumption|exact (copy how)|lia]);reflexivity.
      * eapply GzipReadSkipLoopEndA.eof with (D:=D)(junk:=junk)(fc:=fc);first [eassumption|lia].
  - destruct (Z_le_dec (gz_skip g) (gz_have g)) as [covered|incomplete].
    + assert (same:Model.program (S sf) f (S ff) n g=Model.read f (S ff) n (Buffer.skipped g))
        by (extensionality hk;apply Model.done;lia).
      rewrite same. apply A_zallocA.implMDA_prefix.
      eapply evtF_mono;[eapply (Skip.done resv D tc);first [eassumption|lia]|].
      intros cut (mid & ready & first). eapply ImplAKit.implMDA_mono.
      * eapply GzipReadPendingSkipReadA.run with (D:=D)(m:=mid)(g:=Buffer.skipped g);first [eassumption|exact mode|exact how|
        exact size|reflexivity|lia|idtac].
        rewrite <-Buffer.skip_have by lia;apply consume_margin;assumption.
      * intros [[out h] dx] sx Rx mx final. eapply GzipReadFileReportedReturnA.prefix
          with (di:=d)(gi:=Buffer.skipped g)(first:=mid)(fc:=fc);
          [reflexivity|reflexivity|reflexivity|exact first|exact final].
    + set (h:=GzReadM.gz_skip_have_m g).
      assert (same:Model.program (S sf) f (S ff) n g=Model.program sf f (S ff) n h)
        by (extensionality hk;apply Model.partial;lia).
      rewrite same. apply A_zallocA.implMDA_prefix.
      eapply evtF_mono;[eapply (Skip.partial resv D tc);first [eassumption|lia]|].
      intros cut (mid & ready & first). eapply ImplAKit.implMDA_mono.
      * destruct (Model.partial_bound g ltac:(lia)) as (still & less);fold h in still,less.
        apply (IH L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mid d h junk fc cut);
          [exact (conj mode (conj how (conj size still)))|apply consume_margin;assumption|rewrite Nat2Z.inj_succ in enough;lia|exact ready].
      * intros [[out v] dx] sx Rx mx final. eapply GzipReadFileReportedReturnA.prefix
          with (di:=d)(gi:=h)(first:=mid)(fc:=fc);
          [reflexivity|reflexivity|reflexivity|exact first|exact final].
Qed.
