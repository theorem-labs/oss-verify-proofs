(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadRun GzReadRunPf GzRunFacts GzReadLfrS GzErrorRun GzErrorS GzCloseOI ZHooksS SysState StrError
  GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel GzipReadPendingSkipModel GzipReadAtSkipBufferModel GzipReadFileReloadModel GzReadRunPd GzReadDecompBPf GzipReadFileRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadReadWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzLiftSeqA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLiftA GzipReadSkipDiagnosedA
  GzipGetcInvokeA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Seek := GzipReadPendingSkipModel.
Module Skip := GzipReadAtSkipBufferModel.
Module Tail := GzipReadSkipDiagnosedA.
Module Small := GzipReadSmallCopyModel.
Module Error := GzipReadSmallCopyError.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation stored g bo oo bytes err := (Small.stored bo oo bytes (Error.flagged g err)).
Local Notation diagnosed g err b := (gz_error_m g (-1) (Some (StrError.strerror_m err)) b).

Lemma run_read f ff n h : 0<n -> GzReadRun.gz_rhinvE h -> GzReadRun.gz_rdW h ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (Seek.read f ff n h) (gz_blks h) (fun _ _=>True).
Proof.
  intros positive rh wide. unfold Seek.read;rewrite Z.sub_0_r.
  pose proof (GzReadReadWS.rdl_Lr_le7 h) as bound.
  eapply GzReadRunPf.gz_runL_bindN with (n1:=GzReadReadWS.Lr h)(j1:=GzReadReadWS.Lr h)(n2:=0)(j2:=0);
    [lia|lia|lia| |].
  - apply (GzReadReadWS.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
      GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);[exact positive|exact (conj rh wide)].
  - intros [bs v] kept _. apply GzRunFacts.gz_runL_ret;[lia|lia|exact I].
Qed.

Lemma read_lfr f ff n h : GzRunFacts.gz_lfr ZHooksD.G0 (Seek.read f ff n h).
Proof.
  unfold Seek.read. apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_read_loop_lfr_rd|].
  intros [bs v];apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma skip_read_invariant h g bo oo bytes err alloc :
  h=diagnosed (stored g bo oo bytes err) err alloc ->
  GzReadRun.gz_rdW g -> GzReadRun.gz_rdW (Skip.skipped h).
Proof.
  intros -> live. unfold Error.flagged,GzipReadFileErrorModel.flagged.
  destruct alloc,(err=?SysState.EAGAIN);exact live.
Qed.

Lemma compose {rc:runConstT} resv R n sf f ff m d lib p g bo oo bytes next err r st ms E Q :
  let gf:=stored g bo oo bytes err in let old:=GzipReadFileFrameA.state d next err in
  0<n<=32768 -> 0<gz_size g -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_eof g=0 -> gz_have g=0 -> gz_out g=Some (bo,oo) ->
  err<>SysState.EAGAIN -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> 0<count bytes -> count bytes=gz_skip g ->
  handle m d lib p g -> SysState.sys_wf (sy d) ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,err) -> r<0 ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv gf (-1) (Some (StrError.strerror_m err)) old) st E ms ->
  (forall h dx sx Rx cut,E (h,dx) sx Rx cut -> ImplA.implMDA Rx (lift resv (Seek.read f (S ff) n (Skip.skipped h)) dx) sx Q cut) ->
  ImplA.implMDA R (lift resv (Seek.program (S (S sf)) f (S ff) n g) d) st Q ms.
Proof.
  intros gf old width size mode how eof empty opened other gate some same hand wf trace failed native finish.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  pose proof (GzipReadFileReloadModel.load_wf g (2*gz_size g) (sy d) r bytes next err ltac:(lia) wf trace) as wf'.
  pose proof (Small.fill_length g _ r bytes next err size wf trace) as fits.
  rewrite (proj2 (Z.ltb_ge 0 r) ltac:(lia)) in fits.
  set (diag:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk gf (-1) (Some (StrError.strerror_m err))).
  set (resume:=fun h=>Seek.read f (S ff) n (Skip.skipped h)).
  eapply GzipReadFileLiftA.transport with (after:=fun hk=>ZIface.sbind (diag hk) (fun h=>resume h hk)) (sy:=next)(err:=err).
  - rewrite (Seek.reported_refill (S sf) f ff n g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
      _ _ [] r bytes next err empty eof how opened gate failed (or_introl other) trace).
    apply (f_equal (fun a=>a (ZHooksS.gs0 old))). unfold diag,resume.
    apply Error.after_diagnosis. intros alloc. set (h:=diagnosed gf err alloc).
    assert (have:gz_have h=count bytes) by (unfold h,gf;destruct alloc;reflexivity).
    assert (skip:gz_skip h=gz_skip g) by (unfold h,gf,Error.flagged,GzipReadFileErrorModel.flagged;destruct alloc,(err=?SysState.EAGAIN);reflexivity).
    rewrite Seek.failed_buffered,Seek.done by lia. reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 diag resume old 1 1 8 8
      (gz_blks gf) _ (fun h=>gz_blks (Skip.skipped h)) (fun _ _ _=>True) st E Q ms).
    + exact wf'.
    + unfold diag. apply GzErrorRun.gz_error_runL;[|apply Permutation_refl|].
      * pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as valid.
        unfold gf,Error.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);exact valid.
      * intros text eq b. injection eq as <-. apply GzReadRunPf.req_ok_msg;[|apply GzReadRunPf.strerror_short].
        unfold gf,Error.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);exact (GzReadM.gz_rhinv_path g rh).
    + intros h kept [_ [alloc shape]].
      destruct (Tail.shape g bo oo bytes err alloc rh empty opened ltac:(lia) other) as (live & have & sk & _).
      fold gf in live,have,sk. rewrite <-shape in live,have,sk.
      unfold resume. apply run_read.
      * lia.
      * split;[apply Skip.invariant;[exact live|lia]|].
        unfold GzReadRun.gz_msgok. change (gz_err h=ZIface.Z_MEM_ERROR -> gz_msg h=GzNoMsg).
        rewrite shape;apply GzCloseOI.gz_error_m_memmsg.
      * eapply skip_read_invariant;[exact shape|exact (conj wb (conj wq ui))].
    + intros h. apply read_lfr.
    + exact native.
    + exact finish.
Qed.
