(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseOI GzWrite_m GzPut_m GzPrintf_m GzFlushM GzErrorS StrError
  GzWriteRun GzRunFacts GzWritePf GzWriteHaveKeepPf GzPrintfRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsWalkS ZArmsFactsS44_58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS SysOkGzI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipGrant.
Local Open Scope Z_scope.
Local Ltac writer Run Have :=
  intros O; pose proof (ZArmsWalkS.wk_wokw_of_OI _ O) as W;
  eexists; eapply ZArmsWalkS.wk_runS_conjS; [eapply Run|eapply Have]; eassumption.
Local Ltac preserve :=
  intros a kept O [R H] ND; lazymatch type of O with context [DslZlibS.ZO_gz ?g] =>
  destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [M|M];
    [exact (ZArmsWalkS.wk_OI_wrel_g g a kept O M (proj1 R M) H ND)
    |first [destruct (proj1 (proj2 R) M) as [-> P]|destruct (proj2 R M) as [-> P]]; split; [assumption|exact O]]
  end.
Local Ltac file K := intros d a gh O S E; eapply K; first [exact E|exact S|apply GzCloseOI.gzclose_ok_of_OI_D, O].
Lemma write g ptr bytes len : 0<=len<2^32 -> (len<2^31 -> len <= GzWrite_m.zlen bytes /\ GzWrite_m.byte_list bytes) ->
  GzipGrant.returns 8 g (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ptr bytes len) snd.
Proof. intros L B. eapply GzipGrant.from_run; [writer GzWritePf.gzwrite_run GzWriteHaveKeepPf.gzwrite_run_h|preserve|file SysOkGzI.K44_AOK]. Qed.
Lemma fwrite g ptr bytes size n : 0<=size<2^64 -> 0<=n<2^64 ->
  (size = 0 \/ 2^64 <= size*n \/ size*n < 2^31) ->
  (0<size*n<2^31 -> size*n<=GzWrite_m.zlen bytes /\ GzWrite_m.byte_list bytes) ->
  GzipGrant.returns 8 g (fun hk => GzPut_m.gzfwrite_m hk g ptr bytes size n) snd.
Proof. intros S0 N D B. eapply GzipGrant.from_run; [writer ZArmsFactsS44_58.put_fwrite_run GzWriteHaveKeepPf.gzfwrite_run_h|preserve|file SysOkGzI.K45_AOK]. Qed.
Lemma putc g ptr c : GzipGrant.returns 16 g (fun hk => GzPut_m.gzputc_m hk g ptr c) snd.
Proof. eapply GzipGrant.from_run; [writer ZArmsFactsS44_58.put_putc_run GzWriteHaveKeepPf.gzputc_run_h|preserve|file SysOkGzI.K46_AOK]. Qed.
Lemma puts g ptr str : GzWrite_m.byte_list str -> GzipGrant.returns 8 g (fun hk => GzPut_m.gzputs_m hk g ptr str) snd.
Proof. intros B. eapply GzipGrant.from_run; [writer ZArmsFactsS44_58.put_puts_run GzWriteHaveKeepPf.gzputs_run_h|preserve|file SysOkGzI.K47_AOK]. Qed.
Lemma printf g fmt ptr str wc : GzWrite_m.byte_list str -> GzipGrant.returns 16 g
  (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt ptr str wc)) snd.
Proof. intros B. eapply GzipGrant.from_run; [writer GzPrintfRunPf.gzprintf_run GzPrintfRunPf.gzprintf_run_h|preserve|file SysOkGzI.K48_AOK]. Qed.
Lemma flush g fl : GzipGrant.returns 16 g (fun hk => GzFlushM.gzflush_m hk g fl) snd.
Proof.
  eapply GzipGrant.from_run.
  - intros O. eexists. eapply (ZArmsWalkS.wk_runS_mfact _ _ _ _ _ _ (fun a => GzStateS.gz_have (snd a) = GzStateS.gz_have g)).
    + apply GzRunFacts.gz_runS_of_runL, ZArmsFactsS44_58.gzflush_runL_w, ZArmsWalkS.wk_wokw_of_OI, O.
    + intros gh [r g'] gh' E. exact (GzWriteHaveKeepPf.gzflush_m_h_thm _ _ g _ gh r g' gh' E).
  - intros a kept O [[P W] H] ND. split; [exact P|]. destruct W as [[W M]|E].
    + exact (ZArmsWalkS.wk_OI_wokw_g g _ kept O M W H P ND).
    + now rewrite E.
  - file SysOkGzI.K49_AOK.
Qed.
