(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunL GzReadRunPd GzRunFacts GzReadM GzReadFuel
  GzErrorS GzReadDecompBPf GzReadLfrS StrError ZHooksS GzipBulkDecompTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnGzipP GzReadProgFactsP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Local Open Scope Z_scope.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation decomp f n g:=(fun hk=>GzReadFuel.rd_decomp StrError.strerror_m f hk g GzReadM.GzToUser n).
Definition progress := GzipBulkDecompTicks.progress.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Section Bind.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run R m d lib p g f fuel n acc st ms Q :
  hand m d lib p g -> gz_mode g=GZ_READ -> gz_have g=0 -> GzReadSAUW2.rd_f2sA g d ->
  0<n<=32768 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP -> 2*gz_size g<=n ->
  impl R (lift (decomp f n g) d) st
    (fun '(v,dx) sx Rx last=>impl Rx (lift (progress f fuel n acc v) dx) sx Q last) ms ->
  impl R (lift (loop f (S fuel) n acc g) d) st Q ms.
Proof.
  intros held mode empty file width live how large native.
  pose proof (proj1 (proj2 file)) as wf.
  destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
  assert (rhe:GzReadRun.gz_rhinvE g) by (split;[exact rh|exact (GzipGetcInvokeAU.msgok m d lib p g held)]).
  assert (rdw:GzReadRun.gz_rdW g) by exact (conj wb (conj wq ui)).
  pose proof (GzReadRunPd.gz_decomp_user_runW g f n ltac:(lia) ltac:(lia)
     (conj (conj rh empty) (proj2 rhe)) rdw how) as runs.
  set (k:=progress f fuel n acc) in *.
  set (seq:=fun hk=>ZIface.sbind (decomp f n g hk) (fun a=>k a hk)).
  assert (same:lift (loop f (S fuel) n acc g) d=lift seq d).
  { rewrite !ZliftSKitP.zliftS_gs0. unfold seq,k.
    rewrite GzReadTurnGzipP.gzd_model by (first [assumption|solve [rewrite how;discriminate]|rewrite Z.min_l by lia;exact large|tauto]).
    rewrite !Z.min_l by lia. reflexivity. }
  rewrite same;unfold seq.
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (decomp f n g) k d
    2 2 8 8 (gz_blks g) (fun v kept=>GzReadRun.rrelUW g v kept /\ 0<=gz_have (snd v)<=n)
    (fun v=>gz_blks (gz_set_have 0 (snd v))) (fun v r kept=>GzReadRun.rrelW (gz_set_have 0 (snd v)) r kept));
    [exact wf| | | |exact native|easy].
  - intros gh valid. destruct (runs gh valid) as (v & gh1 & es & run & log & sch & cfg & ev & ticks & count & req & peak & wf1 & rel).
    exists v,gh1,es. do 10 (split;[assumption|]). split;[exact rel|].
    exact (GzReadTurnGzipP.gzd_decomp_user_have f g n gh v gh1 rhe rdw how ltac:(lia) valid run).
  - intros [[code bytes] h] kept [[inv bounds] count]. apply (GzReadProgFactsP.rp_prog_run
      GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);
      [exact count|exact (proj1 inv)|exact bounds].
  - intros [[code bytes] h]. apply GzReadProgFactsP.rp_prog_lfr.
Qed.
End Bind.
