(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunL GzReadRunPd GzRunFacts GzReadM GzReadFuel
  GzErrorS GzReadDecompBPf GzReadLfrS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP gzgets_siteP_model gzgets_siteP_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Local Open Scope Z_scope.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fetch:=gzgets_siteP_kit.fetch_m.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Section Bind.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run R m d lib p g f fuel n acc st ms Q :
  hand m d lib p g -> gz_mode g=GZ_READ -> gz_have g=0 -> GzReadSAUW2.rd_f2sA g d ->
  0<n<=32768 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> (gz_how g=LOOK \/ n<2*gz_size g) ->
  impl R (lift (fetch f g) d) st
    (fun '(v,dx) sx Rx last=>impl Rx (lift (GzReadTurnFetchP.rtf_K f fuel n acc v) dx) sx Q last) ms ->
  impl R (lift (loop f (S fuel) n acc g) d) st Q ms.
Proof.
  intros held mode empty file width live how native.
  pose proof (proj1 (proj2 file)) as wf.
  destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
  pose proof (gzgets_siteP_model.gm_fetch_runPdR g f (conj (conj rh empty) (GzipGetcInvokeAU.msgok m d lib p g held))
    (conj wb (conj wq ui))) as runs.
  set (k:=GzReadTurnFetchP.rtf_K f fuel n acc) in *.
  set (seq:=fun hk=>ZIface.sbind (fetch f g hk) (fun a=>k a hk)).
  assert (same:lift (loop f (S fuel) n acc g) d=lift seq d).
  { rewrite !ZliftSKitP.zliftS_gs0. unfold seq,k.
    rewrite GzReadTurnFetchP.rtf_loop_fetch by (first [assumption|rewrite Z.min_l by lia;exact how|tauto]).
    reflexivity. }
  rewrite same;unfold seq.
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (fetch f g) k d
    7 5 7 7 (gz_blks g) (gzgets_siteP_model.gm_PDR g) (fun a=>gz_blks (snd a)) (fun _ _ _=>True));
    [exact wf| | | |exact native|easy].
  - eapply GzRunFacts.gz_runL_of_runLd with (n:=GzReadRunL.gz_fetch_nL g).
    + intros [code h]. unfold GzReadRunL.gz_fetch_nL,GzReadRun.gz_chg;cbn [snd].
      pose proof (GzReadSkipW.psiL_range g);pose proof (GzReadSkipW.psiL_range h).
      destruct (GzReadRun.gz_exitR (code,h));[lia|]. match goal with |-context[if ?b then _ else _]=>destruct b;lia end.
    + eapply GzRunFacts.gz_runLd_weaken;[ | | |exact runs];[intros;apply Z.le_refl|apply Z.le_refl|intros a kept [facts _];exact facts].
  - intros [code h] kept [relation _]. unfold k,GzReadTurnFetchP.rtf_K;cbn [snd] in *.
    destruct ((n=?0)||((code=? -1)&&(gz_have h=?0)))%bool.
    + apply GzRunFacts.gz_runL_ret;[lia|lia|exact I].
    + eapply GzRunFacts.gz_runL_weaken;[apply GzReadReadW.rdl_Lr_le7|apply GzReadReadW.rdl_Lr_le7|intros;exact I|].
      apply (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
        GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);
        [lia|exact (conj (proj1 (proj1 relation)) (proj2 relation))].
  - intros [code h]. unfold k,GzReadTurnFetchP.rtf_K. destruct ((n=?0)||((code=? -1)&&(gz_have h=?0)))%bool.
    + apply GzRunFacts.gz_lfr_ret.
    + apply GzReadLfrS.gz_read_loop_lfr_rd.
Qed.
End Bind.
