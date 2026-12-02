(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseOI GzRdOpsM GzReadM Arms.GzRdRunOIS GzReadFuel Arms.GzGetsRunOI GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS35_38 ZArmsFactsS39_43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ZArmsRun39S ZArmsRun40_43S SysOkGzI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipGrant.
Local Open Scope Z_scope.
Local Ltac absent K :=
  intros d a gh O S E; eapply K; first [exact E|exact S|apply GzCloseOI.gzclose_ok_of_OI_D, O].
Lemma params g l s : GzipGrant.returns 9 g (ZArmsFactsS35_38.M38 g l s) snd.
Proof.
  eapply GzipGrant.from_run; [apply ZArmsFactsS35_38.run38_runS| |absent SysOkGzI.K38_AOK].
  intros a kept O P. exact P.
Qed.
Lemma read g len : 0 <= len <= Z.of_N DslZlibS.SC_IO -> GzipGrant.returns 9 g (ZArmsFactsS39_43.M39 len g) snd.
Proof.
  intros L. eapply GzipGrant.from_run; [intros O; apply (proj1 (ZArmsRun39S.run39 g len O L))| |absent SysOkGzI.K39_AOK].
  intros a kept O P. exact P.
Qed.
Lemma fread g size n : 0<=size -> 0<=n -> GzipGrant.returns 9 g (ZArmsFactsS39_43.M40 size n g) snd.
Proof.
  intros Size Count. eapply GzipGrant.from_run; [intros O; apply (proj1 (ZArmsRun40_43S.run40 g size n O Size Count))| |absent SysOkGzI.K40_AOK].
  intros a kept O P. exact P.
Qed.
Lemma getc g v : GzipGrant.returns 9 g (ZArmsFactsS39_43.M41 v g) snd.
Proof.
  eapply GzipGrant.from_run.
  - intros O. unfold ZArmsFactsS39_43.M41. destruct (v =? 0)%N.
    + destruct (GzRdRunOIS.gzgetc_macro_runOI_arm g O) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL, R.
    + destruct (GzRdRunOIS.gzgetc_runOI_arm g O) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL, R.
  - intros a kept O P. exact P.
  - intros d a gh O S E. unfold ZArmsFactsS39_43.M41 in E.
    pose proof (GzCloseOI.gzclose_ok_of_OI_D g O) as C.
    destruct (v =? 0)%N; [|exact (SysOkGzI.K41_AOK g C _ _ _ S E)].
    unfold GzRdOpsM.gzgetc_macro_m in E. destruct (GzStateS.gz_have g =? 0); cbn [negb] in E;
      [exact (SysOkGzI.K41_AOK g C _ _ _ S E)|unfold ZIface.sret in E; injection E as _ <-; exact S].
Qed.
Lemma ungetc g c : GzipGrant.returns 12 g (ZArmsFactsS39_43.M42 c g) snd.
Proof.
  eapply GzipGrant.from_run.
  - intros O. destruct (GzRdRunOIS.gzungetc_runOI_arm g c O) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL, R.
  - intros a kept O P. exact P.
  - absent SysOkGzI.K42_AOK.
Qed.
Lemma gets g len : 0 <= len <= Z.of_N DslZlibS.SC_IO -> GzipGrant.returns 8 g (ZArmsFactsS39_43.M43 len g) snd.
Proof.
  intros L. eapply GzipGrant.from_run; [intros O; apply (proj1 (ZArmsRun40_43S.run43 g len O L))| |absent SysOkGzI.K43_AOK].
  intros a kept O P. exact P.
Qed.
