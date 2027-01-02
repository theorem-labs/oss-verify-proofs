(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzRunFacts GzRunS GzRunBig GzRdBig2Pf
  GzCloseRunNoWf DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunOI GzGetsRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsModelSD ZArmsWalkS ZArmsFactsS39_43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunOIS.
Open Scope Z_scope.

 
Theorem run40 : ZArmsFactsS39_43.RUN40_stmt.
Proof.
  intros g size nitems HOI HS HN. split.
  - destruct (GzRdRunOIS.gzfread_runOI_arm g size nitems HOI HS HN) as [j R]. exists j.
    apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzRdBig2Pf.gzfread_big2 g size nitems GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI HS HN).
Qed.

Theorem run41 : ZArmsFactsS39_43.RUN41_stmt.
Proof.
  intros g v HOI _. unfold ZArmsFactsS39_43.M41. destruct (v =? 0)%N; split.
  - destruct (GzRdRunOIS.gzgetc_macro_runOI_arm g HOI) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzRdBig2Pf.gzgetc_macro_big2 g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI).
  - destruct (GzRdRunOIS.gzgetc_runOI_arm g HOI) as [j R]. exists j. apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzRdBig2Pf.gzgetc_big2 g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI).
Qed.

Theorem run42 : ZArmsFactsS39_43.RUN42_stmt.
Proof.
  intros g c HOI _. split.
  - destruct (GzRdRunOIS.gzungetc_runOI_arm g c HOI) as [j R]. exists j.
    apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzRdBig2Pf.gzungetc_big2 g c GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI).
Qed.

Theorem run43 : ZArmsFactsS39_43.RUN43_stmt.
Proof.
  intros g len HOI HL. split.
  - destruct (GzGetsRunOI.gzgets_runOI g len HOI (proj1 HL)) as [j R]. exists j.
    apply GzRunFacts.gz_runS_of_runL. exact R.
  - exact (GzRdBig2Pf.gzgets_big2 g len GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) HOI (proj1 HL)).
Qed.

 
Local Ltac close4 GZ := first [exact (ZArmsWalkS.AM0D GZ) | exact run40 | exact run41 | exact run42 | exact run43].

Theorem armPSD_40 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 40%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armPS_40_W; close4 GZ. Qed.
Theorem armLSD_40 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 40%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armLS_40_W; close4 GZ. Qed.
Theorem armPSD_41 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 41%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armPS_41_W; close4 GZ. Qed.
Theorem armLSD_41 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 41%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armLS_41_W; close4 GZ. Qed.
Theorem armPSD_42 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 42%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armPS_42_W; close4 GZ. Qed.
Theorem armLSD_42 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 42%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armLS_42_W; close4 GZ. Qed.
Theorem armPSD_43 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 43%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armPS_43_W; close4 GZ. Qed.
Theorem armLSD_43 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 43%N.
Proof. intros GZ sc. eapply ZArmsFactsS39_43.armLS_43_W; close4 GZ. Qed.
