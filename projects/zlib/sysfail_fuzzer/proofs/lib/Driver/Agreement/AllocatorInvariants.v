(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokInvA MokRulesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St Require AsanPlanSound.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInvSA MokRulesSA.
Module Old := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanPlanSound.APS.
Module New := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St.AsanPlanSound.APS.

Lemma separated ms : Old.seps ms <-> New.seps ms.
Proof. split; intro S; induction S; constructor; assumption. Qed.

Lemma kernel_ranges b l p nl st xs mo :
  MokInvA.mok_kinvx b l p nl st xs mo <-> MokInvSA.mok_kinvx b l p nl st xs mo.
Proof. split; intros []; constructor; assumption. Qed.

Lemma map_bounds b l p n y st xs mo :
  MokInvA.mok_kext b l p n y st xs mo <-> MokInvSA.mok_kext b l p n y st xs mo.
Proof. split; intros []; constructor; first [assumption|apply separated; assumption]. Qed.

Lemma kernel_inv b l p nl n y st mo :
  MokInvA.kall b l p nl n y st mo <-> MokInvSA.kall b l p nl n y st mo.
Proof.
  split; intros [K E]; split; [now apply kernel_ranges|now apply map_bounds|
    now apply kernel_ranges|now apply map_bounds].
Qed.

Lemma shadow_inv na k st xs mo rng allowed :
  MokInvA.mok_finvy na k st xs mo rng allowed <-> MokInvSA.mok_finvy na k st xs mo rng allowed.
Proof. split; intros []; constructor; assumption. Qed.

Lemma malloc_post {rc : RunConst.runConstT} resv b l p nl na n y h st mo k req k' r rng allowed mo' :
  MokRulesA.apost resv b l p nl na n y h st mo k req k' r rng allowed mo' ->
  MokRulesSA.apost resv b l p nl na n y h st mo k req k' r rng allowed mo'.
Proof.
  intros (E & K & F & R). split; [exact E|]. split; [now apply kernel_inv|].
  split; [now apply shadow_inv|exact R].
Qed.
Lemma free_post b l p nl na n y h st mo k id r rng allowed mo' :
  MokRulesA.fpost b l p nl na n y h st mo k id r rng allowed mo' ->
  MokRulesSA.fpost b l p nl na n y h st mo k id r rng allowed mo'.
Proof.
  intros (K & F & R). split; [now apply kernel_inv|]. split; [now apply shadow_inv|exact R].
Qed.
