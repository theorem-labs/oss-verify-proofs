(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec LibInvD.
From Stdlib Require Import ZArith.

Lemma LI_zt_es_ok : forall OI, ArmSpec.LI_ZT_ES_law (LibInvD.libinvD OI).
Proof. intros OI d s e H. destruct d. exact H. Qed.
