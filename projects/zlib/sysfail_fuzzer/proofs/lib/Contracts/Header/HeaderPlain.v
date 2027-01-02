(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiGhPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Spec Plain.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Field.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.

Section Header.
Context {rc : runConstT}.

Definition field : forall m ha k h, Factor.factor (ZtHrepP.hrep m ha k h)
  (holds (Field.done psegsS (Field.location (ha k)) h) m).
Proof. Field.extract psegsS ZtHrepP.hrep ZtRepP.gzh_cells. Defined.

Theorem verified : Spec.contract (Plain.image ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp field).
Proof. exact (Plain.lift _ _ _ field ZiGhPE.zi_gh_P2_e). Qed.

Definition header := Plain.lower _ _ _ field verified.
End Header.
