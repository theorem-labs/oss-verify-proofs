(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiGetHeaderUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Spec Ubsan.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Field.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.

Section Header.
Context {rc : runConstT}.

Definition field : forall m ha k h, Factor.factor (ZtHrepU.hrep m ha k h)
  (holds (Field.done psegsUS (Field.location (ha k)) h) m).
Proof. Field.extract psegsUS ZtHrepU.hrep ZtRepU.gzh_cells. Defined.

Theorem verified : Spec.contract (Ubsan.image ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp field).
Proof. exact (Ubsan.lift _ _ _ field ZiGetHeaderUE.getheader_U_e). Qed.

Definition header := Ubsan.lower _ _ _ field verified.
End Header.
