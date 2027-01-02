(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.

Definition result := (Z * Z * Z)%type.
Definition layout := Write.layout deflate_state result.
Definition model := DeflateApi2.deflatePending14_m.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.

Theorem agree_legacy {I : Type} (images : I -> layout) (proofs : forall i, contract (images i))
    s (sites : forall i, Write.site (images i) model s) :
  (0 <= ds_pending s < 2^32)%Z ->
  forall i, Write.finishes (images i) model (sites i) (DeflateApi2.deflatePending_m s).
Proof.
  intro Fit. rewrite DeflateApi2.deflatePending_m_14 by exact Fit.
  destruct (agree images proofs s sites) as [v [-> Done]]. exact Done.
Qed.
