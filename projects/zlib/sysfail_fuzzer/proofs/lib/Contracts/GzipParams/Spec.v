(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzSetparamsM GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Record request := parameters {
  handle : GzStateS.gzst;
  compression : Z;
  policy : Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun hooks =>
  GzSetparamsM.gzsetparams_m hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m
    (handle q) (compression q) (policy q).
Definition layout := @GzipState.Spec.layout request program handle.
Definition ports := @GzipState.Spec.ports request program handle.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
