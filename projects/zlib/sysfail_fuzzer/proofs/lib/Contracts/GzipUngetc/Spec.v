(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzRdOpsM StrError GzErrorS GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Record request := push {
  handle : GzStateS.gzst;
  character : Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := nat -> nat -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun fuel skip hooks =>
  GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hooks skip fuel (character q) (handle q).
Definition layout := @GzipState.Spec.layout request program handle.
Definition ports := @GzipState.Spec.ports request program handle.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).

Lemma strengthen L pin :
  contract L -> contract (GzipState.Spec.restrict handle L pin).
Proof.
  intros Run t F [_ Setup] Dis Own.
  exact (Run t F Setup Dis Own).
Qed.
