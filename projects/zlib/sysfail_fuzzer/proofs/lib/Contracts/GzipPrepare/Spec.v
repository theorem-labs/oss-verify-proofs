(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzWrite_m StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition request := GzStateS.gzst.
Definition result := (Z * request)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Inductive task := Initialize | Fill.
Definition model k (g : request) : program := fun hooks =>
  match k with
  | Initialize => GzWrite_m.gz_init_m hooks (GzErrorS.gz_error_h hooks) g
  | Fill => GzWrite_m.gz_zero_m hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m g
  end.
Definition layout := @GzipState.Spec.layout request program (fun g => g).
Definition ports := @GzipState.Spec.ports request program (fun g => g).
Definition contract k (L : layout) := Ports.contract (ports L) (model k).
Definition call k (L : layout) := Ports.call (ports L) (model k).
Definition shared k {I : Type} (images : I -> layout) :=
  Ports.shared (model k) (fun i => ports (images i)).
