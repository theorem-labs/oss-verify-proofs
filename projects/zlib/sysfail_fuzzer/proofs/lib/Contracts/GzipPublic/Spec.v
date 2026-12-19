(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzWrite_m GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Source Ports.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Export Spec.
Definition model (q : request) : program := fun addr hooks =>
  GzWrite_m.gzwrite_m hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m
    (handle q) addr (source q) (length q).
Definition needed (q : request) := GzStateS.gz_mode (handle q) = GzStateS.GZ_WRITE /\ (0 < length q < 2 ^ 31)%Z.
Definition layout := @Source.layout request program source needed.
Definition ports := @Source.ports request program source needed.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Source.call source needed L model.
Definition initialized := @Source.initialized request program source needed.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
