(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzWrite_m GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Source Ports.

Record request := write {
  handle : GzStateS.gzst;
  length : Z;
  source : list Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := Z -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun addr hooks =>
  GzWrite_m.gz_write_m hooks (GzErrorS.gz_error_h hooks) StrError.strerror_m
    (handle q) addr (source q) (length q).
Definition needed (q : request) := True.
Definition layout := @Source.layout request program source needed.
Definition ports := @Source.ports request program source needed.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Source.call source needed L model.
Definition initialized := @Source.initialized request program source needed.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
