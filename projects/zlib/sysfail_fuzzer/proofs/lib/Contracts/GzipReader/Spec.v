(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzReadM StrError GzErrorS GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Sink.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Export Spec.
Definition result := (Z * list Z * GzStateS.gzst)%type.
Definition program := nat -> nat -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun fuel skip hooks =>
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hooks fuel skip fuel (count q) (handle q).
Definition observe (q : request) (r : result) : option (list Z) := Some (snd (fst r)).
Definition layout := @Sink.layout request program result observe.
Definition ports := @Sink.ports request program result observe.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Sink.call observe L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
