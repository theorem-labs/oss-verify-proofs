(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition request := GzStateS.gzst.
Definition result := GzStateS.gzst.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (err : Z) (message : option (list Z)) (g : request) : program :=
  fun hk => GzErrorS.gz_error_h hk g err message.
Definition layout := @GzipState.Spec.layout request program (fun g => g).
Definition ports := @GzipState.Spec.ports request program (fun g => g).
Definition contract err message (L : layout) := Ports.contract (ports L) (model err message).
Definition call err message (L : layout) := Ports.call (ports L) (model err message).
Definition shared err message {I : Type} (images : I -> layout) :=
  Ports.shared (model err message) (fun i => ports (images i)).
