(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Inductive entrypoint := Seek | Seek64.

Record request := seek {
  handle : GzStateS.gzst;
  displacement : Z;
  origin : Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun hooks =>
  GzSeekM.gzseek_m hooks (handle q) (displacement q) (origin q).
Definition layout := @GzipState.Spec.layout request program handle.
Definition ports := @GzipState.Spec.ports request program handle.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).

Lemma same_program g displacement origin hooks :
  model (seek g displacement origin) hooks = GzSeekM.gzseek64_m hooks g displacement origin.
Proof. reflexivity. Qed.
