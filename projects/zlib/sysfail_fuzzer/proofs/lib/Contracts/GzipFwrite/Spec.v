(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Source Ports.

Record request := fwrite {
  handle : GzStateS.gzst;
  item_size : Z; items : Z; data : list Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := Z -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun addr hooks =>
  GzPut_m.gzfwrite_m hooks (handle q) addr (data q) (item_size q) (items q).
Definition needed (q : request) := GzStateS.gz_mode (handle q) = GzStateS.GZ_WRITE /\ (0 < item_size q * items q < 2 ^ 31)%Z.
Definition layout := @Source.layout request program data needed.
Definition ports := @Source.ports request program data needed.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Source.call data needed L model.
Definition initialized := @Source.initialized request program data needed.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
