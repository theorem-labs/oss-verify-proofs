(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Source Ports.

Record request := render {
  handle : GzStateS.gzst;
  format_text : list Z;
  pieces : list (list Z);
  count : Z
}.
Definition result := (Z * GzStateS.gzst)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun h =>
  GzPrintf_m.gzvprintf_x h (handle q) (concat (pieces q)) (count q).
Definition needed (q : request) := True.
Definition layout := @Source.layout request program format_text needed.
Definition ports := @Source.ports request program format_text needed.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Source.call format_text needed L model.
Definition initialized := @Source.initialized request program format_text needed.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
