(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Borrow Ports.

Definition input := (deflate_state * zstrm * list Z)%type.
Definition result := (deflate_state * ZRet)%type.
Definition model (i : input) :=
  let '(ds, z, d) := i in Api14.deflateSetDictionary14_m ds (mkZCall nil 0 z) d.
Definition values (q : input) := snd q.
Definition layout := @Borrow.layout input result values.
Definition ports := @Borrow.ports input result values.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Borrow.call values L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
