(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.

Definition result := (Z * list Z)%type.
Definition layout := Write.layout inflate_state result.
Definition model := InflateApi2.inflateGetDictionary_m.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
