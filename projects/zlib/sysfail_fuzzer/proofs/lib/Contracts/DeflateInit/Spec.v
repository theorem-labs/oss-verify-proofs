(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.
Import ListNotations.

Record request := args { compression : Z; window : Z; memory_level : Z; strategy : Z }.
Definition result := (option deflate_state * ZRet)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0)
    (compression i) Z_DEFLATED (window i) (memory_level i) (strategy i).
Definition layout := Hooked.layout request program.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.
