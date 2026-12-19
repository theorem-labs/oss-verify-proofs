(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec.

Definition model := @Copy.Spec.copy deflate_state Api14.deflateCopy14_m.
Definition layout := Copy.Spec.layout deflate_state.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.
