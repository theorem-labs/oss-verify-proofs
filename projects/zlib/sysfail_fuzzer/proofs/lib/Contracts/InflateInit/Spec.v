(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.
Import ListNotations.

Inductive request := Default | Window (bits : Z).
Definition width i := match i with Default => DEF_WBITS | Window w => w end.
Definition result := (option inflate_state * ZRet)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (width i).
Definition layout := Hooked.layout request program.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.

Lemma default_window : model Default = model (Window DEF_WBITS).
Proof. reflexivity. Qed.
