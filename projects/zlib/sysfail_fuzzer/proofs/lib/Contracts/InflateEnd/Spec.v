(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.
Import ListNotations.

Definition request := (inflate_state * zstrm)%type.
Definition result := ZRet.
Definition program := Schedule.program result.
Definition model (i : request) : program := fun hk =>
  Inflate.inflateEnd_m hk (fst i) (mkZCall [] 0 (snd i)).
Definition layout := Hooked.layout request program.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.

(* A release can call free but never asks for an allocation size. *)
Lemma request_irrelevant {St ptr T H} alloc free req req' i d :
  @ZHooksD.zliftD St ptr T H alloc free _ req ZHooksD.G0 (model i) d =
  @ZHooksD.zliftD St ptr T H alloc free _ req' ZHooksD.G0 (model i) d.
Proof.
  unfold ZHooksD.zliftD, model, Inflate.inflateEnd_m.
  destruct (Inflate.inflateStateCheck (fst i)), (is_window_blk (fst i)); reflexivity.
Qed.
