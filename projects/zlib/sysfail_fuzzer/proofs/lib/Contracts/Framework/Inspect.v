(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Resource Write Ports.

Section Query.
Context {A B : Type} (L : Write.layout A B) (model : A -> B).
Let M := Write.abi L.
Definition input s := Resource.payload (Write.supplied _ _ L s).

(* Recover the fields read by a query even if it used the stack or
   changed errno. The caller only separates them from possible writes. *)
Lemma call (proof : Write.contract L model) q (c : Write.site L model q) :
  let s := Ports.entry _ _ c in let F := Ports.live _ _ c in
  apart (Operation.scratch M s) (support (input s)) ->
  Operation.run M s (fun r =>
    Operation.returns M s (model q) r /\ holds (star (input s) F) (ms_mem r)).
Proof.
  intros s F D.
  refine (Operation.mono M s _ _ (Write.call L model proof q c) _).
  intros r (Post & _ & _ & Frame).
  destruct (Ports.owns _ _ c) as [[Sep [Read _]] _].
  exact (conj Post (conj Sep (conj
    (frame _ _ _ _ D (Operation.preserve M s (model q) r Post) Read) Frame))).
Qed.
End Query.
