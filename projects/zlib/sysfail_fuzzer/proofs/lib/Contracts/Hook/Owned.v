(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Agreement Total.

Section Linked.
Context {A B : Type} (model : A -> program B).
Record implementation := link {
  image : @Ports.layout A (program B);
  verified : Ports.contract image model;
  semantics : interpreter (machine image)
}.

(* All images use the same hook responses. Their output buffers and
   framed assertions remain attached to the individual machine runs. *)
Theorem common {I} (providers : I -> implementation) q (complete : completes (model q))
    (sites : forall i, Ports.site (image (providers i)) q) e :
  (forall i, settings _ (semantics (providers i)) (entry _ _ (sites i)) = e) ->
  exists x g, evaluates (model q) e x g /\ zg_sched32 g = mask e /\ zg_cfg g = config e /\
    forall i, let p := providers i in let s := entry _ _ (sites i) in
      executes _ (semantics p) s x g (finished (image p) s (live _ _ (sites i))).
Proof.
  intro Same. destruct (complete e) as (x & g & Result & Mask & Config).
  exists x, g. split; [exact Result|]. split; [exact Mask|]. split; [exact Config|].
  intro i. eapply interpret.
  - rewrite Same. exact Result.
  - exact (Ports.shared model (fun j => image (providers j))
      (fun j => verified (providers j)) q sites i).
Qed.
End Linked.
Arguments link {_ _} _ _ _ _.
Arguments verified {_ _ _} _.
