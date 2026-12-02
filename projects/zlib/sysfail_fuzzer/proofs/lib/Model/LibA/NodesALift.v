(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require TopLevel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma at_nodeA_lift : forall segs tail n RNG ms,
  at_nodeA segs n RNG ms ->
  at_nodeA (segs ++ tail) n RNG (TopLevel.set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail n RNG ms H.
  destruct n; cbn [at_nodeA] in H |- *;
    try (destruct H as [Ha Hc]; split; [apply TopLevel.at_node_lift; exact Ha| exact Hc]);
    try contradiction;
    try exact H.
   
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9 & iovs & H10 & H11).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|]. split; [exact H7|]. split; [reflexivity|]. split; [exact H9|].
  exists iovs. split; [apply TopLevel.bytes_at_app_tail; exact H10|].
  eapply Forall2_impl; [| exact H11]. intros iov bs (A & B & C & D).
  split; [exact A|]. split; [exact B|]. split; [apply TopLevel.bytes_at_app_tail; exact C| exact D].
Qed.
