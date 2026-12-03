(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface GzCallP.
Open Scope Z_scope.

Section GzRclientSplit.
Context {rc : runConstT}.

Lemma gz_rclient_splitP : GzCallP.GZ_RCLIENT_SPLIT RMalloc_iface.rclient_addr.
Proof.
  intros LB sp a H. unfold RMalloc_iface.rclient_addr in H.
  destruct H as [H | [[H1 H2] | H]].
  - left. exact H.
  - right. left. pose proof (@ATOP_lo rc) as HA. lia.
  - right. right. exact H.
Qed.

End GzRclientSplit.
