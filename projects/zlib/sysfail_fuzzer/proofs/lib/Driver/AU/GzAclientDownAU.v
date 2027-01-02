(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
Open Scope Z_scope.

 
Definition GZA_ACLIENT_DOWN (aclientS : list ABase.ablock -> Z -> Z -> Prop) : Prop :=
  forall (LBs : list ABase.ablock) (sp sp' a : Z), sp' <= sp -> aclientS LBs sp a -> aclientS LBs sp' a.

 
Lemma aclient_addr_downA {rc : runConstT} : forall CI, GZA_ACLIENT_DOWN (AMalloc_iface.aclient_addr CI).
Proof.
  intros CI LBs sp sp' a Hle H. unfold AMalloc_iface.aclient_addr in *.
  destruct H as [H | H]; [left; lia | right; exact H].
Qed.
