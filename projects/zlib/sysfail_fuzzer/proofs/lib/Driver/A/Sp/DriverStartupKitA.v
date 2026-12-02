(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_j2pBase DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St Require MainStrerrA.

Lemma seed en inp w V m mo : A_j2pBase.j2at en inp w V m mo ->
  LocPin0InstSA.exit_kitSA0 m -> DriverRuntimeKitA.kit m.
Proof. intros J K. exact (conj K (MainStrerrA.strerr_slot_mainA en inp w V m mo J)). Qed.
