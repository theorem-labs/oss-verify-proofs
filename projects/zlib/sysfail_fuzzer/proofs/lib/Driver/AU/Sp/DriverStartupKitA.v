(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainStrerrA.

Lemma seed en inp w V m mo : A_j2pBase.j2at en inp w V m mo -> LocPin0InstSAU.exit_kitSAU0 m -> DriverRuntimeKitA.kit m.
Proof. intros start kit. exact (conj kit (MainStrerrA.strerr_slot_mainA en inp w V m mo start)). Qed.
