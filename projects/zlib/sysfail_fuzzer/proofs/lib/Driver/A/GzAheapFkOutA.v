(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.

Section FkOut.
Context {rc : runConstT}.



Definition GZA_AHEAP_FKOUT (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
    AHEAPS L RNG s LBs m ->
    (forall k : (AsanCtrl.aptr * Z * Z)%type, In (GzCallA.to_ablockS k) LBs ->
       LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= LibBlkMapA.ab3_addr k)
    /\ (forall (cls A n : Z),
          In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cls) A n) LBs ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L <= A
          /\ A + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= ATOP
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)
    /\ (forall k : (AsanCtrl.aptr * Z * Z)%type, In (GzCallA.to_ablockS k) LBs ->
          ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L <= LibBlkMapA.ab3_addr k
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
               + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)).
End FkOut.
