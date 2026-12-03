(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.

 
Definition GZA_AHEAP_GAP (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3) (b : ablock),
    AHEAPS L RNG s LBs m -> In (GzCallAU.to_ablockS k) LBs -> In b LBs -> b <> GzCallAU.to_ablockS k ->
    LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
       + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b < LibBlkMapA.ab3_addr k.

 
Definition GZA_AHEAP_NOT_KHIGH (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop) : Prop :=
  forall (L : alayout) (R : footprint) (s : astateA) (bs : list ablock) (m : mem) (k : ablk3),
    AHEAPS L R s bs m -> In (GzCallAU.to_ablockS k) bs -> LibBlkMapA.ab3_addr k <> Shadow.KHIGH.
