(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Definition GZA_APRES_NONCLIENT (apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop)
    (aclientS : list ablock -> Z -> Z -> Prop) : Prop :=
  forall (LBs : list ablock) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
    apresS LBs sp X m m' -> (forall a, X a -> X' a \/ ~ aclientS LBs sp a) -> apresS LBs sp X' m m'.



Definition GZA_ACLIENT_FRESH (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop)
    (aclientS : list ablock -> Z -> Z -> Prop) : Prop :=
  forall (L0 L : alayout) (RNG0 RNG : footprint) (s0 s : astateA) (LBs LBs' : list ablock) (m0 m : mem) (k : ablk3)
         (sp a : Z),
    AHEAPS L0 RNG0 s0 LBs m0 ->
    AHEAPS L RNG s LBs' m -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block LBs a -> a < sp -> ~ aclientS LBs sp a.



Section ClientOrigin.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Definition GZA_ACLIENT_ORIGIN (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop)
    (aclientS : list ablock -> Z -> Z -> Prop) : Prop :=
  forall (L : alayout) (R : footprint) (s : astateA) (LBr LBs : list ablock) (m : mem) (sp y : Z) (k : ablk3),
    AHEAPS L R s LBr m -> (forall b, In b LBs -> In b LBr) ->
    In (GzCallA.to_ablockS k) LBr -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP < sp -> aclientS LBs sp y ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP < y
    \/ y + 1 < LibBlkMapA.ab3_addr k
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block LBs y
    \/ (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k < y
        \/ y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= LibBlkMapA.ab3_addr k).
End ClientOrigin.
