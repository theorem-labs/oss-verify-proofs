(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA RTlsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Definition lregs0SAU (SP GP SPE V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 SP)
      x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 (V + 192)) (Z_to_bv 64 16) x20 (Z_to_bv 64 SHB) x22 (Z_to_bv 64 (shadow_of FB)) x24
      (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 (V + 576)) x28 x29 x30 x31.
