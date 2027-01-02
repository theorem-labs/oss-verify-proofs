(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzHeapRd.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable RHEAP : PState -> list block -> mem -> Prop.

   
  Definition GZ_RHEAP_RD_UPTO8 : Prop :=
    forall (s : PState) (L : list block) (m : mem) (b : block) (x : Z),
      RHEAP s L m -> In b L -> blk_addr b <= x <= blk_addr b + blk_size b ->
      exists bs : list byte, bytes_at psegsS m x bs
        /\ x + Z.of_nat (length bs) = blk_addr b + blk_size b + (- (blk_addr b + blk_size b)) mod 8
        /\ x + Z.of_nat (length bs) <= ATOP.

   
  Definition GZ_RHEAP_AL16 : Prop :=
    forall (s : PState) (L : list block) (m : mem) (k : block), RHEAP s L m -> In k L -> blk_addr k mod 16 = 0.
End GzHeapRd.
