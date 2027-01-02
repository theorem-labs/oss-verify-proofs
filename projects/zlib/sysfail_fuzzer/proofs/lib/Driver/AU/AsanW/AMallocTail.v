(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AMalloc_iface.
Open Scope Z_scope.

Section AMallocTail.
  Context {rc : runConstT}.

   
  Definition ablock_tail8 (AI : AMallocIface) : Prop :=
    forall L RNG st LB m p A n,
      AHEAP AI L RNG st LB m -> In (HB p A n) LB ->
      exists bs : list byte, bytes_at asegs m (A + n) bs /\ Z.of_nat (length bs) = (- (A + n)) mod 8
                             /\ rng RNG A (n + Z.of_nat (length bs)).
End AMallocTail.
