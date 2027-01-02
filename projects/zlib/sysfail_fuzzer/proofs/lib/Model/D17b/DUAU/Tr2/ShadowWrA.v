(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
Local Open Scope Z_scope.

Section WithSegs.
Variable segs : list Segment.

Definition shw (m : word -> option byte) (a n : Z) : Prop :=
  wr_at segs m (shadow_of a) (Z.of_nat (nshz a n)).

Definition stk_shw (m : word -> option byte) (sp STK : Z) : Prop :=
  shw m (sp - STK) STK.

End WithSegs.
