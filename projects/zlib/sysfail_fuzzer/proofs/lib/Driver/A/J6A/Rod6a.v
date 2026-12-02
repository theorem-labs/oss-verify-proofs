(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Local Open Scope Z_scope.

Definition ROD6a_LO : Z := AddrAS.img_lo.
Definition ROD6a_HI : Z := AddrAS.sec_rodata_hi.
Definition rod6a_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6a_LO <= bv_unsigned x < ROD6a_HI -> mem x = None.
