(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Local Open Scope Z_scope.

Definition ROD6a_LO : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo.
Definition ROD6a_HI : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.sec_rodata_hi.
Definition rod6a_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6a_LO <= bv_unsigned x < ROD6a_HI -> mem x = None.
