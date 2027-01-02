(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Arr Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition A_UAR : Z := AddrAU.d___asan_option_detect_stack_use_after_return.

 
Definition stk_out (sp STK : Z) : list (Z * Z) :=
  [(sp - STK, STK); (shadow_of (sp - STK), Z.of_nat (nshz (sp - STK) STK))].

Section WithSegs.
Variable segs : list Segment.

 
Definition uar_on (m : word -> option byte) : Prop :=
  rw_cells segs m A_UAR [C4 (Z_to_bv 64 1)].

 
Definition stk_shz0 (m : word -> option byte) (sp STK : Z) : Prop :=
  shz0 segs m (sp - STK) STK.

End WithSegs.
