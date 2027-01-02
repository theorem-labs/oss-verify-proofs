(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
Open Scope Z_scope.



Definition flag_fill_vmc (v : vmc) (P : list byte) : vmc :=
  if mv_nbits v =? 0 then set_bits (set_pc v (u8_pc v)) (u8_val v P) 8 else v.

 
Definition flag_take_vmc (w : vmc) : vmc := set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1).
