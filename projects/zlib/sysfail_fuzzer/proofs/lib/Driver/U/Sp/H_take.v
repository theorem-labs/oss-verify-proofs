(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_u16.    
Import ListNotations.
Open Scope Z_scope.

Definition take_w (v : vmc) (payload : list byte) (cap : Z) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - pc1) else 0.

Definition take_vmc (v : vmc) (payload : list byte) (cap : Z) : vmc := set_pc v (u16_pc v payload + take_w v payload cap).
