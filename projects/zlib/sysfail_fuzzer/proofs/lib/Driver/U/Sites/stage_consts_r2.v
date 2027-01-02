(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
Open Scope Z_scope.

Definition P_STAGE_BYTES : Z := AddrUS.f_stage_bytes.
Definition STAGE_DEPTHP : Z := 96.           

 
Definition scr_cap (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.
