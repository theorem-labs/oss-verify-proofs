(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* deflate_huff's entry 0x21490 is GzUW.UW_DA_Stmt's [Z_DEFLATE_HUFF] (statement file) *)
Definition UH_HEAD : Z := 0x21db4.
Definition UH_FILL_RA : Z := 0x21dc4.
Definition UH_LIT : Z := 0x21dcc.
Definition UH_FBA : Z := 0x21ec4.
Definition UH_FBA_RA : Z := 0x21f30.
Definition UH_FPA_RA : Z := 0x21f40.
Definition UH_AOUT : Z := 0x21f40.
Definition UH_TAIL : Z := 0x21f5c.
Definition UH_FBB : Z := 0x21f6c.
Definition UH_SYMC : Z := 0x21fb4.
Definition UH_FBC : Z := 0x21fbc.
Definition UH_FINB : Z := 0x22030.
Definition UH_FINC : Z := 0x2209c.
Definition UH_SET1 : Z := 0x220b4.
Definition UH_RET0 : Z := 0x21fac.
Definition UH_BRK : Z := 0x21fb4.
Definition UH_FBC_RA : Z := 0x22020.
Definition UH_FPC_RA : Z := 0x22030.
Definition UH_FBD_RA : Z := 0x2208c.
Definition UH_FPD_RA : Z := 0x2209c.
Definition UH_EPI : Z := 0x220b8.
Definition UH_TRAP : Z := 0x220dc.

(* the frame ([huffU_frame]) and the loop-head registers ([hufRU]) are in GzUW.UW_Hf_kit, over the caller's
   [sregs] as P.Z_slow_kit's shapes are *)
