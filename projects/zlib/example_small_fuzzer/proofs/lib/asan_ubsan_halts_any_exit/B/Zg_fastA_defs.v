                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0x8e7d8.
Definition FA_FILL_RA : Z := 0x8e830.
Definition FA_HASH : Z := 0x8e888.
Definition FA_LMQ : Z := 0x8ea50.
Definition FA_MTEST : Z := 0x8ea78.
Definition FA_DIST : Z := 0x8ea94.
Definition FA_T1B : Z := 0x8ec64.
Definition FA_INS : Z := 0x8ed44.
Definition FA_INSL : Z := 0x8edb4.
Definition FA_NOINS : Z := 0x8ef7c.
Definition FA_INSX : Z := 0x8f07c.
Definition FA_LMC : Z := 0x8f094.
Definition FA_LM_RA : Z := 0x8f0a4.
Definition FA_LIT : Z := 0x8f0d0.
Definition FA_FBA : Z := 0x8f2d0.
Definition FA_FBA_RA : Z := 0x8f36c.
Definition FA_FPA_RA : Z := 0x8f3a0.
Definition FA_RET0 : Z := 0x8f798.
Definition FA_TAIL : Z := 0x8f7a0.
Definition FA_FBC : Z := 0x8f7ec.
Definition FA_FBC_RA : Z := 0x8f8f8.
Definition FA_FPC_RA : Z := 0x8f92c.
Definition FA_SYMQ : Z := 0x8f854.
Definition FA_FBD : Z := 0x8f870.
Definition FA_FBD_RA : Z := 0x8f9cc.
Definition FA_FPD_RA : Z := 0x8fa00.
Definition FA_RET1 : Z := 0x8fa34.
Definition FA_EPI : Z := 0x8fa38.
Definition FA_TRAP : Z := 0x8fa9c.

Definition fastA_slots (L : dlay) (flush : Z) (j0 j32 j176 j192 : word) : list cell :=
  let s := dl_As L in
  [C8 j0; C8 (wz (Z.land (s + 144) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz 4294967295); C8 j32; C8 (wz (s + 80)); C8 (wz (s + 2504)); C8 (wz (s + 192));
   C8 (wnot (s + 2504)); C8 (wz (s + 152)); C8 (wz flush); C8 (wz (s + 112)); C8 (wz (s + 120)); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wnot (s + 212));
   C8 (wz (s + 176)); C8 (wz (Z.shiftr (s + 144) 3 + SHB)); C8 (wz (s + 144)); C8 (wz s); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 180)); C8 j176; C8 (wz (s + 96));
   C8 j192; C8 (wz (s + 5900)); C8 (wz (s + 5888))].

Definition FRMF (L : dlay) (flush : Z) (j0 j32 j176 j192 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  fastA_slots L flush j0 j32 j176 j192 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition fastRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 88)) (wz SHB)
      (wz (s + 112)) x21 (wz (s + 128)) x23 x24 (wz (s + 160)) (wz (s + 140)) (wz (s + 120)) x28 x29 x30 x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH172r (L : dlay) : word := wz (Z.shiftr (dl_As L + 172) 3).
Definition SH160r (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3).
Definition SH128r (L : dlay) : word := wz (Z.shiftr (dl_As L + 128) 3).
Definition SH140r (L : dlay) : word := wz (Z.shiftr (dl_As L + 140) 3).
Definition SH120r (L : dlay) : word := wz (Z.shiftr (dl_As L + 120) 3).
Definition SH112r (L : dlay) : word := wz (Z.shiftr (dl_As L + 112) 3).
Definition SH88r (L : dlay) : word := wz (Z.shiftr (dl_As L + 88) 3).
