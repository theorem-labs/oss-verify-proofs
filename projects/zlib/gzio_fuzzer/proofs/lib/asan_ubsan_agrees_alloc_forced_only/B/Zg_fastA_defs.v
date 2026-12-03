(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_memcmp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 57 of its 64 lines of code are new or changed and 80 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_defs.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0xa50f8.
Definition FA_FILL_RA : Z := 0xa5150.
Definition FA_HASH : Z := 0xa51a8.
Definition FA_LMQ : Z := 0xa5370.
Definition FA_MTEST : Z := 0xa5398.
Definition FA_DIST : Z := 0xa53b4.
Definition FA_T1B : Z := 0xa5584.
Definition FA_INS : Z := 0xa5664.
Definition FA_INSL : Z := 0xa56d4.
Definition FA_NOINS : Z := 0xa589c.
Definition FA_INSX : Z := 0xa599c.
Definition FA_LMC : Z := 0xa59b4.
Definition FA_LM_RA : Z := 0xa59c4.
Definition FA_LIT : Z := 0xa59f0.
Definition FA_FBA : Z := 0xa5bf0.
Definition FA_FBA_RA : Z := 0xa5c8c.
Definition FA_FPA_RA : Z := 0xa5cc0.
Definition FA_RET0 : Z := 0xa60b8.
Definition FA_TAIL : Z := 0xa60c0.
Definition FA_FBC : Z := 0xa610c.
Definition FA_FBC_RA : Z := 0xa6218.
Definition FA_FPC_RA : Z := 0xa624c.
Definition FA_SYMQ : Z := 0xa6174.
Definition FA_FBD : Z := 0xa6190.
Definition FA_FBD_RA : Z := 0xa62ec.
Definition FA_FPD_RA : Z := 0xa6320.
Definition FA_RET1 : Z := 0xa6354.
Definition FA_EPI : Z := 0xa6358.
Definition FA_TRAP : Z := 0xa63bc.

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
