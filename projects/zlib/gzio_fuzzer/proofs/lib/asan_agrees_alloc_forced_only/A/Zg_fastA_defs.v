(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_memcmp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 53 of its 60 lines of code are new or changed and 80 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_fastA_defs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0x95bf4.
Definition FA_FILL_RA : Z := 0x95c24.
Definition FA_HASH : Z := 0x95c78.
Definition FA_LMQ : Z := 0x95d9c.
Definition FA_MTEST : Z := 0x95dc8.
Definition FA_DIST : Z := 0x95de4.
Definition FA_INS : Z := 0x95fdc.
Definition FA_INSL : Z := 0x960a0.
Definition FA_NOINS : Z := 0x961b0.
Definition FA_INSX : Z := 0x96278.
Definition FA_LMC : Z := 0x962a0.
Definition FA_LM_RA : Z := 0x962a8.
Definition FA_LIT : Z := 0x962dc.
Definition FA_FBA : Z := 0x96418.
Definition FA_FBA_RA : Z := 0x96480.
Definition FA_BITA_RA : Z := 0x964d0.
Definition FA_MCA_RA : Z := 0x9655c.
Definition FA_FBA_J : Z := 0x965fc.
Definition FA_RET0 : Z := 0x9699c.
Definition FA_TAIL : Z := 0x969a4.
Definition FA_FBC_RA1 : Z := 0x96a2c.
Definition FA_FBC_RA2 : Z := 0x96ab4.
Definition FA_FBC_J : Z := 0x96abc.
Definition FA_MCC_RA : Z := 0x96b74.
Definition FA_SYMQ : Z := 0x96a38.
Definition FA_FBD_RA1 : Z := 0x96a94.
Definition FA_FBD_RA2 : Z := 0x96c80.
Definition FA_FBD_J : Z := 0x96c88.
Definition FA_MCD_RA : Z := 0x96d40.
Definition FA_RET1 : Z := 0x96df0.
Definition FA_EPI : Z := 0x96df4.

Definition fastA_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 128) 7 + 3)); C8 (wz 4294967295); C8 (wz 65535); C8 (wz (s + 2504)); C8 (wz (s + 192));
   C8 (wz (s + 5900)); C8 (wz (s + 180)); C8 (wz (s + 96)); C8 (wz (s + 152)); C8 (wz (s + 172));
   C8 (wz flush); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wz (s + 176)); C8 (wz (s + 112)); C8 (wz (s + 120));
   C8 (wz (s + 128)); C8 (wz (s + 80)); C8 (wz (s + 88)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5888));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 128) 3 + SHB)); C8 (wz (s + 160))].

Definition FRMF (L : dlay) (flush : Z) (j0 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  C8 j0 :: fastA_slots L flush ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition fastRA (L : dlay) (sp : Z) (gp tp : word) (x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 128)) (wz (sp + -320)) gp tp (wz (s + 80)) x6 (wz (s + 144)) x8 (wz (s + 152)) x10 x11 x12 x13 x14 x15 x16 (wz (s + 5888)) x18
      x19 x20 x9 (wz (s + 5900)) (wz (s + 96)) (wz (s + 180)) (wz (s + 172)) (wz s) (wz SHB) (wz (s + 140)) x29 (wz (s + 88)) x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH172r (L : dlay) : word := wz (Z.shiftr (dl_As L + 172) 3).
Definition SH160r (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3).
