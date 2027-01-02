                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs Zg_defl_iface2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FA_HEAD : Z := 0x8ed8c.
Definition FA_FILL_RA : Z := 0x8edbc.
Definition FA_HASH : Z := 0x8ee10.
Definition FA_LMQ : Z := 0x8ef34.
Definition FA_MTEST : Z := 0x8ef60.
Definition FA_DIST : Z := 0x8ef7c.
Definition FA_INS : Z := 0x8f174.
Definition FA_INSL : Z := 0x8f238.
Definition FA_NOINS : Z := 0x8f348.
Definition FA_INSX : Z := 0x8f410.
Definition FA_LMC : Z := 0x8f438.
Definition FA_LM_RA : Z := 0x8f440.
Definition FA_LIT : Z := 0x8f474.
Definition FA_FBA : Z := 0x8f5b0.
Definition FA_FBA_RA : Z := 0x8f618.
Definition FA_BITA_RA : Z := 0x8f668.
Definition FA_MCA_RA : Z := 0x8f6f4.
Definition FA_FBA_J : Z := 0x8f794.
Definition FA_RET0 : Z := 0x8fb34.
Definition FA_TAIL : Z := 0x8fb3c.
Definition FA_FBC_RA1 : Z := 0x8fbc4.
Definition FA_FBC_RA2 : Z := 0x8fc4c.
Definition FA_FBC_J : Z := 0x8fc54.
Definition FA_MCC_RA : Z := 0x8fd0c.
Definition FA_SYMQ : Z := 0x8fbd0.
Definition FA_FBD_RA1 : Z := 0x8fc2c.
Definition FA_FBD_RA2 : Z := 0x8fe18.
Definition FA_FBD_J : Z := 0x8fe20.
Definition FA_MCD_RA : Z := 0x8fed8.
Definition FA_RET1 : Z := 0x8ff88.
Definition FA_EPI : Z := 0x8ff8c.

Definition fastA_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 128) 7 + 3)); C8 (wz 4294967295); C8 (wz 65535); C8 (wz (s + 2504)); C8 (wz (s + 192));
   C8 (wz (s + 5900)); C8 (wz (s + 180)); C8 (wz (s + 96)); C8 (wz (s + 152)); C8 (wz (s + 172));
   C8 (wz flush); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wz (s + 176)); C8 (wz (s + 112)); C8 (wz (s + 120));
   C8 (wz (s + 128)); C8 (wz (s + 80)); C8 (wz (s + 88)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5888));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 128) 3 + SHB)); C8 (wz (s + 160))].

Definition FRMF (L : dlay) (flush : Z) (jf : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 8 jf :: fastA_slots L flush ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(* 1.4: the loop registers are renamed: s = s10 (1.3.1 s9), s+180 = s8 (s5), s+96 = s7 (s8), s+172 = s9 (s10),
   s+152 = s1 (s7); s5 is free.  The parameter that filled s1 at 1.3.1 now fills s5 (same position in the list). *)
Definition fastRA (L : dlay) (sp : Z) (gp tp : word) (x6 x8 x21 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 128)) (wz (sp + -320)) gp tp (wz (s + 80)) x6 (wz (s + 144)) x8 (wz (s + 152)) x10 x11 x12 x13 x14 x15 x16 (wz (s + 5888)) x18
      x19 x20 x21 (wz (s + 5900)) (wz (s + 96)) (wz (s + 180)) (wz (s + 172)) (wz s) (wz SHB) (wz (s + 140)) x29 (wz (s + 88)) x31.

Definition SH96r (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SH172r (L : dlay) : word := wz (Z.shiftr (dl_As L + 172) 3).
Definition SH160r (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3).
