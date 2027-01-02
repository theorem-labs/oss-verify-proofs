(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZAp_env Zp_dimgA Zp_defl_iface Zp_slowA_defs Zgp_defl_iface2A Zgp_defl_iface3A.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition HA_HEAD : Z := 0x8df90.
Definition HA_FILLC : Z := 0x8dfa0.
Definition HA_FILL_RA : Z := 0x8dfa8.
Definition HA_LIT : Z := 0x8dfb8.
Definition HA_FBA : Z := 0x8e188.
Definition HA_FBA_RA : Z := 0x8e21c.
Definition HA_FPA_RA : Z := 0x8e24c.
Definition HA_FEXIT : Z := 0x8e36c.
Definition HA_TAIL : Z := 0x8e374.
Definition HA_FBB : Z := 0x8e394.
Definition HA_FBB_RA : Z := 0x8e490.
Definition HA_FPB_RA : Z := 0x8e4c0.
Definition HA_FINB : Z := 0x8e4ec.
Definition HA_SYMQ : Z := 0x8e3f8.
Definition HA_FBC : Z := 0x8e40c.
Definition HA_FBC_RA : Z := 0x8e568.
Definition HA_FPC_RA : Z := 0x8e598.
Definition HA_FINC : Z := 0x8e5c4.
Definition HA_BDONE : Z := 0x8e5cc.
Definition HA_EPI : Z := 0x8e5d0.
Definition HA_TRAP : Z := 0x8e60c.

Definition huffA_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 152)); C8 (wz (s + 212)); C8 (wnot (s + 212));
   C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (s + 160)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96))].

Definition FRMH (L : dlay) (flush : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  huffA_slots L flush ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition huffRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB)
      (wz (Z.shiftr (s + 5888) 3 + SHB)) (wz (Z.shiftr (s + 5900) 3 + SHB)) (wz (s + 5900)) (wz (s + 180)) (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 5888)) (wz (s + 5904)) x26
      (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.

