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

Definition RA_HEAD : Z := 0x8e898.
Definition RA_FILLC : Z := 0x8e8b0.
Definition RA_FILL_RA : Z := 0x8e8b8.
Definition RA_RUN : Z := 0x8e8d8.
Definition RA_RUN0 : Z := 0x8e8fc.
Definition RA_SGUARD : Z := 0x8e908.
Definition RA_SCAN : Z := 0x8e918.
Definition RA_TRIP : Z := 0x8e9c4.
Definition RA_MIS8 : Z := 0x8ed74.
Definition RA_MIS : Z := 0x8ed7c.
Definition RA_MTEST : Z := 0x8eb44.
Definition RA_DIST : Z := 0x8eb58.
Definition RA_LIT : Z := 0x8eda0.
Definition RA_FBA : Z := 0x8ef68.
Definition RA_FBA_RA : Z := 0x8efec.
Definition RA_FPA_RA : Z := 0x8f01c.
Definition RA_NEEDMORE : Z := 0x8f294.
Definition RA_TAIL : Z := 0x8f29c.
Definition RA_FBB : Z := 0x8f2c0.
Definition RA_FBB_RA : Z := 0x8f3b4.
Definition RA_FPB_RA : Z := 0x8f3e4.
Definition RA_FINB : Z := 0x8f410.
Definition RA_SYMQ : Z := 0x8f318.
Definition RA_FBC : Z := 0x8f334.
Definition RA_FBC_RA : Z := 0x8f48c.
Definition RA_FPC_RA : Z := 0x8f4bc.
Definition RA_FINC : Z := 0x8f4e8.
Definition RA_BDONE : Z := 0x8f4f0.
Definition RA_EPI : Z := 0x8f4f4.
Definition RA_TRAP : Z := 0x8f530.

Definition rleA_slots (L : dlay) (flush : Z) (v0 : word) : list cell :=
  let s := dl_As L in
  [C8 v0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz 4294967295);
   C8 (wz (s + 2504)); C8 (wnot (s + 2504)); C8 (wz (s + 152)); C8 (wz flush); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (s + 5904));
   C8 (wz (s + 212)); C8 (wnot (s + 212))].

Definition FRMR (L : dlay) (flush : Z) (v0 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleA_slots L flush v0 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition RX6 : word := wz (-1).
Definition RX7 (L : dlay) : word := wz (dl_As L + 5904).
Definition RX28 (L : dlay) : word := wz (Z.shiftr (dl_As L + 160) 3 + SHB).
Definition RX25 (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).

Definition rleRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB)
      (wz (s + 96)) (wz (Z.shiftr (s + 180) 3 + SHB)) (wz (s + 160)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 5888)) x25 x26
      (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.

