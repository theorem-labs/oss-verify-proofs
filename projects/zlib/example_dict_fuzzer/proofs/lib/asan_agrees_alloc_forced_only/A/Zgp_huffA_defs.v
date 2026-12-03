(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZGp_drep ZA_kit ZAp_env Zp_dimgA Zp_defl_iface Zp_slowA_defs Zgp_defl_iface2A Zgp_defl_iface3A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition HA_HEAD : Z := 0x8df64.
Definition HA_FILLC : Z := 0x8df74.
Definition HA_FILL_RA : Z := 0x8df7c.
Definition HA_LIT : Z := 0x8df94.
Definition HA_FBA : Z := 0x8e0c4.
Definition HA_FBA_RA : Z := 0x8e114.
Definition HA_BITA_RA : Z := 0x8e164.
Definition HA_MCA_RA : Z := 0x8e1e8.
Definition HA_FBA_J : Z := 0x8e280.
Definition HA_RET0_J : Z := 0x8e2d4.
Definition HA_FEXIT : Z := 0x8e3b0.
Definition HA_TAIL : Z := 0x8e3b8.
Definition HA_FBB : Z := 0x8e3dc.
Definition HA_FBB_RA : Z := 0x8e488.
Definition HA_BITB_RA : Z := 0x8e4d4.
Definition HA_MCB_RA : Z := 0x8e54c.
Definition HA_FINB : Z := 0x8e5d8.
Definition HA_SYMQ : Z := 0x8e418.
Definition HA_FBC : Z := 0x8e42c.
Definition HA_FBC_RA : Z := 0x8e66c.
Definition HA_BITC_RA : Z := 0x8e6b8.
Definition HA_MCC_RA : Z := 0x8e730.
Definition HA_FINC : Z := 0x8e7bc.
Definition HA_BDONE : Z := 0x8e7e8.
Definition HA_EPI : Z := 0x8e7ec.

Definition huffA_slots (L : dlay) (flush : Z) (v0 v128 v176 : word) : list cell :=
  let s := dl_As L in
  [C8 v0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 212)); C8 (wz (s + 160)); C8 (wz (s + 5900)); C8 (wz (s + 180));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz (s + 152)); C8 (wz s);
   C8 v128; C8 (wz SHB); C8 (wz (Z.shiftr (s + 5888) 3 + SHB)); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (Z.shiftr (s + 5900) 3 + SHB)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 v176].

Definition FRMH (L : dlay) (flush : Z) (v0 v128 v176 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  huffA_slots L flush v0 v128 v176 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition HV176L (L : dlay) : word := wz (dl_As L + 5904).
Definition HV176T (L : dlay) : word := wz (Z.shiftr (dl_As L) 3 + SHB).

Definition huffRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 (wz (s + 212)) (wz (Z.shiftr (s + 96) 3 + SHB)) x10 x11 x12 x13 x14 (wz (Z.shiftr (s + 180) 3 + SHB)) x16 x17 (wz (Z.shiftr (s + 172) 3 + SHB))
      (wz (s + 160)) (wz (s + 96)) (wz (s + 172)) (wz SHB) (wz (s + 152)) (wz (s + 5888)) (wz (s + 180)) (wz (s + 5900)) (wz s) (wz (s + 5904)) x29 x30 x31.

