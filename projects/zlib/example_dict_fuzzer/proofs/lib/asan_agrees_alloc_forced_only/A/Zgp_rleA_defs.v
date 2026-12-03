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

Definition RA_HEAD : Z := 0x8eb9c.
Definition RA_FILLC : Z := 0x8ebb0.
Definition RA_FILL_RA : Z := 0x8ebb8.
Definition RA_RUN : Z := 0x8ebe0.
Definition RA_RUN0 : Z := 0x8ec08.
Definition RA_SGUARD : Z := 0x8ec18.
Definition RA_SCAN : Z := 0x8ec28.
Definition RA_TRIP : Z := 0x8ecb8.
Definition RA_MIS8 : Z := 0x8efb0.
Definition RA_MIS : Z := 0x8efb8.
Definition RA_MTEST : Z := 0x8ee10.
Definition RA_DIST : Z := 0x8ee24.
Definition RA_LIT : Z := 0x8efdc.
Definition RA_FBA : Z := 0x8f108.
Definition RA_FBA_RA : Z := 0x8f168.
Definition RA_BITA_RA : Z := 0x8f1bc.
Definition RA_MCA_RA : Z := 0x8f248.
Definition RA_FBA_J : Z := 0x8f2e8.
Definition RA_RET0_J : Z := 0x8f334.
Definition RA_NEEDMORE : Z := 0x8f52c.
Definition RA_TAIL : Z := 0x8f534.
Definition RA_FBB : Z := 0x8f558.
Definition RA_FBB_RA : Z := 0x8f610.
Definition RA_BITB_RA : Z := 0x8f664.
Definition RA_MCB_RA : Z := 0x8f6e0.
Definition RA_FINB : Z := 0x8f76c.
Definition RA_SYMQ : Z := 0x8f598.
Definition RA_FBC : Z := 0x8f5b0.
Definition RA_FBC_RA : Z := 0x8f7fc.
Definition RA_BITC_RA : Z := 0x8f850.
Definition RA_MCC_RA : Z := 0x8f8cc.
Definition RA_FINC : Z := 0x8f958.
Definition RA_BDONE : Z := 0x8f980.
Definition RA_EPI : Z := 0x8f984.

Definition rleA_slots (L : dlay) (flush : Z) (v0 v120 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (s + 180)); C8 (wz 4294967295);
   C8 (wz (s + 2504)); C8 (wz (s + 212)); C8 (wz (s + 5900)); C8 (wz (s + 160)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz s); C8 (wz (s + 152));
   C8 (wz (s + 172)); C8 (wz flush); C8 (wz SHB); C8 (wz (s + 5904)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 5888)); C8 (wz (Z.shiftr (s + 160) 3 + SHB))].

Definition FRMR (L : dlay) (flush : Z) (v0 v120 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleA_slots L flush v0 v120 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition HV120A (L : dlay) : word := wz (Z.shiftr (dl_As L) 3 + SHB).

Definition RX18 (L : dlay) : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition RX29 (L : dlay) : word := wz (dl_As L + 5904).

Definition rleRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 3)
      (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s) (wz (s + 5888)) x29
      (wz (Z.shiftr (s + 180) 3 + SHB)) x31.

