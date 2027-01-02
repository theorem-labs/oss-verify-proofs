(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition HA_HEAD : Z := 0x93d00.
Definition HA_FILL_RA : Z := 0x93d18.
Definition HA_LIT : Z := 0x93d30.
Definition HA_FBA : Z := 0x93e60.
Definition HA_FBA_RA : Z := 0x93eb0.
Definition HA_BITA_RA : Z := 0x93f00.
Definition HA_MCA_RA : Z := 0x93f84.
Definition HA_FBA_J : Z := 0x9401c.
Definition HA_TAIL : Z := 0x9414c.
Definition HA_BRK : Z := 0x94154.
Definition HA_FBC : Z := 0x94178.
Definition HA_FBC_RA : Z := 0x94224.
Definition HA_BITC_RA : Z := 0x94270.
Definition HA_MCC_RA : Z := 0x942e8.
Definition HA_FBC_J : Z := 0x94374.
Definition HA_SYMQ : Z := 0x941b4.
Definition HA_FBD : Z := 0x941c8.
Definition HA_FBD_RA : Z := 0x94408.
Definition HA_BITD_RA : Z := 0x94454.
Definition HA_MCD_RA : Z := 0x944cc.
Definition HA_FBD_J : Z := 0x94558.
Definition HA_RET1 : Z := 0x94584.
Definition HA_EPI : Z := 0x94588.

Definition gshA (a : Z) : Z := Z.shiftr a 3 + SHB.

(** 1.4: the 22 set slots sit at sp+8 .. sp+176, sp+0 is never written (junk
    jsp0), and there is no s+172 cell between s+152 and s *)
Definition hufA_slots (L : dlay) (flush : Z) (jsp0 j128 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 jsp0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 212)); C8 (wz (s + 160)); C8 (wz (s + 5900)); C8 (wz (s + 180));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz (s + 152)); C8 (wz s);
   CB 8 j128; C8 (wz SHB); C8 (wz (Z.shiftr (s + 5888) 3 + SHB)); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (Z.shiftr (s + 5900) 3 + SHB));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 5904))].

Definition FRMH (L : dlay) (flush : Z) (jsp0 j128 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufA_slots L flush jsp0 j128 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** at the exits the tail's FLUSH_BLOCKs have also reused the slot at sp+176 *)
Definition hufA_slots2 (L : dlay) (flush : Z) (jsp0 j128 j176 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 jsp0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3));
   C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 212)); C8 (wz (s + 160)); C8 (wz (s + 5900)); C8 (wz (s + 180));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz (s + 152)); C8 (wz s);
   CB 8 j128; C8 (wz SHB); C8 (wz (Z.shiftr (s + 5888) 3 + SHB)); C8 (wz (Z.shiftr (s + 160) 3 + SHB)); C8 (wz (Z.shiftr (s + 5900) 3 + SHB));
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); CB 8 j176].

Definition FRMH2 (L : dlay) (flush : Z) (jsp0 j128 j176 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufA_slots2 L flush jsp0 j128 j176 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head HA_HEAD *)
Definition hufRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 (wz (s + 212)) (wz (Z.shiftr (s + 96) 3 + SHB)) x10 x11 x12 x13 x14 (wz (Z.shiftr (s + 180) 3 + SHB)) x16 x17
      (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 160)) (wz (s + 96)) (wz (s + 172)) (wz SHB) (wz (s + 152)) (wz (s + 5888)) (wz (s + 180))
      (wz (s + 5900)) (wz s) (wz (s + 5904)) x29 x30 x31.
