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

Definition RA_HEAD : Z := 0x94938.
Definition RA_FILL_RA : Z := 0x94954.
Definition RA_SCAN : Z := 0x949b4.
Definition RA_MATCH : Z := 0x94bc0.
Definition RA_LIT : Z := 0x94d78.
Definition RA_FBA : Z := 0x94ea4.
Definition RA_FBA_RA : Z := 0x94f04.
Definition RA_BITA_RA : Z := 0x94f58.
Definition RA_MCA_RA : Z := 0x94fe4.
Definition RA_FBA_J : Z := 0x95084.
Definition RA_RET0 : Z := 0x952c8.
Definition RA_BRK : Z := 0x952d0.
Definition RA_FBC : Z := 0x952f4.
Definition RA_FBC_RA : Z := 0x953ac.
Definition RA_BITC_RA : Z := 0x95400.
Definition RA_MCC_RA : Z := 0x9547c.
Definition RA_FBC_J : Z := 0x95508.
Definition RA_SYMQ : Z := 0x95334.
Definition RA_FBD : Z := 0x9534c.
Definition RA_FBD_RA : Z := 0x95598.
Definition RA_BITD_RA : Z := 0x955ec.
Definition RA_MCD_RA : Z := 0x95668.
Definition RA_FBD_J : Z := 0x956f4.
Definition RA_RET1 : Z := 0x9571c.
Definition RA_EPI : Z := 0x95720.

Definition rleA_slots (L : dlay) (flush : Z) (j0 j120 : list byte) : list cell :=
  let s := dl_As L in
  (* the 256-byte frame's 19 slots; j0 / j120 (1.3.1's junk cells) are unused at 1.4 *)
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (s + 180));
   C8 (wz 4294967295); C8 (wz (s + 2504)); C8 (wz (s + 212)); C8 (wz (s + 5900)); C8 (wz (s + 160));
   C8 (wz (Z.shiftr (s + 172) 3 + SHB)); C8 (wz s); C8 (wz (s + 152)); C8 (wz (s + 172)); C8 (wz flush);
   C8 (wz SHB); C8 (wz (s + 5904)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 5888)); C8 (wz (Z.shiftr (s + 160) 3 + SHB))].

Definition FRMR (L : dlay) (flush : Z) (j0 j120 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleA_slots L flush j0 j120 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(** the registers at the loop head RA_HEAD *)
Definition rleRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 x18
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      (wz (s + 5888)) (wz (s + 5904)) (wz (Z.shiftr (s + 180) 3 + SHB)) x31.

(** after the head: s2 = (s + 96) >> 3 *)
Definition rleRB (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) : bvmap 5 word :=
  rleRA L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x31.

(** the loop's break (1.4 0x9517c), after fill_window: t4 not reloaded *)
Definition rleRT (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (s + 96) 3))
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      (wz (s + 5888)) x29 (wz (Z.shiftr (s + 180) 3 + SHB)) x31.
