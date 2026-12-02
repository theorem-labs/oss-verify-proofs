(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition PA_EPI : Z := 0x8dff4.
Definition PA_LV : Z := 0x8e128.
Definition PA_FL : Z := 0x8e19c.
Definition PA_FL_RA : Z := 0x8e1b0.
Definition PA_CLR : Z := 0x8e23c.
Definition PA_MSET_RA : Z := 0x8e2a8.
Definition PA_TBL : Z := 0x8e2d4.
Definition PA_STRAT : Z := 0x8e3ac.

(** configuration_table and the block functions it points to *)
Definition PA_CFG : Z := 0xc5dc0.
Definition PA_STORED : Z := 0x92338.
Definition PA_FAST : Z := 0x95aa8.
Definition PA_SLOW : Z := 0x9720c.

(** the frame at sp - 96 *)
Definition FRP (j0 : list byte) (s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the registers at the level test 0x8d3a8 (and at the flush 0x8d414, where s3 is the stream) *)
Definition parR (L : dlay) (sp : Z) (gp tp : word) (s10 s11 : word) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (s + 200)) (wz s) x10 (wz lv) (wz strat) x13 x14 x15 x16 x17
      (wz (s + 196)) x19 (wz SHB) (wz (Z.shiftr (s + 200) 3 + SHB)) (wz (Z.shiftr (s + 196) 3)) x23 x24 x25 s10 s11 x28 x29 x30 x31.

(** the registers at the epilogue 0x8d274: the code in a0 *)
Definition parE (sp : Z) (gp tp : word) (s10 s11 : word) (rc : Z)
    (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 x8 x9 (wz rc) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31.

(** configuration_table[l].func on gzio's ASan image *)
Definition cfuncA (l : Z) : Z := if l =? 0 then PA_STORED else if l <=? 3 then PA_FAST else PA_SLOW.
