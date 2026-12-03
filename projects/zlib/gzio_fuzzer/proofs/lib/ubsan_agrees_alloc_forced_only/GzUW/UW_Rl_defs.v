(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_slow_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition UR_ENTRY : Z := 0x220e0.
Definition UR_HEAD : Z := 0x2216c.
Definition UR_FILL_RA : Z := 0x2217c.
Definition UR_NOFILL : Z := 0x221a0.
Definition UR_SCAN : Z := 0x221ac.
Definition UR_MATCH : Z := 0x222b8.
Definition UR_LIT : Z := 0x223e4.
Definition UR_FBA : Z := 0x224d8.
Definition UR_FBA_RA : Z := 0x22544.
Definition UR_FPA_RA : Z := 0x22554.
Definition UR_NEED : Z := 0x22570.
Definition UR_TAIL : Z := 0x22578.
Definition UR_FBB : Z := 0x22584.
Definition UR_FBC : Z := 0x225cc.
Definition UR_FBB_RA : Z := 0x22630.
Definition UR_FPB_RA : Z := 0x22640.
Definition UR_SYMC : Z := 0x225c4.
Definition UR_FBC_RA : Z := 0x2269c.
Definition UR_FPC_RA : Z := 0x226ac.
Definition UR_DONE : Z := 0x226c4.
Definition UR_EPI : Z := 0x226c8.
Definition UR_TRAP : Z := 0x22704.

(** the frame from sp-128: [fj] (never written), dyn_dtree's address and its complement, then s11 .. s0, ra *)
Definition rleU_frame (L : dlay) (fj : list byte) (r : sregs) : list cell :=
  let s := dl_As L in
  [CB 8 fj; C8 (wz (s + 2504)); C8 (wz (18446744073709551615 - (s + 2504)));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

(** the registers at the loop head 0x2187c *)
Definition rleRU (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
    : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz s) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz (-1)) (wz (s + 212)) (wz 259) (wz 3) (wz 1) (wz (s + 5888))
      (wz (18446744073709551615 - (s + 212))) (wz (-3)) (wz 250) x28 x29 x30 x31.
