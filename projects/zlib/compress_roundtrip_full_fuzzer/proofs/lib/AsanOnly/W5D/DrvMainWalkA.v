(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvMainWalkA — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

    The carried read walks of W5D/A/D_read at ANY file descriptor.  The CPS world's kernel model always handed out
    fd 3 (fds0's first free slot), so D_read's opened_walk / first_read_walk / eof_walk name [Z_to_bv 64 3].  In the
    implM world open's answer is any fd the decoder accepts (dec_open: 3 <= fd <= 4096), so the main walk needs the
    walks at a symbolic fd; the code only moves it (s4 := a0, a0 := s4). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma signed_fd : forall fd, 0 <= fd < 2^63 -> bv_signed (Z_to_bv 64 fd) = fd.
Proof.
  intros fd H. rewrite Z_to_bv_signed. apply bv_swrap_small. change (bv_half_modulus 64) with (2^63). lia.
Qed.

Lemma opened_walk_fd : forall (usp fd : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  3 <= fd <= 4096 -> mem_inv asegs m ->
  evt asegs (eq (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x54)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 65536) a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 fd) (Z_to_bv 64 65536) s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_malloc m))
    (MS (mkR (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 fd)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_OPEN) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF MI. unfold RET_OPEN.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EFs : bv_signed (Z_to_bv 64 fd) = fd) by (apply signed_fd; lia).
  assert (EFu : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma first_read_walk_fd : forall (usp p fd : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  0 < p < 2^64 -> 3 <= fd <= 4096 -> mem_inv asegs m ->
  evt asegs (eq (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 p)
                          (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 65536) a3 a4 a5 a6 a7 p1 (Z_to_bv 64 0)
                          (Z_to_bv 64 fd) (Z_to_bv 64 65536) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 p) s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_read m))
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x54)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 p)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 fd) (Z_to_bv 64 65536) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x54)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hp HF MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EP : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EFu : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  step. if_false.
  do 5 step. if_true.
  do 5 step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st, g_read_stage. reflexivity.
Qed.

Lemma eof_walk_fd : forall (usp fd : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  3 <= fd <= 4096 -> mem_inv asegs m ->
  evt asegs (eq (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 fd) a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 fd) s5 s6 (Z_to_bv 64 0) s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_close m))
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 fd) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EFu : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply unsigned_lit; lia).
  step. if_false.
  step. step. if_false.
  do 2 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.
