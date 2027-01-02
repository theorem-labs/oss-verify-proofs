(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_run_end — G-W unit (UBSan 1.3.1 image): run_end(r, finished) at        , 27 instructions
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      (          ,           ).  The plain image's run_end (U_run_end) plus UBSan's alignment check of [r] (a
      misaligned [r] traps with [unimp]; segment 1's premise excludes it).  Callees: deflateEnd        ,
      inflateEnd        , free        ; abort        .  Segments as in U_run_end. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.UU_rt_cur.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rtu_run_end_ret1 : Z := (symaddr (Symbols.Ubsan.s_run_end + 0x28)%Z).   (* after jal deflateEnd *)
Definition rtu_run_end_ret2 : Z := (symaddr (Symbols.Ubsan.s_run_end + 0x40)%Z).   (* after jal inflateEnd *)
Definition rtu_run_end_ret3 : Z := (symaddr (Symbols.Ubsan.s_run_end + 0x4c)%Z).   (* after jal free (cbuf) *)
Definition rtu_deflateEnd : Z := (symaddr Symbols.Ubsan.s_deflateEnd).
Definition rtu_inflateEnd : Z := (symaddr Symbols.Ubsan.s_inflateEnd).

Definition rtu_run_end_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtu_run_end_ret1) (wz (bv_unsigned sp - 32)) gp tp t0 t1 t2 (wz R) a1 (wz (R + 8))
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_deflateEnd) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 32)
                 /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_run_end_entry) fc None m (seg_rom psegs)).

Definition rtu_run_end_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R dret : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    - 2 ^ 31 <= dret < 2 ^ 31 ->
    (dret = 0 \/ (bv_unsigned fin = 0 /\ dret = -3)) ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz rtu_run_end_ret2) sp gp tp t0 t1 t2 (wz R) fin (wz (R + 120))
                               a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_inflateEnd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin (wz dret) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_run_end_ret1) fc None m (seg_rom psegs)).

Definition rtu_run_end_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 cbuf : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 232) [C8 cbuf] ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz rtu_run_end_ret3) sp gp tp t0 t1 t2 (wz R) fin cbuf
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_run_end_ret2) fc None m (seg_rom psegs)).

Definition rtu_run_end_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 fin a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x obuf : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) [CB 8 jk; C8 s1x; C8 s0x; C8 rax] ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 240) [C8 obuf] ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 32)) gp tp t0 t1 t2 s0x s1x obuf
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 32))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) fin a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_run_end_ret3) fc None m (seg_rom psegs)).

Theorem rtu_run_end_s1_proof : rtu_run_end_s1_stmt.
Proof.
  unfold rtu_run_end_s1_stmt, rtu_run_end_entry, rtu_run_end_ret1, rtu_deflateEnd. intros until R.
  intros ST LO HR0 HR1 HRA MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 32%nat ST.
  do 6 zstep. zstep. if_cases KA; zify_cond KA; [rewrite UU_rt_cur.land7_mod8 in KA by lia; exfalso; lia|].
  zstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rtu_run_end_s2_proof : rtu_run_end_s2_stmt.
Proof.
  unfold rtu_run_end_s2_stmt, rtu_run_end_ret1, rtu_run_end_ret2, rtu_inflateEnd. intros until dret.
  intros HR0 HR1 HD K.
  destruct K as [K | [KF0 K]]; subst dret.
  - zstep. if_cases KF; zify_cond KF.
    + zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      zstep. zstep. apply evt_done. eexists. reflexivity.
    + zstep. zstep. if_cases KB; zify_cond KB.
      * exfalso. lia.
      * zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
        zstep. zstep. apply evt_done. eexists. reflexivity.
  - zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
    zstep. zstep. if_cases KB; zify_cond KB.
    + zstep. zstep. apply evt_done. eexists. reflexivity.
    + exfalso. lia.
Qed.

Theorem rtu_run_end_s3_proof : rtu_run_end_s3_stmt.
Proof.
  unfold rtu_run_end_s3_stmt, rtu_run_end_ret2, rtu_run_end_ret3, rtu_free. intros until R.
  intros HR0 HR1 CB MI.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Theorem rtu_run_end_s4_proof : rtu_run_end_s4_stmt.
Proof.
  unfold rtu_run_end_s4_stmt, rtu_run_end_ret3, rtu_free. intros until R.
  intros ST LO FR HR0 HR1 CO MI.
  zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 32).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
