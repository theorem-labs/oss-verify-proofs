(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_ic_s1w — inflate_call's segment 1 (U_inflate_call.ic_s1_stmt) at every 64-bit step count
      (          ,           ).  ic_s1_stmt takes [0 <= IK < 2 ^ 64 - 1]; the C's ik is an unsigned long and ik++
      wraps, so the walk holds at [0 <= IK < 2 ^ 64] with the same post (the stored [wz (IK + 1)] is [wz 0] at
      IK = 2^64 - 1).  This is what inflate_call's contract needs once the model's count wraps as the C's does
      (RtLoop r2's istep).  Same instructions, same proof as U_inflate_call's s1. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.U_rt_piece
  Core.ZL2W.U_inflate_call.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ic_s1w_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 ->
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 432 <= 2 ^ 64 ->
    ro_cells psegs m R [C8 (wz PL)] ->
    ro_cells psegs m (R + 128) [C4 (wz AIN)] -> 0 <= AIN < 2 ^ 31 ->
    rw_cells psegs m (R + 144) [C8 x1; C4 x2] ->
    ro_cells psegs m (R + 240) [C8 (wz OB)] ->
    rw_cells psegs m (R + 248) [C8 (wz IK)] -> 0 <= IK < 2 ^ 64 ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> 1 <= NI <= 8 ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 248) [C8 (wz SOUT)] ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 256) [C4 (wz SFL)] ->
    0 <= SOUT < 2 ^ 64 -> 0 <= SFL < 2 ^ 31 ->
    (R + 320 <= PL \/ PL + 432 <= R) ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) -> (bv_unsigned sp <= PL \/ PL + 432 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem),
                 ms' = MS (mkR (wz U_inflate_call.ic_ret1) (wz (bv_unsigned sp - 64)) gp tp t0 t1 t2 (wz R) (wz MV)
                               (wz (R + 120)) (wz SFL) a2' a3' a4 a5 a6 a7 (wz AIN) (wz (PL + 24 * (IK mod NI))) s4 s5
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz U_inflate_call.ic_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 64) (U_inflate_call.ic_frame ra s0 s1 s2 s3 s4 s5 s6)
                 /\ stk psegs m' lo (bv_unsigned sp - 64)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz inflate_call_entry) fc None m (seg_rom psegs)).

Theorem ic_s1w_proof : ic_s1w_stmt.
Proof.
  unfold ic_s1w_stmt, inflate_call_entry, U_inflate_call.ic_ret1, U_inflate_call.ic_inflate, U_inflate_call.ic_frame.
  intros until SFL.
  intros ST LO HR0 HR1 HP0 HP1 CPL CAIN RAIN COUT COB CIK RIK CNI RNI CSO CSF RSO RSFL DJ D1 D2 MI.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 64%nat ST.
  do 22 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 IK NI) by lia. rewrite (U_inflate_call.ic_times24 (IK mod NI)) by lia.
  do 7 zstep.
  rewrite !U_run_init.ri_sx32_small by lia.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; eassumption.
Qed.
