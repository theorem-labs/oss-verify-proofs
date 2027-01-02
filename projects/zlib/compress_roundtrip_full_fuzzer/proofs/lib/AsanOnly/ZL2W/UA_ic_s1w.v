(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_ic_s1w — DRAFT (g-residue,           ; for           's freeze): inflate_call's segment 1 on the
      round-trip ASan image (UA_inflate_call.ica_s1_stmt) at every 64-bit step count, the ASan twin of U_ic_s1w.
      ica_s1_stmt takes [0 <= IK < 2 ^ 64 - 1]; the C's ik is an unsigned long and ik++ wraps, so the walk holds at
      [0 <= IK < 2 ^ 64] with the same post (the stored [wz (IK + 1)] is [wz 0] at IK = 2^64 - 1).  The statement is
      ica_s1_stmt with that one bound changed; the proof is ica_s1_proof's script, unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Asan.ZL2W.UA_run_end Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanOnly.ZL2W.UA_run_init AsanOnly.ZL2W.UA_inflate_call.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_shz1 psegs | solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs
        | solve_load_base | solve_load_image ].

Definition ica_s1w_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> rta_shadow_dyn + 8 <= lo ->
    UA_run_end.rta_shadow_cells m ->
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 432 <= 2 ^ 64 ->
    ica_shP m lo R PL ->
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
    evt psegs (fun ms' => exists (jk : list byte) (a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz ica_ret1) (wz (bv_unsigned sp - 112)) gp tp t0 t1 t2 (wz R) (wz MV) (wz (R + 120))
                               (wz SFL) a2' a3' a4' a5 a6 a7 (wz (R + 240)) (wz (R + 128)) (wz (R + 152))
                               (wz (PL + 24 * (IK mod NI) + 248)) (wz SHB) (wz (shad (R + 240))) (wz (shad (R + 128)))
                               (wz AIN) (wz (shad (PL + 24 * (IK mod NI) + 248))) (wz (shad (R + 152)))
                               t3 t4 t5 t6)
                          F (wz ica_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 112) (ica_frame (CB 8 jk) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 112)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rta_inflate_call_entry) fc None m (seg_rom psegs)).

Theorem ica_s1w_proof : ica_s1w_stmt.
Proof.
  unfold ica_s1w_stmt, rta_inflate_call_entry, ica_ret1, ica_inflate, ica_frame. intros until SFL.
  intros ST LO LO2 SC HR0 HR1 HP0 HP1 SHP CPL CAIN RAIN R144 COB CIK RIK CNI RNI CSO CSF RSO RSFL DJ D1 D2 MI.
  unfold UA_run_end.rta_shadow_cells in SC. destruct SC as [G1 G2]. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LO2.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  destruct SHP as [SHR [PM [ZSP [SLP FAP]]]]. destruct SHR as [RM [ZSR [SLR FAR]]]. unfold ica_far in FAP, FAR.
  pose proof (CSO : fz psegs m _ _) as CSOO. pose proof (CSF : fz psegs m _ _) as CSFO.
  pose proof ZSR as ZSRO. pose proof ZSP as ZSPO. repeat rewrite ica_shad_shr in *.
  carve_frame 112%nat ST.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. rewrite (U_inflate_call.ic_remu_zx32 IK NI) by lia. rewrite (U_inflate_call.ic_times24 (IK mod NI)) by lia.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. s1tr R PL IK NI ZSRO ZSPO CSOO CSFO MU.
  s1walk. rewrite !U_run_init.ri_sx32_small by lia.
  replace (PL + 240 + 24 * (IK mod NI) + 8) with (PL + 24 * (IK mod NI) + 248) by lia.
  rewrite (Z.mod_small (PL + 24 * (IK mod NI) + 248) 18446744073709551616) by lia.
  apply evt_done. do 5 eexists. split; [|repeat (first [eassumption | exact MI | exact WM | split])].
  repeat rewrite ica_shad_shr. reflexivity.
Qed.
