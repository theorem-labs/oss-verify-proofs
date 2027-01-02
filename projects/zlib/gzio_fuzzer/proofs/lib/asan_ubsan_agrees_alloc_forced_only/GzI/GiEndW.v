(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 b0efd965987aeaf76ab749ececb92798 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiKit GiReset2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** inflateEnd's return from its first zfree (the window), in gzio's link (= compress_fuzzer's, the source's
    [PC_IE_RET1] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_iend.v)). *)
Definition PC_GIE_RET1 : Z := 0x22e44.

(** The z_stream's words inflateEnd reads: state, zalloc (zcalloc), zfree (zcfree), opaque. *)
Definition gie_zcells (As : Z) (opq : word) : list cell := [C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq].

(** A window: inflateStateCheck passes, then zfree(opaque, window). *)
Lemma gie_to_freeW : forall (S As W mode : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 56) (gie_zcells As opq) ->
  rw_cells psegs m As [C8 (wz S); C4 (wz mode)] -> rw_cells psegs m (As + 88) [C8 (wz W)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 96 <= lo -> 16180 <= mode <= 16211 -> 0 < W < 2^63 ->
  mem_inv psegs m ->
  evt psegs (gie_at_free S lo PC_GIE_RET1 W ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA GW SP0 S1 LO63 As0 As1 RM W0 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 4 zs.
  zs. br_false. do 4 zs.
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** No window: inflateStateCheck passes, then zfree(opaque, state). *)
Lemma gie_to_free0 : forall (S As mode : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 56) (gie_zcells As opq) ->
  rw_cells psegs m As [C8 (wz S); C4 (wz mode)] -> rw_cells psegs m (As + 88) [C8 (wz 0)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 96 <= lo -> 16180 <= mode <= 16211 ->
  mem_inv psegs m ->
  evt psegs (gie_at_free S lo PC_GIE_RET2 As ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA GW SP0 S1 LO63 As0 As1 RM MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 4 zs.
  zs. br_true. do 3 zs.
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Back from the window's zfree: zfree(opaque, state). *)
Lemma gie_to_free2 : forall (S As : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 56) (gie_zcells As opq) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 (wz As) a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz Z_ZCFREE) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GIE_RET1) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET1) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SP0 S1 LO63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET1. do 6 zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

(** Back from the state's zfree: strm->state := NULL, return Z_OK; only the stack and the state word change. *)
Lemma gie_tailW : forall (S As : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 56) (gie_zcells As opq) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp); (S + 56, S + 64)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ stk psegs m' lo (bv_unsigned sp)
               /\ rw_cells psegs m' (S + 56) (gie_zcells 0 opq))
    (MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SP0 S63 LO63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET2. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  split; [exact STK|].
  unfold gie_zcells, Z_ZCALLOC, Z_ZCFREE. exact ZQ.
Qed.
