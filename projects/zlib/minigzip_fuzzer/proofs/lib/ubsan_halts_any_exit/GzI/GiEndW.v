(** * GzI.GiEndW — inflateEnd on gzio_fuzzer's plain image at the cell level, window or not (H1d D3p, plain;
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
             , 2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzI.GiEnd] walks inflateEnd for the light representation (inflate never ran, so no window).  Here the same
    walk is stated over only the cells inflateEnd reads and writes, so that any representation of the full state
    reads them out of its relation (H1d's D4 decides which one):
    - the z_stream's [state] / [zalloc] / [zfree] / [opaque] words at [S + 56 .. S + 88] ([gie_zcells]);
    - the state's [strm] and [mode] at [As] and its [window] at [As + 88] (zlib 1.4's layout; 72 at 1.3.1);
    and, inflateStateCheck passing (zalloc, zfree, state non-NULL, state->strm = strm, mode in HEAD .. SYNC):
    - [gie_to_freeW]: a window ([W <> 0]): to zfree(opaque, window), returning to 0x20cdc (submission 5's
      [P.Z_iend.iend_to_free], its window arm);
    - [gie_to_free0]: no window: to zfree(opaque, state), returning to 0x20cf4 (its NULL arm, [GiEnd.gi_end_to_free]);
    - [gie_to_free2]: from 0x20cdc to zfree(opaque, state), returning to 0x20cf4 ([P.Z_iend.iend_to_free2]);
    - [gie_tailW]: from 0x20cf4, strm->state := NULL and return Z_OK, the store exact ([GiEnd.gi_end_tail] forgets
      the private bytes; this keeps the other cells). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit GiReset2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** inflateEnd's return from its first zfree (the window), in gzio's link (= compress_fuzzer's, submission 5's
    [P.Z_iend.PC_IE_RET1]). *)
Definition PC_GIE_RET1 : Z := (symaddr (Symbols.Plain.s_inflateEnd + 0x6c)%Z).

(** The z_stream's words inflateEnd reads: state, zalloc (zcalloc), zfree (zcfree), opaque. *)
Definition gie_zcells (As : Z) (opq : word) : list cell := [C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq].

(** A window: inflateStateCheck passes, then zfree(opaque, window). *)
Lemma gie_to_freeW : forall (S As W mode : Z) (opq : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x5f000 <= lo ->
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
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x5f000 <= lo ->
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
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x5f000 <= lo ->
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
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x5f000 <= lo ->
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
