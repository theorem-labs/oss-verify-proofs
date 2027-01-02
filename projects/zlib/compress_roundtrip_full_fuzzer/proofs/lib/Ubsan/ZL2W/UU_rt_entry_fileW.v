(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UU_rt_entry_fileW.v (       ,           ; NEW): the UBSan file walk's three loop-counter segments restated
   for the C's counters mod 2^64 (RtMProg r2,           s2), as           's plain U_rt_entry_file restates its
   F17p / F18l / F18e: total += NR is a uLong (the register holds wz (NR + TOT) at any TOT < 2^64), and k + 1 is an
   unsigned long (the slot index is ((k + 1) mod 2^64) mod nd, at any k < 2^64).  The rest of UU_rt_entry_file is
   used as it is; these three are its F17p / F18l / F18e with the plain update's statement change and proof change
   carried over.
            (          ,              group A2): PORTED to the v6 harness (UU_rt_entry_file v6,        ): the
   segments follow the v6 names (old F11p / F12l / F12e = v6 F17p / F18l / F18e, so lffu_f11pW / f12lW / f12eW are
   now lffu_f17pW / f18lW / f18eW, as the plain twin's lff_f17p / f18l / f18e), the v6 frame (1008 bytes; rt_run at
   sp+592, nd at sp+44, d[0] at sp+56).  The instructions of the three segments are the same as before. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_entry_file
  Core.ZL2W.UU_rt_cur Ubsan.ZL2W.UU_rt_alloc Core.ZL2W.UU_run_init Core.ZL2W.UU_inflate_call
  Ubsan.ZL2W.UU_deflate_step Ubsan.ZL2W.UU_stream_done Ubsan.ZL2W.UU_run_end Ubsan.ZL2W.UU_rt_entry_file.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a word register holds its value modulo 2^64 *)
Lemma lffu_wz_mod : forall x, wz (x mod 2 ^ 64) = wz x.
Proof. intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Zmod_mod. Qed.

(** Segment F17p, mod 2^64: the loop's read gave NR > 0 bytes: total += NR (uLong); on to deflate_step. *)
Definition lffu_f17pW_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF TOT NR Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    0 < NR < 2 ^ 63 ->
    0 <= TOT < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz BUF) (wz NR) (wz DFL) (wz DOUT) a5 a6 a7 (wz BUF) (wz (NR + TOT)) s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
                          F ((wz rtu_deflate_step_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz BUF) (wz TOT) s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
          F ((wz lffu_ret_rd)) fc None m (seg_rom psegs)).

Theorem lffu_f17pW_proof : lffu_f17pW_stmt.
Proof.
  unfold lffu_f17pW_stmt, lffu_ret_rd, lffu_ret_ds, rtu_deflate_step_entry. intros until DFL.
  intros SP0 SP1 CQ RDO RDF RNR RT.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 6 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment F18l, mod 2^64: deflate_step returned 0: k + 1 (unsigned long); on to
    read(FD0, BUF, d[((k + 1) mod 2^64) mod nd].in).  UBSan's checks (nd = 0, index >= 9, pointer wrap) are excluded
    by the premises; s4, s5, s7 are the loop's constants. *)
Definition lffu_f18lW_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 BUF K ND Q DIN : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 64 ->
    Q = bv_unsigned sp + 56 + 24 * (((K + 1) mod 2 ^ 64) mod ND) ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_rd) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) (wz (K + 1)) (wz 9) (wz Q) s9 s10 s11 t3 t4 t5 t6)
                          F ((wz lffu_read)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) (wz K) (wz 9) s8 s9 s10 s11 t3 t4 t5 t6)
          F ((wz lffu_ret_ds)) fc None m (seg_rom psegs)).

Theorem lffu_f18lW_proof : lffu_f18lW_stmt.
Proof.
  unfold lffu_f18lW_stmt, lffu_ret_ds, lffu_ret_rd, lffu_read. intros until DIN.
  intros SP0 SP1 CND RND RK EQ CQ RDI.
  pose proof (Z.mod_pos_bound (K + 1) (2 ^ 64) ltac:(lia)) as RW.
  set (W := (K + 1) mod 2 ^ 64) in *.
  assert (EW : wz (K + 1) = wz W) by (unfold W; symmetry; apply lffu_wz_mod).
  clearbody W.
  pose proof (Z.mod_pos_bound W ND ltac:(lia)) as RJ.
  zstep; try rewrite EW. zstep; try rewrite EW. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep; try rewrite EW. zstep; try rewrite EW. if_cases KB; unfold zx32 in KB; zify_cond KB; [exfalso; lia|].
  zstep; try rewrite EW. zstep; try rewrite EW.
  if_cases KC; unfold bv_ltu in KC; rewrite (U_inflate_call.ic_remu_zx32 W ND) in KC by lia; zify_cond KC; [exfalso; lia|].
  do 3 (zstep; try rewrite EW).
  zstep; try rewrite EW. if_cases KD; unfold bv_ltu in KD; rewrite (U_inflate_call.ic_remu_zx32 W ND) in KD by lia; rewrite (U_inflate_call.ic_times24 (W mod ND)) in KD by lia; unfold lfu_s5 in KD; zify_cond KD; [exfalso; lia|].
  rewrite (U_inflate_call.ic_remu_zx32 W ND) by lia.
  rewrite (U_inflate_call.ic_times24 (W mod ND)) by lia.
  zstep. rewrite <- EQ.
  do 4 zstep.
  apply evt_done. try rewrite EW. reflexivity.
Qed.

(** Segment F18e, mod 2^64: deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lffu_f18eW_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K G : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 2 ^ 64 ->
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (K + 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F ((wz rtu_run_end_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz K) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F ((wz lffu_ret_ds)) fc None m (seg_rom psegs)).

Theorem lffu_f18eW_proof : lffu_f18eW_stmt.
Proof.
  unfold lffu_f18eW_stmt, lffu_ret_ds, lffu_ret_re, rtu_run_end_entry. intros until G. intros SP0 SP1 RK RG RG2.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.
