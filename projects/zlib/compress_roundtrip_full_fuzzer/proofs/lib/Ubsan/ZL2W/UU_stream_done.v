(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_stream_done — G-W unit (UBSan 1.3.1 image): stream_done(r, total) at        , 18 instructions, a
      leaf with no frame on its passing path (          ,           ).  As U_stream_done: it returns when inf_end
      is set, ds.total_in = is.total_out = total, is.total_in = ds.total_out and is.avail_in = 0; otherwise it calls
      abort.  UBSan adds the alignment check of [r] (a misaligned [r] traps with [unimp]).  No memory is touched. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_stream_done Core.ZL2W.UU_rt_cur.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rtu_stream_done_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R total inf_end dti dto iti ito iavail : Z),
    a0 = wz R -> a1 = wz total -> 0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 24) [C8 (wz dti)] -> ro_cells psegs m (R + 48) [C8 (wz dto)] ->
    ro_cells psegs m (R + 128) [C4 (wz iavail)] -> ro_cells psegs m (R + 136) [C8 (wz iti)] ->
    ro_cells psegs m (R + 160) [C8 (wz ito)] -> ro_cells psegs m (R + 256) [C4 (wz inf_end)] ->
    0 <= total < 2 ^ 64 -> 0 <= dti < 2 ^ 64 -> 0 <= dto < 2 ^ 64 -> 0 <= iti < 2 ^ 64 -> 0 <= ito < 2 ^ 64 ->
    0 <= inf_end < 2 ^ 31 -> 0 <= iavail < 2 ^ 31 ->
    inf_end <> 0 -> dti = total -> ito = total -> iti = dto -> iavail = 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' a1' a2' : word),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_stream_done_entry) fc None m (seg_rom psegs)).

Theorem rtu_stream_done_proof : rtu_stream_done_stmt.
Proof.
  unfold rtu_stream_done_stmt, rtu_stream_done_entry. intros until iavail.
  intros E0 E1 RS RH RA C24 C48 C128 C136 C160 C256 Rt R1 R2 R3 R4 R5 R6 K1 K2 K3 K4 K5 MI.
  subst a0 a1.
  zstep. zstep. if_cases KA; zify_cond KA; [rewrite UU_rt_cur.land7_mod8 in KA by lia; exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [rewrite U_stream_done.unsigned_sx32_small in KB by lia; exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. zstep. if_cases KF; zify_cond KF; [rewrite U_stream_done.unsigned_sx32_small in KF by lia; exfalso; lia|].
  zstep.
  apply evt_done. do 3 eexists. reflexivity.
Qed.
