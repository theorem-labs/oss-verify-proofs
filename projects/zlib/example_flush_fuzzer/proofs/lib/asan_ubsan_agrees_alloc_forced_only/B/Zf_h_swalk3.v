(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/Lib/TacDiet2.v, lines 7-9, 12-15, 99-532, 632-635, 657-661, 693-763, 885-912, 1050-1151, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/Tac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA StoreFast Mem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_h_skit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Mid.
Variables (usp spa Fr C U UL : Z) (gp tp s11 : word).
Hypothesis F0 : 0x61c000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis C0 : 0 <= C < 2^64.
Hypothesis U0 : 0 <= U < 2^64.
Hypothesis UL0 : 0 <= UL < 2^32.

Notation TSY pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           (wz Fr) s3v (wz UL) (wz U) (wz (Fr + 32)) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

(* 0x851e0: li a0,-8; 14 sb (the stream's shadow bytes 4..17); the retired magic 0x45e0360e at Fr; beqz s2 (not
   taken: the fake frame); li a0,-11; 32 sb (the whole frame's shadow) *)
Lemma tsy_wE1a : forall (cs : list cell) (js2 : list byte) (h0 : word) (x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  cs = tsy_sh0 -> rw_cells bsegs m (shad Fr) cs -> rw_cells bsegs m (shad Fr + 24) [CB 8 js2] -> rw_cells bsegs m Fr [C8 h0] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = TSY (wz F_PC_E1B) x1 t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (TSY (wz F_PC_CL) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros -> SHF SHF2 HDR MI.
  unfold shad, SHB, tsy_sh0, F_PC_CL, F_PC_E1B in *. replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SHF2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (clear - F0 FH SPA; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  tsy_zhide.
  lstep.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  lstep. lstep. lstep.
  lstep. if_cases KF; zify_cond KF; try (exfalso; clear - KF F0 EUF; rewrite ?EUF in KF; lia).
  lstep.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [try (replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia); exact MU|]. split; [exact WM| assumption].
Qed.

(* 0x852b0: ld a0,248(s2) (the fake frame's flag pointer); sb zero,0(a0); j 0x8531c *)
Lemma tsy_wE1b : forall (fl : Z) (x : byte) (x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TSY (wz F_PC_E2) x1 t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (TSY (wz F_PC_E1B) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros FL0 FLP FLC MI. unfold F_PC_E1B, F_PC_E2.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  tsy_zhide.
  lstep. tsy_ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

(* 0x8531c: li a0,0; add sp,s0,-128; 12 ld; add sp,sp,128; ret *)
Lemma tsy_wE2 : forall (x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -96) (tsy_saved c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_stF cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s11 (wz 0) m ms)
    (TSY (wz F_PC_E2) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros FR MI. unfold tsy_saved, F_PC_E2 in *.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  tsy_zhide.
  lstep. lstep. do 12 lstep. lstep. lstep.
  apply evt_done. unfold ret_stF. do 16 eexists. reflexivity.
Qed.

End Mid.
