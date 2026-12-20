(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/B/D_read.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_read () := "I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs<stderr_cellsI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:GOT_STDERRK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:STDERR_VARK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;FMT_too_bigC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9e_fprintfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics5Riscv7Prelude4sextC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliK4ELinuxProcessSemantics5Riscv5Instr5aluop07C4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C47Corelib4Init9Datatypes4negbC4ELinuxProcessSemantics5Riscv3Sem2w0C47Corelib4Init5Logic5proj2C46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftlC45stdpp9bitvector;definitions9bv_signedC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_done".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma opened_walk : forall (usp : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x849c0) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 65536) a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 3) (Z_to_bv 64 65536) s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_malloc m))
    (MS (mkR (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 3)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_OPEN) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI. unfold RET_OPEN.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma first_read_walk : forall (usp p : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < p < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 p)
                          (Z_to_bv 64 3) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 65536) a3 a4 a5 a6 a7 p1 (Z_to_bv 64 0)
                          (Z_to_bv 64 3) (Z_to_bv 64 65536) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 p) s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_read m))
    (MS (mkR (Z_to_bv 64 0x849c0) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 p)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 3) (Z_to_bv 64 65536) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x849c0) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hp MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EP : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  step. if_false.
  do 5 step. if_true.
  do 5 step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st, g_read_stage. reflexivity.
Qed.

Lemma read_err_walk : forall (usp : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  stderr_cells m -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84bd0) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_read_error) p1 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_fprintf m))
    (MS (mkR (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 (-1))
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84a54) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros [SC1 SC2] MI. unfold GOT_STDERR, STDERR_VAR in SC1, SC2.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  step. if_true.
  do 8 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma eof_walk : forall (usp : Z) (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a68) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 3) a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 3) s5 s6 (Z_to_bv 64 0) s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_close m))
    (MS (mkR (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7 p1 s3 (Z_to_bv 64 3) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84a54) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  step. if_false.
  step. step. if_false.
  do 2 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma read_ok_walk : forall (usp buf len n : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 p1 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < n < 2^63 -> 0 <= buf -> 0 <= len -> buf + len < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x849ec) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                          (Z_to_bv 64 (buf + len)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len)
                          s4 s5 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m))
    (MS (mkR (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) (Z_to_bv 64 n)
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 s5 (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x84a54) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hn Hb Hl Hbl MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EN : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  assert (ESN : bv_signed (Z_to_bv 64 n) = n) by (rewrite bv_signed_small; lia).
  step. if_false.
  step. step. if_true.
  do 4 step.
  apply evt_done. unfold entry_st.
  replace (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 buf) + bv_unsigned (Z_to_bv 64 len))) with (Z_to_bv 64 (buf + len))
    by (rewrite !unsigned_lit by lia; reflexivity).
  reflexivity.
Qed.

Lemma cont_walk : forall (usp buf len n cap : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < n -> 0 <= len -> len + n < cap -> cap < 2^40 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                          s4 s6 (Z_to_bv 64 (Z.min (cap - (len + n)) 65536)) a3 a4 a5 a6 a7 p1 (Z_to_bv 64 (len + n))
                          s4 (Z_to_bv 64 cap) s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_read m))
    (MS (mkR (Z_to_bv 64 0x849ec) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 (Z_to_bv 64 cap) s6 (Z_to_bv 64 n) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x849ec) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hn Hl Hc Hcap MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (E1 : bv_unsigned (Z_to_bv 64 (n + len)) = n + len) by (apply unsigned_lit; lia).
  assert (E2 : bv_unsigned (Z_to_bv 64 cap) = cap) by (apply unsigned_lit; lia).
  step. step. step. if_false.
  do 5 step. rewrite E1.
  assert (E3 : bv_unsigned (Z_to_bv 64 (cap + - (n + len))) = cap - (n + len)) by (apply unsigned_lit; lia).
  destruct (Z.ltb_spec (cap - (n + len)) 65536) as [LT|GE].
  - if_true. do 3 step.
    apply evt_done. unfold entry_st.
    replace (Z.min (cap - (len + n)) 65536) with (cap + - (n + len)) by lia. replace (len + n) with (n + len) by lia. reflexivity.
  - if_false. do 4 step.
    apply evt_done. unfold entry_st.
    replace (Z.min (cap - (len + n)) 65536) with 65536 by lia. replace (len + n) with (n + len) by lia. reflexivity.
Qed.

Lemma shiftr26_zero_iff' : forall a, 0 <= a -> Z.shiftr a 26 = 0 <-> a < 67108864.
Proof.
  intros a Ha. rewrite Z.shiftr_div_pow2 by lia. change (2^26) with 67108864. split; intros H.
  - destruct (Z.ltb_spec a 67108864); [assumption|]. pose proof (Z.div_le_mono 67108864 a 67108864 ltac:(lia) ltac:(lia)). rewrite Z.div_same in H1 by lia. lia.
  - apply Z.div_small. lia.
Qed.

Lemma grow_walk : forall (usp buf len n cap : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < n -> 0 <= len -> len + n = cap -> cap < 2^26 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a14) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                          (Z_to_bv 64 (2 * cap)) a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 cap)
                          s4 (Z_to_bv 64 (2 * cap)) s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m))
    (MS (mkR (Z_to_bv 64 0x849ec) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 (Z_to_bv 64 cap) s6 (Z_to_bv 64 n) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x849ec) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hn Hl Hc Hcap MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (E1 : bv_unsigned (Z_to_bv 64 (n + len)) = n + len) by (apply unsigned_lit; lia).
  assert (E2 : bv_unsigned (Z_to_bv 64 cap) = cap) by (apply unsigned_lit; lia).
  assert (E4 : Z.shiftr (n + len) 26 = 0) by (apply shiftr26_zero_iff'; lia).
  step. step. step. if_true.
  step. rewrite E1, E4. step. if_false.
  do 3 step.
  apply evt_done. unfold entry_st. rewrite ?E1.
  replace (Z.shiftl (n + len) 1) with (2 * cap) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  replace (n + len) with cap by lia. reflexivity.
Qed.

Lemma toobig_walk : forall (usp buf len n : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < n -> 0 <= len -> len + n = 67108864 -> stderr_cells m -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84bd0) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                          (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_too_big) (Z_to_bv 64 67108864) a3 a4 a5 a6 a7 p1
                          (Z_to_bv 64 67108864) s4 (Z_to_bv 64 67108864) s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6
                          F fc e_fprintf m))
    (MS (mkR (Z_to_bv 64 0x849ec) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 (Z_to_bv 64 67108864) s6 (Z_to_bv 64 n) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x849ec) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_D_read ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10Q10Q10Q10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g002YQ12g003ES1<Q13Q14O1O1S1=O1S1>Q1;O2Q11Q12Q18O1S1?O1S1@Q1;g003jS1AQ11Q12Q16O1O1S1BO1pB1000S1Cg004Lg004hS1DfJO2g005FQ1DfLO2g005bS1EQ10g006<S1FfMfLO2g006YS1GQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q19O1S1HO1O1O1O1O1O1O1S1IO1S1JO1O1O1O1O1O1O1O1O1O1O1O1S1KO3g0077f3O1g008Sg008nS1Lg00:FS1Mf4g00;]S1Ng00=7S1Og00=WS1Pg00>nS1Qg00@ES1RQ1:g00@kS1SO2O1g00BES1TQ1PO1O3S1UO4Q1LQ1Mf4Q1SQ1OQ1PQ1QQ1RQ1:g00BeO2S1VO1S1WQ1TQ1PO1O3S1XO4g00DBS1YQ1Mf5O2g00EXS1ZQ1MQ1Eg00FkS1[g00H2S1\Q1RQ1:Q1GQ13Q13Q13Q13Q1<Q13Q1<Q1<Q1<Q1<Q13Q1<Q13Q13Q1<Q17O1O1O1O1O1S1]O1S1^O1O1S1_O1O1S1`O1O1O1O1O1O1O2S1aQ1RQ1:g00ILS1bfSQ1GQ13Q13Q13Q13Q1=O1S1cO1S1dO1O1O1S1eO2O2S1ffOQ1RQ1:g00IiO2S1gfNfMfLQ1RQ1:Q1GQ13Q14O1O1O2S1hQ1RQ1:fRO2S1iQ1VQ1RQ1:g00K=O2S1jQ1RQ1:Q1KO2S1kfHfGfFfEfDfCQ1kfBQ1kfAQ1if@f?f>f=f<f;f:f9f8f7g00LZS1lf6OSO2g00N5S1mg00OIS1nQ1RQ1:Q1GQ13Q13Q1<Q1<Q13Q1<Q1<Q1<Q1<Q13Q1]O1O1O1O1O1S1oO1O1O1O1O1O1O2S1pQ1ffOQ1gfNfMfLQ1hQ1ifKfJfIfHfGfFfEfDfCQ1RQ1:fQO2fBQ1kfAQ1RQ1:fPO2f@f?f>f=f<f;f:f9OOf8Q1pf7g00P]S1qQ1;O1S1rf6g00Q?S1sQ1MO1O7O3pB1000f0Q1LQ1Mf6Q1NQ1UO4Q1LQ1Mf7Q1SQ1XO4Q1YQ1Mf8O2g00R]Q1Tg00T8S1tO1f9O2g00ULQ1TQ1tO1f9f9O3g00VbQ1Mf:O2g00X=Q1Mf:f:O3Q10Q10Q1Og00YSS1ug00Z?g00ZkQ10g00[TQ10g00\=Q10g00\^S1vQ14O1O2g00]<S1wQ10g00]eS1xg00^DS1yO1O2O3Q1wQ10Q1yO2O3g00^cO2Q1TQ1uO1O3g00_OS1zQ1uO1g00_oQ10g00`MQ10f2O2f1g00`kQ10O1O4g00aIQ10O1g00agg00bKS1{Q10O1g00c6S1|g00cUS1}Q1}g00d5S1~g00dUS20Q1{Q10O1Q1|Q1}Q1}Q1~g00e9S21Q10g00edS22Q10g00fGS23Q10Q13Q14O1O2S24Q23Q10Q14O2S25O3g00fjS26g00gQQ10Q1KO2S27O4g00h4S28O7Q1qQ1}O1Q20Q1{Q10O1Q1|Q1}Q1}Q1~Q21Q10Q22Q10Q25Q24O3Q26Q27O4Q28O7O8g00hTQ1{Q10O1Q1~O2g00i6f0f2g00ihS29g00jBS2:g00jbS2;O2S2<Q1EQ2:g00kBf0f2O2Q2;O3dg00knQ10Q1Df1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124Q10Q10Q1EQ10Q1Ff1f0O2Q1KO3Q1EQ10Q1Ff1f2O2Q1KO3pB1000pB1123pB1124f0fWfVf9O3i257__arithpB2125Q1EQ10Q1FfUfVO2Q1KO3g00lMS2=Q1;g00lkQ1RQ1:fVO2S2>Q1RQ1:fWO2S2?O2Q1;Q1EQ1;f0Q1RQ1:Q1FfWfXO2S2@O2S2AO3i261bpB0126S2BQ2=Q1;Q1RQ1:Q1FfVg00nGS2CQ1:Q2?O2S2DO2O2S2EQ2BQ2=Q1;Q1RQ1:Q1FfVfWO2O2S2FQ2BQ29Q1;Q2FO2Q2Eg00o1S2GfWfVO2O6Q1RQ1:Q1FQ2CQ1:Q2>O2Q2DO2O2g010WS2HfVQ2DO2O6g012;S2Ig012cS2JQ2>Q2?O3S2Kg013OQ2>Q2?O2O6Q1EQ1;Q2KQ2FQ1;eO3g014mS2LQ1MQ1EQ1[Q1\Q1aQ1RQ1:Q1bfZQ1eO2O2S2MfVQ1gfUfTfSQ1hQ1RQ1:fYO2S2NQ1VQ1jQ1kfOfNfMfLfKfJQ1kfIQ1kfHQ2NfGfFfEfDfCfBfAf@f?f>Q1lf=OSO2S2OQ1nQ1pQ2MfVQ1gfUfTfSQ1hQ2NfRfQfPfOfNfMfLfKfJQ1RQ1:fXO2S2PfIQ1kfHQ2?fGfFfEfDfCfBfAf@OOf?Q1pf>Q1rf=Q1sQ1MO1g016LS2QQ1?Q1GQ1<Q1<Q13Q13Q1<Q1<Q13Q1<Q1<Q13Q13Q1<Q13Q13Q13Q1<Q1<Q1<Q13Q1<Q1<Q1<Q15O1S2RO1S2SO1O1O1O1O1S2TO1O1O1O1O1O1O1O1S2UO1O1O1O1O1O1O1O1S2Vg016oS2WQ1?Q2VO2O3S2Xg017bQ2JQ2QQ1>Q1GQ2SO1S2YQ2WQ1>Q1GQ2UO1O2O3Q2QQ1>Q1GQ1<Q1<Q1=O1S2ZO1S2[O1S2\Q2WQ1>Q1GQ2TO1O2O3Q2QQ1>Q2YQ2WQ1>Q2YO2O3O4S2]Q1GQ15O1S2^Q1mg018NS2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;g019;Q1;O1S2`g019hS2aQ1;f@O2Q2`O4Q2aQ1;fMO2S2bQ2`O4S2cQ2aQ1;fSO2S2dQ2_Q1;Q2`Q2aQ1;Q2?O2Q2`O4O4S2eQ2aQ1;fVO2S2fQ2_Q1;Q2_Q1;Q2`Q2aQ1;Q2AO2Q2`O4Q2aQ1;fQO2S2gQ2_Q1;Q2`Q2aQ1;fDO2Q2`O4S2hO4O4Q2aQ1;Q1pO2S2iQ2_Q1;Q2_Q1;Q2_Q1;Q2`Q2aQ1;fKO2Q2`O4S2jQ2aQ1;Q2NO2S2kQ2_Q1;Q2`Q2aQ1;fFO2Q2`O4S2lO4Q2aQ1;fUO2S2mQ2_Q1;Q2_Q1;Q2`Q2aQ1;Q1kO2S2nQ2`O4S2oQ2aQ1;fOO2S2pQ2_Q1;Q2`Q2aQ1;fBO2Q2`O4S2qO4O4S2rO4Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2aQ1;fLO2Q2`O4S2sQ2aQ1;Q1hO2S2tQ2_Q1;Q2`Q2aQ1;fGO2Q2`O4S2uO4Q2aQ1;Q1gO2S2vQ2_Q1;Q2_Q1;Q2`Q2aQ1;fIO2Q2`O4S2wQ2aQ1;fPO2S2xQ2_Q1;Q2`Q2aQ1;fCO2Q2`O4S2yO4O4Q2aQ1;Q2MO2Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2aQ1;fJO2Q2`O4S2zQ2aQ1;fRO2S2{Q2_Q1;Q2`Q2aQ1;fEO2Q2`O4S2|O4Q2aQ1;fTO2S2}Q2_Q1;Q2_Q1;Q2`Q2aQ1;fHO2Q2`O4S2~Q2aQ1;fNO2S30Q2_Q1;Q2`Q2aQ1;fAO2Q2`O4S31O4O4O4S32O4f?Q1RQ1:Q1GQ13Q13Q13Q13Q1<Q1oO1S33O1S34O1O1O1O1O2S35f>Q1rf=Q1sQ1MO1O7Q29Q1AQ1@O1S36Q2aQ1@Q2XO2S37O2Q1EQ36g01:JS38Q1MQ1pO2Q37O3dQ29Q2:g01;LS39O2S3:Q1EQ2:g01;lS3;Q2XO1Q39O3dQ29Q1Ag01<lS3<g01=LS3=Q10O2S3>O1S3?Q2aQ3>g01>8S3@Q3=Q10Q2]Q2^O4O2S3AO2Q1EQ3?g01>XS3BQ2XO1Q3AO3dg01?IS3CQ1;Q1;g01@eS3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q31Q30Q2`O4S3EQ2}Q2_Q1;Q2`Q2aQ1;Q2PO2Q2`O4O4S3FQ2aQ1;fWO2S3GQ2_Q1;Q2_Q1;Q2`Q2aQ1;f0O2S3HQ2`O4S3IQ2{Q2|O4O4Q2iQ2_Q1;Q2_Q1;Q2sQ2aQ1;Q1RQ1:fZO2S3JO2S3KQ2uO4Q2fQ2_Q1;Q2oQ2xQ2yO4O4S3LO4Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2bQ2`O4S3MQ2tQ2~O4Q2vQ2_Q1;Q2zQ2gQ2hO4O4Q2aQ1;Q1RQ1:Q1bf[Q1eO2O2S3NO2Q2_Q1;Q2_Q1;Q2jQ2dQ2lO4Q2mQ2_Q1;Q2wQ2pQ2qO4O4O4S3OO4f@Q35f?Q1rf>Q1sQ1MO1O7O2i271tpB0127Q2IQ2JQ2?Q2PO3Q2Af0O5Q2=Q10Q1KQ10Q1ZQ1MQ1EQ1[Q1\Q1aQ3NfWQ1gfVfUfTQ1hQ3JQ1VQ1jQ1kfPfOfNfMfLfKQ1kfJQ1kfIQ3JfHfGfFfEfDfCfBfAf@f?Q1lf>OSO2Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q3FQ3GQ2_Q1;Q2_Q1;Q2`Q2aQ1;Q1RQ1:f0O2O2Q2`O4Q2{Q2|O4O4Q2iQ3LO4Q1rQ3OO4f@Q35f?Q1rf>Q1sQ1MO1O7O3i281zpB0128Q2LQ1MQ2OQ2_Q1;Q2_Q1;Q2_Q1;Q2eQ2fQ2_Q1;Q2oQ2gQ2hO4S3PO4Q2iQ2rO4Q1rQ32O4f?Q35f>Q1rf=Q1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q1<Q13Q13Q1<Q1<Q1<Q13Q1<Q13Q13Q13Q2RO1O1S3QO1O1O1O1O1O1S3RO1O1O1O1O1O1O1O1S3SQ2WQ1?Q3SO2O3S3Tg01AmS3UQ2JQ2QQ1>Q2\Q2WQ1>Q1GQ3RO1O2O3Q2QQ1>Q1GQ2RO1S3VQ2WQ1>Q3VO2O3Q2QQ12Q13Q13Q1<Q14O1O1S3WO1S3XO1S3YQ1DQ2WQ3YQ1DO2O3S3ZO4S3[Q2^Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2cQ2dQ2_Q1;Q2`Q2kQ2`O4O4Q2fQ3PO4Q2iQ2rO4Q1rQ32O4S3\f?Q1RQ1:Q1GQ13Q13Q1<Q34O1O1O1O1S3]O2S3^f>Q1rf=Q1sQ1MO1O7Q29Q36Q2aQ1@Q3TO2S3_O2Q1EQ36Q38Q1MQ35O2Q3_O3dQ3:Q1EQ2:Q3;Q3TO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q3[Q2^O4O2S3`O2Q1EQ3?Q3BQ3TO1Q3`O3dQ3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q3EQ2}Q3IO4Q3GQ2_Q1;Q2oQ2{Q2|O4S3aO4Q2iQ3LO4Q1rQ3OO4f@Q3^f?Q1rf>Q1sQ1MO1O7O2pB0127Q2IQ2JQ2Ng01BYS3bQ3YQ1:Q3ZO3S3cO3S3dQ2Ng01CDS3eQ1;Q3dQ1RQ1:Q1FfYQ1DO2S3fO2S3gQ2NQ3eQ1;Q3dQ1RQ1:Q1FQ2CQ1:Q2NO2Q1DO2O2Q3gg01CbS3hQ2NQ3YQ3ZO3Q2HfYQ1DO2O6g01EAQ10Q1;Q1RQ1:O1Q3ffYg01E^fYO1O6O6O5Q2LQ1MQ2OQ3\f?Q3^f>Q1rf=Q1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q13Q1<Q1<Q13Q13Q1<Q1<Q13Q13Q13Q13Q1<Q1<Q13Q13Q1<Q1<Q1cO1S3iO1O1O1O1O1S3jO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3kQ2WQ1?Q3kO2O3S3lg01F?S3mg01FkQ2QQ1>Q2YQ2WQ1>Q1GQ3jO1O2O3Q2QQ1>Q1GQ3iO1S3nQ2WQ1>Q3nO2O3Q2QQ12Q1<Q3WO1S3oO1S3pQ1GQ3XO1S3qQ2WQ3pQ3qO2O3S3rO4S3sQ2^Q1mQ3\f?Q2:Q1;g01G]S3tQ1:Q1kQ1kO3S3uQ1RQ1:Q1GQ13Q13Q13Q13Q13Q13Q13Q13Q13Q1^O1O1O1O1O1S3vO1S3wO1O1O1O1S3xO2S3yQ1RQ1:Q1GQ13Q13Q13Q1<Q33O1O1O1O1O1S3zO2S3{n0100000020000S3|f>Q1rf=Q1sQ1MO1O7Q29Q36Q2aQ1@Q3lO2S3}O2Q1EQ36Q38Q1MQ3^O2Q3}O3dQ3:Q1EQ2:Q3;Q3lO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q3sQ2^O4O2S3~O2Q1EQ3?Q3BQ3lO1Q3~O3dg01HJS40Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q3EQ2}Q2_Q1;Q2`Q3KQ2`O4O4Q3GQ3aO4Q2iQ3LO4Q1rQ3OO4f@f0f?Q1rf>Q1sQ1MO1O7O2i291ypB0129Q2:Q1;Q3ug01IfS41Q1:Q3^Q3bQ3pQ1:Q3rO3O3Q41Q1:Q3^Q1RQ1:Q2^O2S42O3n0100000020101Q3|g01JKS43Q3uQ3]Q3xQ3zQ2^Q3pQ3rQ29Q10Q3xO2Q29Q10Q3zO2O9O4g01KkS44Q2:Q3uQ2;Q29Q10Q1KO2Q1EQ10Q1KQ2CQ1:Q1kO2S45O3S46dQ46g01LGS47Q10Q1KQ10Q1EQ2:g01LcS48f0f0O2Q2;O3pB0128Q2<Q45f0O6i2:1HpB212:Q1EQ2:Q48Q45Q45O2Q2;O3eQ1EQ2:Q3uQ2;O3eO4Q1EQ2:Q2;Q3uO3Q47Q2:Q2;Q2:Q1ZQ1MQ1EQ1[Q1\Q1aQ1RQ1:Q1bf\Q1eO2O2S49fXQ1gfWfVfUQ1hQ1RQ1:f[O2S4:Q1VQ1jQ1kfQfPfOfNfMfLQ1kfKQ1kfJQ4:fIfHfGfFfEfDfCfBfAf@Q1lf?OSO2S4;Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2qQ2pQ2`O4Q2mQ2_Q1;Q2`Q2aQ1;Q4:O2S4<Q2`O4O4Q2aQ1;fXO2S4=Q2_Q1;Q2oQ2dQ2lO4S4>O4Q2iQ2_Q1;Q2_Q1;Q3MQ4<Q2~O4Q3GQ3PO4O4S4?Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q30Q2`O4S4@Q2tQ2wO4Q2vQ2_Q1;Q2jQ2{Q2|O4O4S4AQ2aQ1;Q49O2S4BQ2_Q1;Q2_Q1;Q2sQ2}Q2uO4Q2fQ2_Q1;Q2zQ2xQ2yO4S4CO4O4O4S4DfAQ2:Q1;f0Q3yQ3{n0100000020000f@Q1rf?Q1sQ1MO1O7O3pB0126Q2=Q1;g01M@Q1kQ2CQ12Q3WO1S4EQ2QQ4EQ1GQ13Q3oO1S4FO1S4GQ2WQ4EQ4GO2O3S4HO2O2Q1;Q1EQ1;f0Q1RQ1:Q1GQ14O1O2S4IO3pB0126Q29Q1;Q4IO2Q2Ig01N]S4JQ1kg01OIQ4EQ1:Q4HO3O3S4Kg01P4Q1kQ4HO2O6Q1EQ1;Q4KQ4IQ1;eO3Q2LQ1MQ4;Q4DfAQ3yf@Q1rf?Q1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q1<Q13Q13Q13Q1<Q13Q1<Q13Q1<Q13Q1<Q1<Q1<Q13Q13Q1<Q4FO1O1O1O1O1S4LO1O1O1O1O1O1O1O1S4MO1O1O1O1O1O1O1O1S4NQ2WQ1?Q4NO2O3S4Og01QSQ4JQ2QQ1>Q1GQ1cO1S4PQ2WQ1>Q1GQ4MO1O2O3Q2QQ1>Q2YQ2WQ1>Q1GQ4LO1O2O3Q4HO4S4QQ2^Q1mQ2_Q1;Q4?Q1rQ2_Q1;Q4AQ4BQ2_Q1;Q2_Q1;Q2sQ2aQ1;Q4IO2S4RQ2uO4Q2fQ4CO4O4O4S4SfAQ1RQ1:Q1GQ13Q13Q1<Q3wO1O1O1O1S4TO2S4Uf@Q1rf?Q1sQ1MO1O7Q29Q36Q2aQ1@Q4OO2S4VO2Q1EQ36Q38Q1MQ3yO2Q4VO3dQ3:Q1EQ2:Q3;Q4OO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q4QQ2^O4O2S4WO2Q1EQ3?Q3BQ4OO1Q4WO3dQ3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2yQ2xQ2`O4Q2fQ2_Q1;Q2`Q2aQ1;Q1RQ1:f\O2O2S4XQ2`O4O4Q2aQ1;fYO2S4YQ2_Q1;Q2oQ2}Q2uO4S4ZO4Q2iQ2_Q1;Q2_Q1;Q4@Q4XQ2wO4Q4=Q3aO4O4S4[Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2pQ2`O4S4\Q2tQ2zO4Q2vQ2_Q1;Q2sQ2dQ2lO4O4S4]Q2aQ1;Q1RQ1:Q1bf]Q1eO2O2O2S4^Q2_Q1;Q2_Q1;Q3MQ3HQ2~O4Q3GQ2_Q1;Q2jQ2gQ2hO4S4_O4O4O4fBQ4UfAQ1rf@Q1sQ1MO1O7O2pB0127Q4KQ4If0O5Q2LQ1MQ4;Q4SfAQ4Uf@Q1rf?Q1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q13Q1<Q1<Q13Q13Q13Q13Q1<Q1<Q13Q13Q13Q1<Q13Q1<Q13Q13Q13Q13Q13Q4FO1O1O1O1S4`O1O1O1O1O1S4aO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4bQ2WQ1?Q4bO2O3S4cQ3mg01R?Q2QQ1>Q4PQ2WQ1>Q1GQ4aO1O2O3Q2QQ1>Q1DQ2WQ1>Q1GQ4`O1O2O3Q2QQ3pQ1GQ13Q13Q13Q13Q1<Q3oO1O1O1O1O1O1S4dQ2WQ3pQ4dO2O3S4eO4S4fQ2^Q1mQ4SfAQ2:Q1;g01S1S4gQ3tQ1:Q4IQ1RQ1:Q1DO2S4hO3O1S4iQ1RQ1:Q1GQ13Q13Q1<Q13Q1<Q1<Q13Q1_O1O1O1S4jO1O1O1O1O1S4kO2S4lQ1RQ1:Q1GQ13Q13Q13Q1<Q3vO1O1O1O1O1S4mO2S4nn0100000020000S4of@Q1rf?Q1sQ1MO1O7Q29Q36Q2aQ1@Q4cO2S4pO2Q1EQ36Q38Q1MQ4UO2Q4pO3dQ3:Q1EQ2:Q3;Q4cO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q4fQ2^O4O2S4qO2Q1EQ3?Q3BQ4cO1Q4qO3dQ40Q1;Q3DQ1[Q1mQ2_Q1;Q4[Q1rQ2_Q1;Q4]Q4^Q2_Q1;Q2_Q1;Q3MQ4RQ2~O4Q3GQ4_O4O4O4fBf0fAQ1rf@Q1sQ1MO1O7O2pB0129Q2:Q1;Q4gQ3tQ1:Q4Ig01SOO3O1Q41Q1:Q4UQ3bQ3pQ1:Q4eO3O3Q41Q1:Q4UQ42O3n0100000020101Q4oQ43Q4iQ4TQ4kQ4mQ2^Q3pQ4eQ29Q10Q4kO2Q29Q10Q4mO2O9O4Q44Q2:Q4iQ2;Q29Q10Q1GQ14O1O2Q1EQ10Q1GQ14O1Q2CQ1:Q4IO2S4rO3S4sdQ4sQ47Q10Q1GQ14O1Q10Q1EQ2:Q4gQ48f0Q2CQ1:Q4hO2S4tO2O1Q2;O3pB0128Q29Q10Q1DO2Q1EQ10Q1DQ4tO3S4udQ4uQ47Q10Q1DQ10Q1EQ2:Q4gQ48Q1GQ14O1f0O2O1Q2;O3pB0128g01T4Q1EQ2:Q4gQ48Q1GQ14O1Q1DO2S4vO1Q2;O3S4wQ1EQ2:Q4vQ39O3S4xpB1000Q4xQ4wpB1000g01TOQ4vO1Q3:O4Q4tf0O6pB212:Q4rf0O6pB212:Q1EQ2:Q4gQ48Q4rQ4tO2O1Q2;O3eQ1EQ2:Q4iQ2;O3eO4Q1EQ2:Q2;Q4iO3Q47Q2:Q2;Q2:Q1ZQ1MQ1EQ1[Q1\Q1aQ1RQ1:Q1bf^Q1eO2O2S4yfZQ1gfYfXfWQ1hQ1RQ1:f]O2S4zQ1VQ1jQ1kfSfRfQfPfOfNQ1kfMQ1kfLQ4zfKfJfIfHfGfFfEfDfCfBQ1lfAOSO2S4{Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2hQ2gQ2`O4Q3GQ2_Q1;Q2`Q2aQ1;Q4zO2S4|Q2`O4O4Q2aQ1;fZO2S4}Q2_Q1;Q2oQ2mQ2~O4S4~O4Q2iQ2_Q1;Q2_Q1;Q4\Q4|Q2zO4Q4YQ4>O4O4S50Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2xQ2`O4S51Q2tQ2jO4Q2vQ2_Q1;Q3MQ2}Q2uO4O4S52Q2aQ1;Q4yO2S53Q2_Q1;Q2_Q1;Q4@Q4RQ2wO4Q4=Q2_Q1;Q2sQ2{Q2|O4S54O4O4O4S55fCQ2:Q1;f0Q4lQ4nn0100000020000fBQ1rfAQ1sQ1MO1O7O3pB0126Q2=Q1;g01U0S56Q4lg01VNS57g01VnS58Q12Q1dO1S59Q2QQ59Q1GQ13Q1<Q13Q1<Q1<Q14O1O1S5:O1S5;O1O1S5<O1S5=Q2WQ59Q5=O2O3S5>O2Q3qO2S5?O2Q1;Q1EQ1;f0Q1RQ1:Q1GQ13Q13Q1<Q13Q1<Q1<Q13Q1<Q1<Q1<Q13Q1<Q13Q1<Q1<Q2[O1O1S5@O1S5AO1O1O1O1O1O1O1O1O1O1O1O1O1S5BO2S5CO3pB0126S5DQ2=Q1;Q1RQ1:Q1FQ5?Q4kO2O2Q5DQ29Q1;Q5CO2Q1RQ1:Q1FQ5?Q2CQ1:Q4lO2O2O2Q2GQ4kQ5?O2O6Q41Q1:Q4lQ3bQ1?Q1:g01WVS5EQ1?Q59Q3YQ5>Q1RQ3YQ1DO2S5FO5O3O3S5Gg01X>S5HQ4lQ5>O2O6Q1EQ1;Q5GQ5CQ1;eO3Q2LQ1MQ4{Q55fCQ4lfBQ1rfAQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q1<Q13Q1<Q13Q13Q13Q1<Q13Q1<Q13Q5<O1O1O1O1O1S5IO1O1O1O1O1O1O1O1S5JQ2WQ1?Q5JO2O3S5Kg01Y\S5LQ2QQ1>Q4PQ2WQ1>Q1GQ5IO1O2O3Q5>O2S5MQ2^Q1mQ2_Q1;Q50Q1rQ2_Q1;Q52Q53Q2_Q1;Q2_Q1;Q4@Q2aQ1;Q5CO2S5NQ2wO4Q4=Q54O4O4O4fCQ1RQ1:Q1GQ13Q13Q13Q1<Q4jO1S5OO1O1O1O1O2S5PfBQ1rfAQ1sQ1MO1O7Q29Q36Q2aQ1@Q5KO2S5QO2Q1EQ36Q38Q1MQ4lO2Q5QO3dQ3:Q1EQ2:Q3;Q5KO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q5MQ2^O4O2S5RO2Q1EQ3?Q3BQ5KO1Q5RO3dQ3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2|Q2{Q2`O4Q4=Q2_Q1;Q2`Q2aQ1;Q1RQ1:f^O2S5SO2S5TQ2`O4O4Q2aQ1;f[O2S5UQ2_Q1;Q2oQ2fQ2wO4S5VO4Q2iQ2_Q1;Q2_Q1;Q51Q5TQ2jO4Q4}Q4ZO4O4S5WQ1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2gQ2`O4S5XQ2tQ2sO4Q2vQ2_Q1;Q4@Q2mQ2~O4O4S5YQ2aQ1;Q1RQ1:Q1bf_Q1eO2O2S5ZO2S5[Q2_Q1;Q2_Q1;Q4\Q3HQ2zO4Q4YQ2_Q1;Q3MQ2dQ2lO4S5\O4O4O4fDQ5PfCQ1rfBQ1sQ1MO1O7O2pB0127Q5GQ5Cf0O5Q2=Q1;g01ZHS5]Q5CQ58Q3YQ2QQ3YQ1GQ13Q13Q1<Q1<Q1<Q3QO1O1O1O1O1S5^O1S5_Q2WQ3YQ5_O2O3S5`O2S5aO2Q1;Q1EQ1AQ1;O1S5bQ1AQ1zQ1BO1S5cQ5bg01[eS5dQ1MfBf0Q1xQ1xQ1xQ1xQ1xQ1xQ1xQ1xQ1yO1O1O1O1O1O1O1O1S5eO4Q2aQ1;g01\jS5fQ1:g01]SS5gQ1:g01^1S5hf0O1O4S5iO2S5jQ1ri2;1xi2<2bsn10112;00021012<00Q2aQ1;Q1RQ1:Q1GQ13Q13Q13Q1<Q13Q1<Q1<Q1<Q13Q1<Q13Q13Q5AO1O1O1O1O1O1O1O1O1O1O1O1O1S5kO2S5lO2S5mO3pB0126S5nQ2=Q1;Q1RQ1:Q1FQ5BQ5aO2O2Q5nQ2=Q1AQ5cO1S5oQ2aQ5cg01_1S5pQ1QQ5lO1S5qO1O2Q5oQ1EQ5bQ1AQ5cQ5bf0Q5jQ1rn10112;00021012<00S5rQ5mO3i2=1opB012=Q2=Q1;Q5lQ1;Q1EQ5bQ3HQ5mO3pB0126Q29Q5bQ5mO2Q5fQ1:Q5gQ1:Q5hg01`HS5sQ5lO1O1O4g01aZS5tQ5lO1O6Q5dQ1MfAQ1RQ1:Q1GQ13Q13Q13Q13Q1<Q13Q1<Q13Q13Q13Q13Q13Q1<Q5@O1S5uO1O1O1O1O1O1O1O1O1O1O1O1O1S5vO2S5wQ5eO4g01c1S5xQ1MfAQ5vQ1OQ1PQ5qQ1TQ1PO1O3S5yQ1yQ5qQ5eQ5wf:Q29Q1AQ1PO1Q2aQ1PQ5qO2S5zO2Q1EQ1AQ1PO1g01dQS5{Q5yQ1yO2Q5zO3eQ29g01eiS5|Q5eO2S5}Q1EQ5|Q5eg01fHS5~Q5qO1O3eQ29Q1;g01g^S60Q1FQ5vg01hoS61Q1yO1O2O1S62O2Q1EQ1;Q5wQ62O3eO<O6Q1RQ1:Q1FQ2CQ1:Q5CO2Q5aO2O2Q2HQ5BQ5aO2O6Q41Q1:Q5CQ3bQ3YQ1:Q5`O3O3S63g01iOS64Q5CQ3YQ5`O3O6Q1EQ5bg01joS65Q1MfAQ63Q5eQ5cQ5ipB012<S66O5S67Q5mO3eQ1EQ5bQ67Q5mQ5beO3Q2LQ1MQ1EQ1[Q1\Q1aQ5Zf[Q1gfZfYfXQ1hQ5SQ1VQ1jQ1kfTfSfRfQfPfOQ1kfNQ1kfMQ5SfLfKfJfIfHfGfFfEfDfCQ1lfBOSO2Q2_Q1;Q5WQ1rQ2_Q1;Q5YQ5[Q2_Q1;Q2_Q1;Q4\Q5NQ2zO4Q4YQ5\O4O4O4fDQ5PfCQ1rfBQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q13Q13Q13Q13Q1<Q13Q1<Q13Q1<Q1<Q13Q13Q1<Q13Q1<Q13Q5^O1O1O1O1O1S68O1O1O1O1O1O1O1O1S69O1O1O1O1O1O1O1O1S6:Q2WQ1?Q6:O2O3S6;g01lOS6<g01m;S6=Q2;Q2QQ1>Q4PQ2WQ1>Q1GQ69O1O2O3S6>Q2QQ1>Q4PQ2WQ1>Q1GQ68O1O2O3Q5`O5S6?Q2^Q1mQ2_Q1;Q5WQ1rQ2_Q1;Q5YQ5[Q2_Q1;Q2_Q1;Q4\Q5mQ2zO4Q4YQ5\O4O4O4fDQ1RQ1:Q1GQ13Q13Q1<Q5OO1O1O1O1O2S6@fCQ1rfBQ1sQ1MO1O7S6AQ29Q36Q2aQ1@Q6;O2S6BO2Q1EQ36Q38Q1MQ5PO2Q6BO3dQ3:Q1EQ2:Q3;Q6;O1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q6?Q2^O4O2S6CO2Q1EQ3?Q3BQ6;O1Q6CO3dg01mgS6DQ1MQ1sQ1MO1fBQ63Q5eQ66Q5lQ1;Q3DQ3<g01oJS6EQ1CO2S6FQ3@Q6EQ1Cg0203S6Gg020\S6HQ1>Q1;Q6>f0Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2lQ2dQ2`O4Q4YQ2_Q1;Q2`Q2aQ1;Q1RQ1:f_O2S6IO2S6JQ2`O4O4Q2aQ1;f\O2S6KQ2_Q1;Q2oQ3GQ2zO4S6LO4Q2iQ2_Q1;Q2_Q1;Q5XQ6JQ2sO4Q5UQ4~O4O4S6MQ1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2{Q2`O4S6NQ2tQ3MO4Q2vQ2_Q1;Q4\Q2fQ2wO4O4S6OQ2aQ1;Q1RQ1:Q1bf`Q1eO2O2S6PO2S6QQ2_Q1;Q2_Q1;Q51Q5NQ2jO4Q4}Q2_Q1;Q4@Q2}Q2uO4S6RO4O4O4O5fEQ41Q1:Q5PQ42O3fDQ1rO5fCO4O2pB012;Q3DQ1[Q6AO2S6Sf0g021LS6TQ6SO1O;Q2=Q1;Q5]Q5lQ58Q3YQ3ZO2S6UO2Q1;Q1EQ5bQ1AQ5cQ5bQ5dQ1MfCf0Q5eO4Q5jQ1rn10112;00021012<00Q2aQ1;Q1VO2S6VO3pB0126S6WQ2=Q1;Q1RQ1:Q1FQ5kQ6UO2O2Q6WQ2=Q5oQ2aQ5cQ5pQ1WO1O2Q5oQ1EQ5bQ5rQ6VO3pB012=Q2=Q1;Q1VQ1;Q1EQ5bQ3HQ6VO3pB0126Q29Q5bQ6VO2Q5fQ1:Q5gQ1:Q5hQ5sQ1VO1O1O4Q5tQ1VO1O6Q5dQ1MfBQ5lQ5eO4Q5xQ1MfBQ5kQ1XQ1yQ1WQ5eQ5lf:Q29Q1AQ1PO1Q2aQ1PQ1WO2S6XO2Q1EQ1AQ1PO1Q5{Q1XQ1yO2Q6XO3eQ5}Q1EQ5|Q5eQ5~Q1WO1O3eQ29Q1;Q60Q1FQ5kQ61Q1yO1O2O1S6YO2Q1EQ1;Q5lQ6YO3eO<O6Q1RQ1:Q1FQ2CQ1:Q5lO2Q6UO2O2Q2HQ5kQ6UO2O6Q41Q1:Q5lQ3cO3S6ZQ64Q5lQ3YQ3ZO3O6Q1EQ5bQ65Q1MfBQ6ZQ5eQ66O5S6[Q6VO3eQ1EQ5bQ6[Q6VQ5beO3Q2LQ1MQ1EQ1[Q1\Q1aQ6Pf\Q1gf[fZfYQ1hQ6IQ1VQ1jQ1kfUfTfSfRfQfPQ1kfOQ1kfNQ6IfMfLfKfJfIfHfGfFfEfDQ1lfCOSO2Q2_Q1;Q6MQ1rQ2_Q1;Q6OQ6QQ2_Q1;Q2_Q1;Q51Q5mQ2jO4Q4}Q6RO4O4O4fEQ6@fDQ1rfCQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q13Q13Q13Q13Q1<Q13Q1<Q13Q1<Q1<Q1dO1O1O1O1O1O1O1S6\O1O1O1O1O1O1O1O1S6]Q2WQ1?Q6]O2O3S6^Q6<Q6=Q2;Q2QQ1>Q4PQ2WQ1>Q1GQ6\O1O2O3S6_Q2QQ1>Q4PQ2WQ1>Q4PO2O3Q3ZO5S6`Q2^Q1mQ2_Q1;Q6MQ1rQ2_Q1;Q6OQ6QQ2_Q1;Q2_Q1;Q51Q6VQ2jO4Q4}Q6RO4O4O4fEQ1RQ1:Q1GQ13Q13Q13Q13Q13Q1`O1S6aO1S6bO1O1O1O1S6cO2S6dfDQ1rfCQ1sQ1MO1O7S6eQ29Q36Q2aQ1@Q6^O2S6fO2Q1EQ36Q38Q1MQ6@O2Q6fO3dQ3:Q1EQ2:Q3;Q6^O1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q6`Q2^O4O2S6gO2Q1EQ3?Q3BQ6^O1Q6gO3dQ6DQ1MQ1sQ1MO1fCQ6ZQ5eQ66Q1VQ1;Q3DQ6FQ3@Q6EQ1CQ6GQ6HQ1>Q1;Q6_f0Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2uQ2}Q2`O4Q4}Q2_Q1;Q2`Q2aQ1;Q1RQ1:f`O2S6hO2S6iQ2`O4O4S6jQ2aQ1;f]O2S6kQ2_Q1;Q2oQ4=Q2jO4S6lO4Q2iQ2_Q1;Q2_Q1;Q6NQ6iQ3MO4Q6KQ5VO4S6mO4S6nQ1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2dQ2`O4S6oQ2tQ4@O4Q2vQ2_Q1;Q51Q3GQ2zO4O4S6pQ2aQ1;Q1RQ1:Q1bfaQ1eO2O2S6qO2S6rQ2_Q1;Q2_Q1;Q5XQ5mQ2sO4Q5UQ2_Q1;Q4\Q2mQ2~O4S6sO4O4O4O5fFQ41Q1:Q6@Q42O3fEQ1rO5fDO4O2pB012;Q3DQ1[Q6eO2S6tf0Q6TQ6tO1O;Q2=Q1;Q56Q6dQ57Q58Q59Q2QQ59Q1GQ1<Q13Q1<Q13Q1<Q13Q13Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q5:O1S6uO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6vO1S6wQ2WQ59Q6wO2O3S6xO2Q3qO2S6yO2Q1;Q1EQ1;f0Q1RQ1:Q1GQ13Q13Q13Q13Q13Q13Q1<Q1<Q1<Q1<Q13Q1<Q1<Q3XO1S6zO1O1O1O1O1O1O1O1O1O1O1O1O1S6{O2S6|O3pB0126S6}Q2=Q1;Q1RQ1:Q1FQ6yQ6cO2O2Q6}Q29Q1;Q6|O2Q1RQ1:Q1FQ6yQ2CQ1:Q6dO2O2O2Q2GQ6cQ6yO2O6Q41Q1:Q6dQ3bQ1?Q1:Q5EQ1?Q59Q3YQ6xQ5FO5O3O3S6~Q5HQ6dQ6xO2O6Q1EQ1;Q6~Q6|Q1;eO3Q2LQ1MQ1EQ1[Q1\Q1aQ6qf]Q1gf\f[fZQ1hQ6hQ1VQ1jQ1kfVfUfTfSfRfQQ1kfPQ1kfOQ6hfNfMfLfKfJfIfHfGfFfEQ1lfDOSO2S70Q2_Q1;Q6nQ1rQ2_Q1;Q6pQ6rQ2_Q1;Q2_Q1;Q5XQ6VQ2sO4Q5UQ6sO4O4S71O4fFQ6dfEQ1rfDQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q1<Q13Q1<Q13Q13Q1<Q1<Q13Q1<Q13Q6vO1O1O1O1O1S72O1O1O1O1O1O1O1O1S73Q2WQ1?Q73O2O3S74Q5LQ2QQ1>Q1GQ2ZO1S75Q2WQ1>Q1GQ72O1O2O3Q6xO2S76Q2^Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q6jQ6kQ2_Q1;Q2oQ2aQ1;Q6|O2Q2jO4O4Q2iQ6mO4Q1rQ71O4S77fFQ1RQ1:Q1GQ13Q13Q1<Q6bO1O1O1O1O2S78fEQ1rfDQ1sQ1MO1O7Q29Q36Q2aQ1@Q74O2S79O2Q1EQ36Q38Q1MQ6dO2Q79O3dQ3:Q1EQ2:Q3;Q74O1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q76Q2^O4O2S7:O2Q1EQ3?Q3BQ74O1Q7:O3dQ3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2~Q2mQ2`O4Q5UQ2_Q1;Q2`Q2aQ1;Q1RQ1:faO2S7;O2S7<Q2`O4O4S7=Q2aQ1;f^O2S7>Q2_Q1;Q2oQ3HQ2sO4O4Q2iQ2_Q1;Q2_Q1;Q6oQ7<Q4@O4Q6kQ6LO4S7?O4Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2}Q2`O4S7@Q2tQ4\O4S7AQ2vQ2_Q1;Q5XQ4=Q2jO4O4Q2aQ1;Q1RQ1:Q1bfbQ1eO2O2S7BO2S7CQ2_Q1;Q2_Q1;Q6NQ6VQ3MO4Q6KQ2_Q1;Q51Q2fQ2wO4O4S7DO4S7EO4S7FfGQ78fFQ1rfEQ1sQ1MO1O7O2pB0127Q6~Q6|f0O5Q2LQ1MQ70Q77fFQ78fEQ1rfDQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q13Q13Q1<Q13Q13Q1<Q1<Q13Q1<Q13Q13Q13Q13Q1<Q1<Q13Q1<Q13Q13Q13Q1<Q1<Q5uO1O1O1O1S7GO1O1O1O1O1S7HO1O1O1O1O1O1O1O1S7IO1O1O1O1O1O1O1O1S7JQ2WQ1?Q7JO2O3S7KQ3UQ2JQ2QQ1>Q75Q2WQ1>Q1GQ7IO1O2O3Q2QQ1>Q75Q2WQ1>Q1GQ7HO1O2O3Q2QQ3YQ1GQ7GO1S7LQ2WQ3YQ7LO2O3S7MO4S7NQ2^Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q6jQ6kQ2_Q1;Q2oQ2aQ1;Q1RQ1:Q1GQ13Q13Q1<Q1<Q1<Q1<Q13Q1<Q1<Q1<Q1<Q13Q6zO1O1O1O1O1O1O1O1O1O1O1O1O1O2S7OO2S7PQ2jO4O4Q2iQ6mO4Q1rQ71O4fFQ1RQ1:Q1GQ13Q13Q13Q1<Q6aO1S7QO1O1O1O1O2S7RfEQ1rfDQ1sQ1MO1O7Q29Q36Q2aQ1@Q7KO2S7SO2Q1EQ36Q38Q1MQ78O2Q7SO3dQ3:Q1EQ2:Q3;Q7KO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q7NQ2^O4O2S7TO2Q1EQ3?Q3BQ7KO1Q7TO3dQ3CQ1;Q1;Q3DQ1[Q1mQ7FfGQ7RfFQ1rfEQ1sQ1MO1O7O2pB0127Q2IQ2JQ6|Q3bQ3YQ1:Q7MO3O3S7UQ7OQ3eQ1;Q7UQ1RQ1:Q1FQ2CQ1:Q6|O2Q1vQ13Q13Q1<Q1HO1O1O1O1S7VO2O2Q1RQ1:Q1FQ6{Q7VO2O2Q3hQ6|Q3YQ7MO3Q2HQ6{Q7VO2O6O5Q2=Q1;g022gQ57Q58Q59Q2QQ59Q1GQ1IO1S7WQ2WQ59Q7WO2O3S7XO2Q3qO2O1Q1;Q1EQ1;f0Q1kO3pB0126Q29Q1;Q1kO2Q3bQ1?Q1:Q5EQ1?Q59Q3YQ7XQ5FO5O3S7Yg024CQ7XO1O6Q1EQ1;Q7YQ1kQ1;eO3Q2LQ1MQ1EQ1[Q1\Q1aQ7Bf^Q1gf]f\f[Q1hQ7;Q1VQ1jQ1kfWfVfUfTfSfRQ1kfQQ1kfPQ7;fOfNfMfLfKfJfIfHfGfFQ1lfEOSO2Q2_Q1;Q2_Q1;Q2_Q1;Q7=Q7>Q2_Q1;Q2oQ7PQ2sO4O4Q2iQ7?O4S7ZQ1rQ7EO4fGQ7RfFQ1rfEQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q1<Q13Q1<Q1<Q13Q13Q13Q1<Q1<Q1JO1O1O1O1S7[O1O1O1O1O1O1O1O1S7\Q2WQ1?Q7\O2O3S7]g025_Q2QQ1>Q3qQ2WQ1>Q1GQ7[O1O2O3Q7XO2S7^Q2^Q1mQ2_Q1;Q7ZQ1rQ2_Q1;Q2_Q1;Q7AQ2vQ2_Q1;Q5XQ2nQ2jO4O4Q7CQ7DO4O4fGQ1RQ1:Q1GQ13Q13Q1<Q7QO1O1O1O1S7_O2S7`fFQ1rfEQ1sQ1MO1O7Q29Q36Q2aQ1@Q7]O2S7aO2Q1EQ36Q38Q1MQ7RO2Q7aO3dQ3:Q1EQ2:Q3;Q7]O1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q7^Q2^O4O2S7bO2Q1EQ3?Q3BQ7]O1Q7bO3dQ3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2wQ2fQ2`O4Q6KQ2_Q1;Q2`Q2aQ1;Q1RQ1:fbO2S7cO2S7dQ2`O4O4Q2aQ1;f_O2S7eQ2_Q1;Q2oQ7PQ3MO4O4S7fQ2iQ2_Q1;Q2_Q1;Q7@Q7dQ4\O4Q7>Q6lO4S7gO4S7hQ1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2mQ2`O4S7iQ2tQ51O4S7jQ2vQ2_Q1;Q6NQ3HQ2sO4O4Q2aQ1;Q1RQ1:Q1bfcQ1eO2O2S7kO2S7lQ2_Q1;Q2_Q1;Q6oQ6VQ4@O4Q6kQ2_Q1;Q5XQ3GQ2zO4O4S7mO4O4fHQ7`fGQ1rfFQ1sQ1MO1O7O2pB0127Q7YQ1kf0O5Q29Q1;Q1aO2Q1EQ1;Q41Q1:Q7`Q42O3S7nQ1aQ1;eO3Q2LQ1MQ1EQ1[Q1\Q1aQ7kf_Q1gf^f]f\Q1hQ7cQ1VQ1jQ1kfXfWfVfUfTfSQ1kfRQ1kfQQ7cfPfOfNfMfLfKfJfIfHfGQ1lfFOSS7oO2S7pQ2_Q1;Q7hQ1rQ2_Q1;Q2_Q1;Q7jQ2vQ2_Q1;Q6NQ2nQ2sO4O4Q7lQ7mO4S7qO4fHQ7`fGQ1rfFQ1sQ1MO1Q2QQ1?Q1GQ1<Q1<Q1<Q1<Q13Q1<Q1<Q1<Q13Q13Q13Q13Q1<Q13Q13Q13Q13Q13Q1<Q1<Q13Q13Q1<Q1<Q1<Q13Q1<Q13Q6uO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7rO1O1O1O1O1O1O1O1S7sQ2WQ1?Q7sO2O3S7tg026KQ2QQ1>Q1GQ14O1Q2WQ1>Q1GQ7rO1O2O3Q2QQ12Q3iO1S7uQ1GQ13Q13Q1<Q1<Q1<Q13Q1<Q13Q1<Q1<Q1<Q13Q1<Q13Q13Q13Q13Q5;O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7vQ2WQ7uQ7vO2O3S7wO2S7xQ2^Q1mQ2_Q1;Q2_Q1;Q7fQ2aQ1;Q1aO2S7yQ7gO4Q1rQ7qO4S7zfHQ1RQ1:Q1GQ13Q13Q13Q1<Q13Q1<Q13Q13Q1<Q1<Q13Q13Q13Q1<Q1<Q16O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7{O2S7|fGQ1rfFQ1sQ1MO1O7S7}Q29Q36Q2aQ1@Q7tO2S7~O2Q1EQ36Q38Q1MQ7`O2Q7~O3dQ3:Q1EQ2:Q3;Q7tO1Q39O3dQ29Q3?Q2aQ3>Q3@Q3=Q10Q7xQ2^O4O2S80O2Q1EQ3?Q3BQ7tO1Q80O3dg0277Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q7fQ2aQ1;Q7nO2Q7gO4Q1rQ7qO4fHQ41Q1:Q7`Q3bQ7uQ1:Q7wO3O3S81fGQ1rfFQ1sQ1MO1O7O2Q3DQ1[Q1mQ7zfHQ81fGQ1rfFQ1sQ1MO1O7O2Q3DQ1[Q7}O2Q3CQ1;Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2zQ3GQ2`O4Q6kQ2_Q1;Q2`Q2aQ1;Q1RQ1:fcO2O2S82Q2`O4O4Q2aQ1;f`O2Q2_Q1;Q2oQ7PQ4@O4O4S83Q3HQ2_Q1;Q2_Q1;Q7iQ82Q51O4Q7eQ2_Q1;Q2oQ4YQ2sO4O4S84O4Q1rQ2_Q1;Q2_Q1;Q2_Q1;Q2_Q1;Q2`Q2fQ2`O4Q2tQ5XO4Q2vQ2_Q1;Q6oQ2nQ3MO4O4Q2aQ1;Q1RQ1:Q1bfdQ1eO2O2O2Q2_Q1;Q2_Q1;Q7@Q6VQ4\O4Q7>Q2_Q1;Q6NQ4=Q2jO4O4O4S85O4fIQ81fHQ1rfGQ1sQ1MO1O7O2pB0127Q7nQ1af0O5Q40Q1;Q3DQ1[Q1mQ2_Q1;Q2_Q1;Q83Q7yQ84O4Q1rQ85O4fIf0fHQ1rfGQ1sQ1MO1O7O2pB0129Q81Q7|g028UQ7_Q7{Q7uQ7wQ29Q10Q7{O2O5O4O5g02:0Q1MQ7pQ7}Q29Q1[Q7}O2Q1EQ1[Q7oQ7}O3eO4OBi2>3sfEpB212>OBpB212>OBOBpB212>OBpB212>OBpB212>OBpB212>Q4if0O6pB212:OBOBpB212>Q3uf0O6pB212:OBOBQ2@f1O6OBpB212>i2?2E1pB212?i2@2WMpB212@i2A2MUpB212Ai2B2MIpB012Bi2C3SC2pB012Ci2D3SC1pB012Df1f0O2n2001000010121000000pB012:i2E2HcpB012Ei2F2HlpB012Fi2G2HnpB012Gi2H1mpB012Hi2I2fcpB012Ii2J1FpB012Ji2K2t6pB012Ki2L2t5pB012Li2M2t4pB012Mi2N2t3pB012Ni2O3s11pB012Oi2P3s10pB012Pi2Q2s9pB012Qi2R2s8pB012Ri2S2s6pB012Si2T2s4pB012Ti2U2p1pB012Ui2V2a7pB012Vi2W2a6pB012Wi2X2a5pB012Xi2Y2a4pB012Yi2Z2a3pB012Zi2[2a2pB012[i2\2a1pB012\i2]1vpB012]i2^2t2pB012^i2_2t1pB012_i2`2t0pB012`i2a2gppB012ai2b1npB012bi2c3lenpB012ci2d3bufpB012di2e3usppB012eo").
Qed.

Lemma grow_ret_walk1 : forall (usp buf cap nb : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 p1 s1 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < nb < 2^64 -> 0 < cap < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a30) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 nb)
                          (Z_to_bv 64 nb) (Z_to_bv 64 buf) (Z_to_bv 64 cap) a3 a4 a5 a6 a7 p1
                          (Z_to_bv 64 cap) s4 s5 s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m))
    (MS (mkR (Z_to_bv 64 0x84a14) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 nb)
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 cap) s4 s5 s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x84a14) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hnb Hcap MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (E1 : bv_unsigned (Z_to_bv 64 nb) = nb) by (apply unsigned_lit; lia).
  assert (E2 : bv_unsigned (Z_to_bv 64 cap) = cap) by (apply unsigned_lit; lia).
  step. if_false. step. step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma grow_ret_walk2 : forall (usp buf : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s1 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a38) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 buf) a1 a2 a3 a4 a5 a6 a7 p1
                          s3 s4 s5 s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
    (MS (mkR (Z_to_bv 64 0x84a30) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 v
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 (Z_to_bv 64 buf) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x84a30) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 2 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma grow_ret_walk3 : forall (usp nb cap : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  65536 <= cap < 2^40 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 nb)
                          s4 s6 (Z_to_bv 64 (Z.min (2 * cap - cap) 65536)) a3 a4 a5 a6 a7 p1 (Z_to_bv 64 cap)
                          s4 (Z_to_bv 64 (2 * cap)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_read m))
    (MS (mkR (Z_to_bv 64 0x84a38) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 nb) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 cap) s4 (Z_to_bv 64 (2 * cap)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x84a38) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hcap MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (E1 : bv_unsigned (Z_to_bv 64 cap) = cap) by (apply unsigned_lit; lia).
  assert (E2 : bv_unsigned (Z_to_bv 64 (2 * cap)) = 2 * cap) by (apply unsigned_lit; lia).
  do 3 step. rewrite ?E1, ?E2.
  assert (E3 : bv_unsigned (Z_to_bv 64 (2 * cap + - cap)) = cap) by (rewrite unsigned_lit by lia; lia).
  if_false. do 4 step.
  apply evt_done. unfold entry_st.
  replace (Z.min (2 * cap - cap) 65536) with 65536 by lia. reflexivity.
Qed.
