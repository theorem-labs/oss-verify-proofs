(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_malloc_small.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 41 of its 2392 lines of code are new or changed and 41 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)





From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_join.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_join F_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join.F_malloc_enf OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_small OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RF_malloc_small () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem5wr_atC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega6VarMap1t01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_addC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP?RF_malloc_small:RF_enframe9ren3_postC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_subwC45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu32K4ELinuxProcessSemantics5Riscv5Instr5aluop02C4ELinuxProcessSemantics5Riscv3Sem5low32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6w_subwK4ELinuxProcessSemantics5Riscv5Instr5instr0=C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtK4ELinuxProcessSemantics5Riscv5Instr5instr08K47Corelib7Numbers7BinNums1Z03C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z6shiftrK4ELinuxProcessSemantics5Riscv5Instr5aluop07C4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem>wr_at_store_okC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>store_bytes_1'C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07K4ELinuxProcessSemantics5Riscv5Instr5msize01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast@sf_install_storeI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2b8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem=mem_inv_storeC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac?store_ctx_introK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4ibnd01K47Corelib4Init5Logic3and01C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z9add_assocK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac9store_ctxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem;wr_at_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3MemCbytes_at_write_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>store_bytes_2'K4ELinuxProcessSemantics5Riscv5Instr5msize02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem:length_le2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3TacFbytes_at_write_other_sC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic5proj2C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic2or00K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge6zr_litC56Stdlib6ZArith6BinInt1Z6eqb_eqK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem=bytes_at_readI47Corelib4Init5Peano2le00C47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula03C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_andiK4ELinuxProcessSemantics5Riscv5Instr5aluop0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_slliK4ELinuxProcessSemantics5Riscv5Instr5aluop03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_slliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec4v_orC56Stdlib6ZArith6BinInt1Z3lorK4ELinuxProcessSemantics5Riscv5Instr5aluop09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6alu_orC56Stdlib6ZArith6BinInt1Z7add_0_rC45stdpp9bitvector;definitions6bv_andC45stdpp9bitvector;definitions6bv_notC4ELinuxProcessSemantics5Riscv3Sem2w1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_doneK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP?RF_malloc_small:RF_enframeArenframe_tail_memC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc@F_malloc_enframe6le1_wzC56Stdlib6ZArith6BinInt1Z7lor_0_lC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep;wz_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep6zxb_b8C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step=wa_of_Z_to_bvK4ELinuxProcessSemantics5Riscv5Instr;branch_cond03C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep?signed_wz_smallC56Stdlib6ZArith6BinInt1Z6leb_gtK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP?RF_malloc_small:RF_enframe8lor_shl5C56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>store_bytes_4'K4ELinuxProcessSemantics5Riscv5Instr5msize03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem:length_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_pair_eq2C56Stdlib6ZArith6BinInt1Z6leb_leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7SysStep=swrap32_smallK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A9mf_activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep<ref_reservedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A;fact_activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5stripC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_sizeclassC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<get_meta_recC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5m_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6region00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7slot_ok00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6r_baseI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:get_strideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp>free_slot_addrC35stdpp4base6lookupI35stdpp4gmap4gmap00C45stdpp7numbers1N6eq_decC35stdpp9countable;N_countableC35stdpp4gmap;gmap_lookupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9s_regionsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A8mf_gmetaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A:fact_gmetaI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep9meta_slotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_availC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_freedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_last_idxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_freeableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8m_maplenI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4ghdr00C35stdpp9decidable;prod_eq_decC45stdpp7numbers1Z6eq_decC35stdpp9countable>prod_countableC35stdpp9countable;Z_countableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_groupsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4ghdr01C56Stdlib6ZArith6BinInt1Z7testbitI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5rkind00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6r_kindK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5rkind03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A9sstart_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;round_up_pgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5r_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4UNITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:size_classC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp>lowbit_testbitC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_fast;lowbit_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A=mf_free_clearK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc2IBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocBlocks5blockC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocBlocks8blk_slotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocBlocks8blk_addrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocBlocks8blk_sizeC35stdpp6option;from_optionC47Corelib4Init9Datatypes2idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_A7mf_hdr0I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7cellval00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9cell_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:get_shadowK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7cellval01C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP?RF_malloc_small:RMalloc_fp<WithCeiling09FASTFACTSArget_meta_rec_st2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_set_availK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7slot_ok01C56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_lC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_slotsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=MallocFacts_AAmf_slots_completeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7az_metaC47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonnegC46Stdlib5Lists4List7forallbC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP?RF_malloc_small?RF_malloc_entry<WithCeiling07rclz_fnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc@F_malloc_enframe4zseq".

Module RMallocKit_A.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Export MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rmrep_wr32 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 4 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 4 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 2^32 ->
  rmrep (wr32 p v st) (write_to_mem m (wa (r_base r + snd p)) (le4 (wz v)))
  /\ ticks_ok (wr32 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p v r MR TK Hr Hk H0 H4 Hg Hv.
  rewrite le4_bytes by lia.
  change (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)])
    with (write_to_mem (write_to_mem (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)])
            (wa (r_base r + snd p) + 1) [b8 ((v / 256) mod 256)]) (wa (r_base r + snd p) + 1 + 1) [b8 ((v / 65536) mod 256)])
            (wa (r_base r + snd p) + 1 + 1 + 1) [b8 (v / 16777216)]).
  rewrite !wa_succ.
  unfold wr32.
  assert (E1 : forall q w stx, wr8 q w stx = wr8 q (w mod 256) stx) by (intros; apply wr8_mod).
  rewrite (E1 p v), (E1 (aadd p 1) (Z.shiftr v 8)), (E1 (aadd p 2) (Z.shiftr v 16)), (E1 (aadd p 3) (Z.shiftr v 24)).
  rewrite !Z.shiftr_div_pow2 by lia. change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216.
  rewrite (Z.mod_small (v / 16777216) 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (B0 : 0 <= v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B1 : 0 <= (v / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B2 : 0 <= (v / 65536) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (B3 : 0 <= v / 16777216 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (S1 : rmrep (wr8 p (v mod 256) st) (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) /\ ticks_ok (wr8 p (v mod 256) st)).
  { split; [|apply ticks_ok_wr8; exact TK]. apply (rmrep_wr8 st m p _ r MR TK Hr Hk); [lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S1 as [M1 T1].
  assert (S2 : rmrep (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)) (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p + 1)) [b8 ((v / 256) mod 256)])
               /\ ticks_ok (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st))).
  { split; [|apply ticks_ok_wr8; exact T1].
    replace (r_base r + snd p + 1) with (r_base r + snd (aadd p 1)) by (cbn; lia).
    apply (rmrep_wr8 _ _ (aadd p 1) _ r M1 T1); cbn; [exact Hr| exact Hk| lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S2 as [M2 T2].
  assert (S3 : rmrep (wr8 (aadd p 2) ((v / 65536) mod 256) (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)))
                    (write_to_mem (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p + 1)) [b8 ((v / 256) mod 256)]) (wa (r_base r + snd p + 1 + 1)) [b8 ((v / 65536) mod 256)])
               /\ ticks_ok (wr8 (aadd p 2) ((v / 65536) mod 256) (wr8 (aadd p 1) ((v / 256) mod 256) (wr8 p (v mod 256) st)))).
  { split; [|apply ticks_ok_wr8; exact T2].
    replace (r_base r + snd p + 1 + 1) with (r_base r + snd (aadd p 2)) by (cbn; lia).
    apply (rmrep_wr8 _ _ (aadd p 2) _ r M2 T2); cbn; [exact Hr| exact Hk| lia| |lia].
    intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia. }
  destruct S3 as [M3 T3].
  split; [|apply ticks_ok_wr8; exact T3].
  replace (r_base r + snd p + 1 + 1 + 1) with (r_base r + snd (aadd p 3)) by (cbn; lia).
  apply (rmrep_wr8 _ _ (aadd p 3) _ r M3 T3); cbn; [exact Hr| exact Hk| lia| |lia].
  intros b gh Hb Hfb. destruct (Hg b gh Hb Hfb); lia.
Qed.




Lemma rrdv_mem : forall st stx m (q : aptr) r (x : byte),
  rmrep st m -> get_shadow stx (fst q) = get_shadow st (fst q) -> (forall q', conc stx q' = conc st q') ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  bytes_at psegs m (r_base r + snd q) [x] ->
  rdv pans_mem m stx q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st stx m q r x MR Hsh Hconc Hr Hk Ho Hb.
  unfold rdv. rewrite Hsh. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite Hconc, (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *.
    destruct (m (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.




Lemma rauxv_ok_pres : forall C m m' B,
  rauxv_ok m B -> rpres_except C m m' ->
  (forall a, B <= a -> ~ C a) -> (forall a, RAUXV_CELL <= a < RAUXV_CELL + 8 -> ~ C a) ->
  rauxv_ok m' B.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m m' B (av & vs & r & rnd & C1 & A1 & A2 & H) HP HB HC.
  exists av, vs, r, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rpres_except_rw_cells; [exact HP| exact C1|]. cbn. intros a Ha. apply HC. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A1|]. intros a Ha. apply HB. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A2|]. intros a Ha. apply HB. lia.
Qed.




Lemma rpres_write : forall (C : Z -> Prop) m0 m a bs,
  rpres_except C m0 m -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> C x) ->
  rpres_except C m0 (write_to_mem m (wa a) bs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m0 m a bs HP Ha Hl HC x Hx HCx.
  destruct (HP x Hx HCx) as [E W].
  assert (NE : write_to_mem m (wa a) bs (wa x) = m (wa x)).
  { rewrite write_to_mem_spec by lia. rewrite wa_unsigned by lia.
    destruct (Z.leb_spec0 a x); destruct (Z.ltb_spec0 x (a + Z.of_nat (length bs))); cbn [andb]; try reflexivity.
    exfalso. apply HCx, HC. lia. }
  split.
  - rewrite NE. exact E.
  - intros Hw. apply wview_write_mono. apply W, Hw.
Qed.

Lemma rpres_except_munch_frame : forall C m0 m m' W,
  rpres_except C m0 m -> munch W m m' -> wmono psegs m m' ->
  (forall x, 0 <= x < 2^64 -> ~ C x -> outside W x) -> rpres_except C m0 m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m0 m m' W HP MU WM HW. eapply rpres_except_trans; [exact HP|]. eapply rpres_except_of_munch; eauto.
Qed.
End WithCeiling0.
End RMallocKit_A.


Module RF_enframe.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition renframe_tail_mem (m : word -> option byte) (P E n k q : Z) : word -> option byte :=
  let m1 := write_to_mem m (wa (P - 3)) [b8 k] in
  let m2 := write_to_mem m1 (wa (P - 2)) (le2 (wz q)) in
  let r := E - P - n in
  let m3 := if r =? 0 then m2 else write_to_mem m2 (wa (E - r)) [b8 0] in
  let '(m4, r') := if 5 <=? r then (write_to_mem (write_to_mem m3 (wa (E - 5)) [b8 0]) (wa (E - 4)) (le4 (wz r)), 5) else (m3, r) in
  write_to_mem m4 (wa (P - 3)) [b8 (Z.land k 31 + Z.shiftl r' 5)].

Definition ren3_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pw : word) (F : bvmap 5 word) (fc : bv 32)
   (m : word -> option byte) (P E n k q : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pw a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ m' = renframe_tail_mem m P E n k q
    /\ mem_inv psegs m'.

Lemma lor_shl5 r k : 0 <= k < 32 -> 0 <= r -> Z.lor (r * 2 ^ 5) k = Z.land k 31 + Z.shiftl r 5.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hk Hr. replace (Z.land k 31) with k by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (D : Z.land (r * 2 ^ 5) k = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 5).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - replace (Z.testbit k i) with false; [apply andb_false_r|]. symmetry.
      destruct (Z.eq_dec k 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply (Z.lt_le_trans _ 5); [|lia]. apply Z.log2_lt_pow2; lia. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- (Z.add_nocarry_lxor _ _ D). lia.
Qed.

End WithCeiling0.
Ltac read_k := lazymatch goal with BKc : bytes_at psegs ?mc (?P - 3) [b8 ?k] |- _ =>
      pose proof (bytes_at_read psegs mc (P - 3) [b8 k] 0 1 BKc ltac:(lia) ltac:(cbn; lia)) as RK;
      cbv [take drop Z.to_nat] in RK; replace (P - 3 + 0) with (P + -3) in RK by lia;
      change (wa (P + -3)) with (Z_to_bv 64 (P + -3)) in RK end.

Ltac sok off len addr := lazymatch goal with W : wr_at psegs ?mc (?P - 3) _ |- _ =>
    let H := fresh "SO" in
    pose proof (wr_at_store_ok psegs mc _ _ off len W ltac:(lia) ltac:(lia)) as H;
    replace (P - 3 + off) with addr in H by lia; change (wa addr) with (Z_to_bv 64 addr) in H end.


Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma renframe_tail_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 gw a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw : word) F fc m
    (P0 P E B n k stride : Z),
  bv_unsigned p0w = P0 -> bv_unsigned nw = n -> E = P0 + stride - 4 ->
  mem_inv psegs m ->
  wr_at psegs m (P - 3) (E - P + 3) ->
  E + 1 <= 2^64 -> B + 16 <= P -> P0 <= P -> P + n <= E -> E - P - n < 2^31 -> P - B < 2^31 -> 16 <= P0 -> 0 <= B -> 0 <= n -> 0 <= k < 32 ->
  0 <= stride ->
  evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 P) F fc m P E n k ((P - B - 16) / 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (Z_to_bv 64 P) (Z_to_bv 64 stride) p0w (wz B) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21e10) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RF_malloc_small ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp'2p'3g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2Q10Q11Q17O1S1>O1S1?Q1:g006RS1@Q10Q11Q15O1S1AO1S1BO1pB1000S1Cg0074S1DQ1DQ1DQ1DQ1DQ1DQ1Dg007RS1EQ1Dg007lS1FQ19f;O2S1Gf6O3Q1EQ1DQ1Gf3O3Q1EQ1Df6g008VS1Hg0093S1If8f2O2g009PS1JQ14O1S1KO2O3g009nS1Lg00;CS1Mf:O2g00<XS1NQ1Mf;Q1Hf9Q1JQ1;Q13O1O1S1OO2Q1IQ1Hf8f9O2Q1OO2O4g00=kS1PQ1If9Q1JQ13O1O2g00>GS1QQ1JQ12Q13O1O1S1RQ1JQ18O1S1SO2S1TO2Q1PQ1If9Q1JQ16O1S1UO2f;O2Q1Pf=f<O2Q1PQ1If=f:O2f<O2g00>dS1VQ1HQ1Hf=f>O2f;O2Q1QQ1RQ1JQ1;Q1;Q1;Q1;Q13O1O1S1WO1S1XO1S1YO1S1ZO2S1[O2Q1VQ1Hf?f=O2Q1[O2Q1PQ1UfAO2Q1Pg00?@S1\f?O2S1]Q1]g00?^S1^Q1]Q1Vf?Q1JQ17O1S1_O2O2Q1]g00@9Q19fKO2Q1^Q1PQ1\Q1FQ19fKO2S1`O2Q1VQ1`g00@lQ19O1O2O2Q1HQ1HfEfFO2fCO2Q1Dg00AUS1aQ1Dg00B3S1bfCQ1QQ1RQ1JQ1<O1S1cO2S1dO2Q1DQ1EQ1Df0fDO3i201zpB0120g00BSfCQ1dg00C6S1eQ1DQ1HQ1HfFfGO2fDO2S1fO2Q1EQ1Df0Q1fO3S1geS1hQ1gg00CPS1iQ1RQ1cO2S1jQ1VQ1\Q1RO2S1kQ1PQ1\Q1cO2S1lQ1VQ1\Q1dO2pB1000pB1000S1mQ1PQ1\Q1RO2S1ng00D8S1og00DTS1pQ1RQ1cf1O3pB0000i212HapB0121S1qQ1nQ1oQ1PQ1\Q1dO2pB1000pB1121S1rQ1iQ1RQ1SO2S1sQ1kQ1PQ1\Q1SO2Q1VQ1\Q1TO2pB1000pB1000S1tQ1nQ1oQ1pQ1RQ1Sf1O3pB0000pB0121S1uQ1nQ1oQ1PQ1\Q1TO2pB1000pB1121S1vQ1iQ1RQ1ZO2S1wQ1kQ1PQ1\Q1ZO2Q1VQ1\Q1[O2pB1000pB1000S1xQ1nQ1oQ1pQ1RQ1Zf1O3pB0000pB0121S1yQ1nQ1oQ1PQ1\Q1[O2pB1000pB1121S1zQ1Dg00E8S1{g00EXS1|O1g00FDS1}Q1|O1g00FdS1~Q1Df1O2S20g00GBS21Q1DO1g00G`S22g00HDS23Q1DO1g00HoS24g00INS25Q25g00InS26g00JNS27Q23Q1DO1Q24Q25Q25Q26g00K2S28Q23Q1DO1Q24Q25Q25Q26g00KVS29Q1Dg00LAS2:Q1DQ1\O2S2;g00LdS2<g00MKS2=Q1DQ13O2S2>O4g00MnS2?O7S2@Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>g00NNS2AQ2:Q1DQ1_O2O4Q2?O7O7S2Bg00O5S2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q2@Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q2Ag00OWS2DQ1DQ2:Q1DQ1RO2S2EQ1=O3S2FO4Q2?O7O7O8g00P:Q23Q1DO1Q26O2S2Gg00P\f0f2Q1eg00QNS2Hg00QnS2IO2Q1EQ2Hg00RNf0f2O2Q2IO3dg00S:Q1DQ1\f1O3O4S2Ji224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q1DQ1^Q1PQ1\f0O2S2KQ1Vf0Q1_O2O2S2LQ1^Q1PQ1\f1O2S2MQ1Vf1Q1dO2O2pB1000pB1125f0fKf;O2i267__arithpB2126i277__sat17pB2127i287__sat18pB2128i297__sat19pB2129i2:7__sat20pB212:i2;7__sat21pB212;i2<7__sat22pB212<i2=5heq_rpB212=O3g00SYS2NfCg00T7Q1cO1O2g00TUfCQ1cQ1hQ1gQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1{Q1|O1Q1}Q1|O1g00U8S2OQ1DO1Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q2:Q1DQ1cO2S2PO4Q2?O7Q2GQ2JpB2122pB2123pB2124Q1lf0pB2126S2QpB2127pB2128pB2129pB212:pB212=O3O6Q1EQ1DQ2NfCQ1ZO2fCO3Q1aQ1:g00UVS2RfNg00W1S2SQ19fCO2S2TO2Q1:Q1EQ1:f0Q2SQ19Q1IQ1FQ19fOO2S2UfDO2O2S2VO3i2>1bpB012>S2WQ1aQ1:Q2SQ19Q1IQ1FQ19fNO2S2XfCO2O2S2YQ2WQ1eQ1:Q2YO2Q2SQ19Q1IQ2XQ1FQ19Q2TO2O2O2g00WWS2ZfCQ2XO2O6g00Y<S2[g00YdS2\fNQ2TO3S2]g00ZPS2^fNQ2TO2O6Q1EQ1:Q2]Q2YQ1:eO3g00[mS2_Q1Mg00]KS2`fhfgfffefaf`f]f\f[fZfYfXfWfVfUfTQ2SQ19fIO2S2afMfLfKfIfHfFfEg00_=S2bQ1HQ1HfIfGO2Q1UO2Q1UO2OIg00_ZS2cfhfgfffefdfcfbfaf`f_g00`mS2dfEO1fNQ2aQ2SQ19fDO2S2efOQ2dfGO1f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPOOfMQ2SQ19Q1JQ12Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q1;Q1;Q16O1O1O1O1O1S2fO1S2gO1S2hO1O1S2iO1S2jO1O1O1O1O2S2kfLQ2CQ1:O1S2lfKg00bFS2mQ1MO1g00ccS2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q12Q12Q1;Q1;Q1;Q1;Q12Q12Q1WO1S2oO1O1O1O1O1S2pO1O1O1O1O1O1O1O1S2qO1O1O1O1O1O1O1O1S2rg00dFS2sQ1>Q2rO2O3S2tg00e9S2uQ2\Q2nQ1=Q1JQ2oO1S2vQ2sQ1=Q1JQ2qO1O2O3Q2nQ1=Q1JQ1XO1S2wQ2sQ1=Q1JQ2pO1O2O3Q2nQ1=Q2vQ2sQ1=Q2vO2O3O4S2xQ1Kg00eeS2yg00g8S2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:g00geQ1:O1S2{g00hRS2|Q1:fPO2S2}Q2{O4Q2|Q1:fOO2S2~Q2{O4Q2|Q1:fbO2S30Q2zQ1:Q2{Q2|Q1:fXO2Q2{O4S31O4Q2|Q1:ffO2S32Q2zQ1:Q2zQ1:Q2{Q2|Q1:f\O2Q2{O4S33Q2|Q1:Q2dfEO1O2Q2zQ1:Q2{Q2|Q1:fTO2Q2{O4S34O4O4Q2|Q1:fhO2S35Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:f^O2Q2{O4S36Q2|Q1:f`O2S37Q2zQ1:Q2{Q2|Q1:fVO2Q2{O4S38O4S39Q2|Q1:fdO2S3:Q2zQ1:Q2zQ1:Q2{Q2|Q1:fZO2Q2{O4S3;Q2|Q1:Q2aO2Q2zQ1:Q2{Q2|Q1:fRO2Q2{O4S3<O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfGO1O2S3=Q2{O4Q2|Q1:faO2S3>Q2zQ1:Q2{Q2|Q1:fWO2Q2{O4S3?O4Q2|Q1:feO2S3@Q2zQ1:Q2zQ1:Q2{Q2|Q1:f[O2Q2{O4S3AQ2|Q1:fNO2Q2zQ1:Q2{Q2|Q1:fSO2Q2{O4S3BO4O4Q2|Q1:fgO2S3CQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:f]O2Q2{O4S3DQ2|Q1:f_O2S3EQ2zQ1:Q2{Q2|Q1:fUO2Q2{O4S3FO4Q2|Q1:fcO2S3GQ2zQ1:Q2zQ1:Q2{Q2|Q1:fYO2Q2{O4S3HQ2|Q1:Q2VO2Q2zQ1:Q2{Q2|Q1:fQO2Q2{O4S3IO4O4O4O4fMQ2SQ19Q1JQ12Q12Q1;Q2jO1O1O1O1O2S3JfLQ2lfKQ2mQ1MO1O7Q1eQ1@Q1?O1S3KQ2|Q1?Q2tO2S3LO2Q1EQ3Kg00i4S3MQ1MQ2kO2Q3LO3dQ1eQ2Hg00j6S3NO2S3OQ1EQ2Hg00jVS3PQ2tO1Q3NO3dQ1eQ1@g00kVS3Qg00l6S3RQ1DO2S3SO1S3TQ2|Q3Sg00lbS3UQ3RQ1DQ2xQ1KO4O2S3VO2Q1EQ3Tg00mBS3WQ2tO1Q3VO3dg00n3S3XQ1:Q1:g00oNS3Yg010VS3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3IQ2}Q2{O4Q3GQ3HO4Q3CQ2zQ1:Q3DQ2|Q1:Q2dfFO1O2Q3FO4S3[O4Q2|Q1:fiO2S3\Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q3EQ2{O4S3]Q3>Q3?O4S3^Q3@Q2zQ1:Q3AQ2|Q1:Q2SQ19fJO2S3_O2Q3BO4O4S3`O4S3aQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfHO1O2S3bQ2{O4Q30Q31O4Q32Q2zQ1:Q33Q2~Q34O4O4S3cQ35Q2zQ1:Q39Q3:Q2zQ1:Q3;Q2|Q1:f0O2S3dQ3<O4O4O4O4fNQ3JfMQ2lfLQ2mQ1MO1O7O2i2?1tpB012?Q2[Q2\fOQ2eO3Q2Vf0O5Q1aQ1:g011]S3eQ2aQ2dfGO1O2Q1:Q1EQ1:f0Q2SQ19g0139S3fQ1>Q1HQ1FQ19Q3_O2S3gQ1FQ19Q2dfHO1O2S3hO2O2O2S3iO3pB012>Q1eQ1:Q2SQ19Q3fQ1>Q1HQ1FQ19Q2aO2Q1FQ19Q2dfGO1O2O2O2O2S3jO2g013`S3kQ1>Q19g014KS3lg0153S3mg015_S3nQ2aO1Q3nQ2dfGO1O1O3O3S3og016GS3pQ2aQ2dfGO1O2O6Q1EQ1:Q3oQ3jQ1:eO3Q2_Q1MQ2`fifhfgfffbfaf^f]f\f[fZfYfXfWfVfUQ3_fNfMfLfJfIfGfFQ2bQ1HQ1HfJfHO2S3qQ1UO2Q1UO2OIQ2zQ1:Q3aQ2lQ2zQ1:Q3cQ35Q2zQ1:Q39Q3:Q2zQ1:Q3;Q2|Q1:Q2SQ19Q1IQ1FQ19fPO2S3rfEO2O2O2Q3<O4O4O4S3sO4fNQ3JfMQ2lfLQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q1;Q1;Q12Q12Q12Q12Q1;Q12Q1;Q1;Q12Q12Q12Q12Q12Q1;Q17O1O1O1O1O1S3tO1S3uO1O1O1O1S3vO1O1O1O1O1O1O1O1S3wO1O1O1O1O1O1O1O1S3xQ2sQ1>Q3xO2O3S3yg017cS3zQ3mQ2nQ1=Q2wQ2sQ1=Q1JQ3wO1O2O3Q2nQ1=Q1JQ1;Q12Q1;Q13O1O1S3{O1S3|O1S3}Q2sQ1=Q1JQ3vO1O2O3Q2nQ1=Q1UQ2sQ1=Q1JQ3tO1O2O3S3~O4S40Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3IQ2|Q1:Q3iO2Q2{O4Q3GQ3HO4Q3CQ3[O4Q3\Q3`O4Q2lQ3sO4fNQ2SQ19Q1JQ12Q12Q12Q1;Q2iO1S41O1O1O1O1O2S42fMQ2lfLQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q3yO2S43O2Q1EQ3KQ3MQ1MQ3JO2Q43O3dQ3OQ1EQ2HQ3PQ3yO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ40Q1KO4O2S44O2Q1EQ3TQ3WQ3yO1Q44O3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3<Q3dQ2{O4Q3:Q3;O4Q35Q2zQ1:Q36Q3=Q38O4S45O4Q2|Q1:fjO2S46Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q37Q2{O4S47Q30Q31O4S48Q32Q2zQ1:Q33Q2|Q1:Q2SQ19fKO2S49O2S4:Q34O4O4S4;O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfIO1O2S4<Q2{O4Q3GQ3HO4S4=Q3CQ2zQ1:Q3DQ2}Q3FO4O4Q3\Q2zQ1:Q3^Q3@Q2zQ1:Q3AQ2|Q1:Q2SQ19Q1IQ1FQ19fQO2S4>fFO2S4?O2S4@O2Q3BO4S4AO4S4BO4S4CO4fOQ42fNQ2lfMQ2mQ1MO1O7O2pB012?Q3kQ1>Q19Q3lQ3mQ3nQ3_O1Q3nQ2dfHO1O1O3O3Q3if0O5Q1aQ1DfJQ1Dg018OS4DQ1MQ2`fjfifhfgfcfbf_f^f]f\f[fZfYfXfWfVQ49fOfNfMfKfJfHfGQ2bQ1HQ1HfKfIO2S4EQ1UO2Q1UO2OIS4FQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3<Q2|Q1:Q2SQ19Q3fQ1>Q1Hf0Q1FQ19Q2dfIO1O2O2O2O2O2Q2{O4Q3:Q3;O4Q35Q45O4Q46Q4;O4Q2lQ4CO4fOQ42fNQ2lfMQ2mQ1MO1O7O3pB0120Q1aQ1DfHQ1DQ4DQ1MQ4FQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3<Q2|Q1:Q2SQ19Q3fQ1>Q1HfKf0O2O2O2O2Q2{O4Q3:Q3;O4Q35Q45O4Q46Q4;O4Q2lQ4CO4fOQ42fNQ2lfMQ2mQ1MO1O7O3pB0120Q1aQ1DQ3qQ1DQ4DQ1MQ4FQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3<Q2|Q1:Q2SQ19f0O2S4GO2S4HQ2{O4Q3:Q3;O4Q35Q45O4Q46Q4;O4Q2lQ4CO4fOQ42fNQ2lfMQ2mQ1MO1O7O3pB0120Q1aQ1:Q2RfOQ3_O2Q1:Q1EQ1:f0Q2SQ19Q1IQ3rfKO2O2S4IO3pB012>S4JQ1aQ1:Q2SQ19Q1IQ2UfJO2O2S4KQ4JQ1eQ1:Q4KO2Q2SQ19Q1IQ2UQ3gO2O2Q2ZfJQ2UO2O6Q2[Q2\fOQ3_O3S4LQ2^fOQ3_O2O6Q1EQ1:Q4LQ4KQ1:eO3Q2_Q1MQ4FQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3<Q2|Q1:Q2SQ19Q4EO2O2Q2{O4Q3:Q3;O4Q35Q45O4Q46Q4;O4S4MQ2lQ4CO4fOQ42fNQ2lfMQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q3|O1S4NO1O1O1O1S4OO1O1O1O1O1O1O1O1S4PO1O1O1O1O1O1O1O1S4QQ2sQ1>Q4QO2O3S4RQ2uQ2\Q2nQ1=Q1JQ12Q3{O1S4SO1S4TQ2sQ1=Q1JQ4PO1O2O3Q2nQ1=Q4TQ2sQ1=Q1JQ4OO1O2O3Q2nQ1=Q3}Q2sQ1=Q3}O2O3S4UO4S4VQ1KQ2yQ2zQ1:Q4MQ2lQ2zQ1:Q2zQ1:Q4=Q3CQ2zQ1:Q3DQ2|Q1:Q4IO2Q3FO4O4Q3\Q4BO4O4fOQ2SQ19Q1JQ12Q12Q1;Q41O1O1O1O1O2S4WfNQ2lfMQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q4RO2S4XO2Q1EQ3KQ3MQ1MQ42O2Q4XO3dQ3OQ1EQ2HQ3PQ4RO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ4VQ1KO4O2S4YO2Q1EQ3TQ3WQ4RO1Q4YO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3BQ2|Q1:Q2SQ19Q1HfLfJO2S4ZO2S4[O2Q2{O4Q3@Q3AO4Q3\Q2zQ1:Q3]Q3bQ3?O4S4\O4Q2|Q1:fkO2S4]Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q3>Q2{O4S4^Q3GQ3HO4Q3CQ2zQ1:Q3DQ2|Q1:Q2SQ19fLO2S4_O2S4`Q3FO4O4S4aO4S4bQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfJO1O2S4cQ2{O4Q3:Q3;O4S4dQ35Q2zQ1:Q36Q3dQ38O4O4Q46Q2zQ1:Q48Q32Q2zQ1:Q33Q2|Q1:Q2SQ19Q1IQ1FQ19fRO2fGO2O2O2Q34O4S4eO4S4fO4O4fPQ4WfOQ2lfNQ2mQ1MO1O7O2pB012?Q2[Q2\fPQ49O3Q4If0O5Q1aQ1DfHQ1DQ4DQ1MQ2`fkfjfifhfdfcf`f_f^f]f\f[fZfYfXfWQ4_fPfOfNfLfKfIfHQ2bQ1HQ4ZQ1UO2Q1UO2OIS4gQ2yQ2zQ1:Q4bQ2lQ2zQ1:Q2zQ1:Q4dQ35Q2zQ1:Q36Q2|Q1:Q2SQ19Q1If0fLO2O2O2Q38O4O4Q46Q4fO4O4fPQ4WfOQ2lfNQ2mQ1MO1O7O3pB0120Q2_Q1MQ4FQ2zQ1:Q4MQ2lQ2zQ1:Q2zQ1:Q4=Q3CQ2zQ1:Q3DQ2|Q1:Q2SQ19Q1IfHfKO2O2O2Q3FO4O4S4hQ3\Q4BO4O4fOQ4WfNQ2lfMQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q12Q12Q1;Q1;Q1;Q12Q12Q12Q1;Q1;Q1;Q1;Q1;Q1YO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1O1O1O1O1S4pO1O1O1O1O1O1O1O1S4qO1O1O1O1O1O1O1O1S4rQ2sQ1>Q4rO2O3S4sg019aS4tQ2\Q2nQ1=Q1JQ12Q1<O1S4uO1S4vQ2sQ1=Q1JQ4qO1O2O3Q2nQ1=Q2vQ2sQ1=Q1JQ4pO1O2O3Q2nQ11Q4SO1S4wQ1JQ4oO1S4xQ2sQ4wQ4xO2O3S4yO4S4zQ1KQ2yQ2zQ1:Q4MQ2lQ2zQ1:Q4hQ3\Q2zQ1:Q2zQ1:Q3]Q2|Q1:Q2SQ19Q1IQ4?g01:MS4{Q14O1S4|O2O2S4}O2Q3?O4Q3@Q4AO4O4O4fOQ2SQ19Q1JQ12Q12Q12Q12Q12Q1;Q2hO1S4~O1S50O1S51O1O1O1O1O2S52fNQ2lfMQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q4sO2S53O2Q1EQ3KQ3MQ1MQ4WO2Q53O3dQ3OQ1EQ2HQ3PQ4sO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ4zQ1KO4O2S54O2Q1EQ3TQ3WQ4sO1Q54O3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q4bQ2lQ2zQ1:Q2zQ1:Q4dQ35Q2zQ1:Q36Q2|Q1:Q2SQ19Q1IfIfLO2O2O2Q38O4O4S55Q46Q2zQ1:Q2zQ1:Q47Q3dQ31O4Q32Q4eO4O4O4fPQ52fOQ2lfNQ2mQ1MO1O7O2pB012?Q2[Q2\Q4@Q3kQ4wQ19Q4yO3O3S56Q4}g01:kS57Q1:Q56Q2SQ19Q1IQ1FQ19Q4@O2Q4|O2O2Q4}g01;IS58Q4@Q4wQ4yO3g01<gS59Q4?Q4|O2O6O5Q1aQ1DfLQ1DQ4DQ1MQ4gQ2yQ2zQ1:Q4bQ2lQ2zQ1:Q55Q46Q2zQ1:Q2zQ1:Q47Q2|Q1:Q2SQ19Q1IQ1If0fGO2S5:Q4|O2O2O2Q31O4Q32Q2zQ1:Q33Q2|Q1:Q2SQ19Q5:O2O2Q34O4O4O4O4fPQ52fOQ2lfNQ2mQ1MO1O7O3pB0120Q1eQ1DQ1HQ1HfJfKO2fHO2S5;O2Q1EQ1Df4Q5;O3S5<eQ5<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1Dg01>JS5=Q1|g01>jS5>g01?VS5?Q1Dg01@?S5@Q1Dg01@hS5AQ1DQ4{Q13O1O2S5Bg01AIS5CQ1Dg01B2S5Dg01BQS5EO1O2S5FO3Q5CQ1DQ5EO2S5GO3S5Hg01C0S5IO2Q1{Q1|O1O3S5JQ1}Q1|O1g01C\S5KQ1DQ1~Q1Df2O2S5Lf1Q1~Q1Df3O2S5MO4S5NQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>g01D:S5Og01DaS5PQ1Dg01EDS5QQ1DQ2=Q1DQ12Q13O1O2S5RQ2=Q1DQ1;Q13O1O2S5SO3S5TQ2:Q1DQ1KO2S5UO3S5VO4Q2?O7Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q5OQ5QQ1DQ5TQ2:Q1DQ4|O2O3O4Q2?O7O8Q2GQ2JpB2122pB2123pB2124pB0125i2@4__x2pB012@i2A4__x3pB012AQ1DQ1DQ1DQ1EQ1Df0Q1HQ1If1f2O2S5WQ1KO2S5XO3Q1EQ1Df1Q1IQ1If2f3O2S5YQ4|O2O3pB1000pB1125pB112@pB112Af0fLfRfPfIO4pB2126i2B7__sat32pB212Bi2C7__sat33pB212Ci2D7__sat34pB212Di2E7__sat35pB212EpB212=Q1EQ1DfJQ1IQ1IfLfFO2Q4|O2O3g01EgS5ZQ1DfKQ1DQ4DQ1MQ2`flfkfjfifefdfaf`f_f^f]f\f[fZfYfXQ2SQ19fMO2S5[fQfPfOfMfLfJfIQ2bQ1HQ1HfMfKO2S5\Q1UO2S5]Q1UO2OIS5^Q2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q34Q2|Q1:Q2SQ19Q5\O2O2Q2{O4Q32Q33O4Q46Q2zQ1:Q47Q4<Q31O4S5_O4Q2|Q1:flO2S5`Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q30Q2{O4S5aQ3:Q3;O4Q35Q2zQ1:Q36Q2|Q1:Q5[O2S5bQ38O4O4S5cO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfKO1O2S5dQ2{O4Q3@Q3AO4Q3\Q2zQ1:Q3]Q2|Q1:Q2SQ19Q1IfJfMO2O2O2Q3?O4O4S5eQ4]Q2zQ1:Q2zQ1:Q4^Q4HQ3HO4Q3CQ2zQ1:Q3DQ2|Q1:Q2SQ19Q1IfNfHO2O2O2Q3FO4S5fO4O4O4fQQ52fPQ2lfOQ2mQ1MO1O7O3pB0120Q2_Q1MQ4gQ2zQ1:Q4bQ2lQ2zQ1:Q55Q46Q2zQ1:Q2zQ1:Q47Q4:Q31O4Q32Q2zQ1:Q33Q2|Q1:Q2SQ19Q1IfMfGO2S5gO2O2Q34O4O4O4S5hO4fPQ52fOQ2lfNQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q1;Q12Q12Q12Q12Q1;Q1;Q1;Q1;Q12Q12Q12Q12Q12Q4kO1S5iO1O1O1S5jO1O1O1O1O1S5kO1O1O1O1O1O1O1O1S5lO1O1O1O1O1O1O1O1S5mQ2sQ1>Q5mO2O3S5nQ4tQ2\Q2nQ1=Q2wQ2sQ1=Q1JQ5lO1O2O3Q2nQ1=Q2wQ2sQ1=Q1JQ5kO1O2O3Q2nQ4wQ1JQ5jO1S5oQ2sQ4wQ5oO2O3S5pO4S5qQ1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3BQ2|Q1:Q2SQ19Q1IQ4ZQ4{Q16O1S5rO2O2S5sO2Q2{O4Q3@Q3AO4Q3\Q4\O4Q4]Q4aO4Q2lQ5hO4fPQ2SQ19Q1JQ12Q12Q1;Q51O1O1O1O1O2S5tfOQ2lfNQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q5nO2S5uO2Q1EQ3KQ3MQ1MQ52O2Q5uO3dQ3OQ1EQ2HQ3PQ5nO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ5qQ1KO4O2S5vO2Q1EQ3TQ3WQ5nO1Q5vO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q34Q3dQ2{O4Q32Q33O4Q46Q5_O4Q5`Q5cO4Q2lQ2zQ1:Q5eQ4]Q2zQ1:Q2zQ1:Q4^Q4`Q3HO4Q3CQ5fO4O4S5wO4fQQ5tfPQ2lfOQ2mQ1MO1O7O2pB012?Q2[Q2\Q4[Q3kQ4wQ19Q5pO3O3S5xQ5sQ57Q1:Q5xQ2SQ19Q1IQ1FQ19Q4[O2Q5rO2O2Q5sQ58Q4[Q4wQ5pO3Q59Q4ZQ5rO2O6O5Q1aQ1:g01FCQ5sQ1FQ11Q3{O1S5yQ2nQ5yQ1KQ2sQ5yQ1KO2O3S5zO2O2Q1:Q1EQ1:f0Q2SQ19g01G_S5{Q1FQ19Q2SQ19Q1IQ5\Q5rO2S5|O2S5}O2S5~Q1KO2O2S60O3pB012>Q1eQ1:Q2SQ19Q5{Q1FQ19Q5sO2Q1KO2O2S61O2Q2[g01H?S62Q5sg01HkS63Q5yQ19Q5zO3S64O3S65g01IVQ5sQ5zO2O6Q1EQ1:Q65Q61Q1:eO3Q2_Q1MQ5^Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q34Q2|Q1:Q5}O2Q2{O4Q32Q33O4Q46Q5_O4Q5`Q5cO4Q2lQ5wO4fQQ5tfPQ2lfOQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q1;Q12Q1;Q12Q1;Q1;Q1;Q1;Q1;Q15O1O1O1O1S66O1O1O1O1O1O1O1O1S67O1O1O1O1O1O1O1O1S68Q2sQ1>Q68O2O3S69g01K4S6:Q62Q2nQ1=Q2wQ2sQ1=Q1JQ67O1O2O3Q2nQ1=Q2wQ2sQ1=Q1JQ66O1O2O3Q5zO4S6;Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q34Q2|Q1:Q60O2Q2{O4Q32Q33O4Q46Q5_O4Q5`Q5cO4Q2lQ5wO4fQQ2SQ19Q1JQ12Q12Q12Q1;Q50O1S6<O1O1O1O1O2S6=fPQ2lfOQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q69O2S6>O2Q1EQ3KQ3MQ1MQ5tO2Q6>O3dQ3OQ1EQ2HQ3PQ69O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ6;Q1KO4O2S6?O2Q1EQ3TQ3WQ69O1Q6?O3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3FQ3dQ2{O4Q3CQ3DO4Q4]Q2zQ1:Q4^Q4cQ3HO4S6@O4Q2|Q1:fmO2S6AQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q3GQ2{O4S6BQ3@Q3AO4Q3\Q2zQ1:Q3]Q2|Q1:Q2SQ19fNO2S6CO2S6DQ3?O4O4S6EO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfLO1O2S6FQ2{O4Q32Q33O4Q46Q2zQ1:Q47Q2|Q1:Q2SQ19Q1IfKfNO2O2S6GO2Q31O4O4Q5`Q2zQ1:Q2zQ1:Q5aQ5bQ3;O4Q35Q2zQ1:Q36Q2|Q1:Q2SQ19Q1IfOfIO2O2O2Q38O4O4O4S6HO4fRQ6=fQQ2lfPQ2mQ1MO1O7O2pB012?Q2[Q62Q5}Q64O3Q60f0O5Q1aQ1DQ5|Q1DQ4DQ1MQ2`fmflfkfjfffefbfaf`f_f^f]f\f[fZfYQ6CfRfQfPfNfMfKfJQ2bQ1HQ1HfNfLO2S6IQ1UO2S6JQ1UO2OIS6KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3FQ2|Q1:Q2SQ19Q5{f0Q1KO2O2O2Q2{O4Q3CQ3DO4Q4]Q6@O4Q6AQ6EO4Q2lQ6HO4fRQ6=fQQ2lfPQ2mQ1MO1O7O3pB0120Q1aQ1DQ2bQ5|Q1QQ1RQ1KO2O2Q1DQ4DQ1MQ6KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3FQ4HQ2{O4Q3CQ3DO4Q4]Q6@O4Q6AQ6EO4Q2lQ6HO4fRQ6=fQQ2lfPQ2mQ1MO1O7O3pB0120Q1eQ1DQ1HQ1HfLfMO2fJO2S6LO2Q1EQ1Df6Q6LO3S6MeS6NQ6MQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q5KQ1DQ5Lf1Q2OQ1DO1O4S6OQ21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5PQ1DQ5PQ1DQ2>Q5RO3S6PQ2:Q1DQ1UO2S6QO3Q5OQ5QQ1DQ6PQ2:Q1DQ5rO2O3S6RO4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ1EQ1DQ1HQ1Hf0f1O2S6SQ1UO2Q1IQ6SQ5rO2O3pB1125pB112@f0fQfSO2pB2126pB212BpB212CpB212DpB212EpB212=Q1EQ1DQ5]Q5|O3Q5ZQ1DQ6JQ1DQ4DQ1MQ2`fnfmflfkfgfffcfbfaf`f_f^f]f\f[fZQ2SQ19fOO2S6TfSfRfQfOfNfLfKQ2bQ1HQ1HfOfMO2Q1UO2Q1UO2S6UOIS6VQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q38Q2|Q1:Q2SQ19Q2bf0Q1UO2O2O2Q2{O4Q35Q36O4Q5`Q2zQ1:Q5aQ5dQ3;O4S6WO4Q2|Q1:fnO2S6XQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q3:Q2{O4S6YQ32Q33O4Q46Q2zQ1:Q47Q2|Q1:Q6TO2S6ZQ31O4O4S6[O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2dfMO1O2S6\Q2{O4Q3CQ3DO4Q4]Q2zQ1:Q4^Q2|Q1:Q2SQ19Q1IfLfOO2S6]O2S6^O2Q3HO4S6_O4Q6AQ2zQ1:Q2zQ1:Q6BQ6DQ3AO4Q3\Q2zQ1:Q3]Q2|Q1:Q2SQ19Q1IfPfJO2O2O2Q3?O4O4S6`O4S6aO4fSQ6=fRQ2lfQQ2mQ1MO1O7O3pB0120Q1aQ1:Q3eQ5[Q6GO2Q1:Q1EQ1:f0Q2SQ19Q3fQ1>Q1HQ1FQ19Q6CO2S6bQ1FQ19Q6^O2S6cO2O2O2S6dO3pB012>Q1eQ1:Q2SQ19Q3fQ1>Q1HQ1FQ19Q5[O2Q1FQ19Q6GO2O2O2O2S6eO2Q3kQ1>Q19Q3lQ3mQ3nQ5[O1Q3nQ6GO1O3O3S6fQ3pQ5[Q6GO2O6Q1EQ1:Q6fQ6eQ1:eO3Q2_Q1MQ6VQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q38Q2|Q1:Q2SQ19Q6UO2O2Q2{O4Q35Q36O4Q5`Q6WO4Q6XQ6[O4S6gQ2lQ6aO4fSQ6=fRQ2lfQQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q1;Q1;Q1;Q12Q12Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q1;Q1;Q18O1S6hO1O1O1S6iO1O1O1O1O1S6jO1O1O1S6kO1O1O1O1O1S6lO1O1O1O1O1O1O1O1S6mQ2sQ1>Q6mO2O3S6nQ3zQ3mQ2nQ1=Q1UQ2sQ1=Q1JQ6lO1O2O3Q2nQ1=Q4vQ2sQ1=Q1JQ6jO1O2O3S6oQ2nQ1=Q4TQ2sQ1=Q1JQ6iO1O2O3S6pO4S6qQ1KQ2yQ2zQ1:Q6gQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q6dO2Q2{O4Q3CQ3DO4Q4]Q6_O4Q6AQ6`O4O4fSQ2SQ19Q1JQ12Q12Q1;Q6<O1O1O1O1O2S6rfRQ2lfQQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q6nO2S6sO2Q1EQ3KQ3MQ1MQ6=O2Q6sO3dQ3OQ1EQ2HQ3PQ6nO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ6qQ1KO4O2S6tO2Q1EQ3TQ3WQ6nO1Q6tO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3?Q2|Q1:Q2SQ19Q2bQ1HQ1HfPfNO2Q1UO2Q1UO2S6uO2O2Q2{O4Q3\Q3]O4Q6AQ2zQ1:Q6BQ6FQ3AO4O4Q2|Q1:foO2S6vQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q3@Q2{O4S6wQ3CQ3DO4Q4]Q2zQ1:Q4^Q2|Q1:Q2SQ19fPO2S6xO2S6yQ3HO4O4O4S6zQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q3dQ2{O4Q35Q36O4Q5`Q2zQ1:Q5aQ2|Q1:Q2SQ19Q1IfMfPO2S6{O2S6|O2Q3;O4S6}O4Q6XQ2zQ1:Q2zQ1:Q6YQ6ZQ33O4Q46Q2zQ1:Q47Q2|Q1:Q2SQ19Q1IfQfKO2O2O2Q31O4O4S6~O4O4fTQ6rfSQ2lfRQ2mQ1MO1O7O2pB012?Q3kQ1>Q19Q3lQ3mQ3nQ6CO1Q3nQ6^O1O3O3Q6df0O5Q1aQ1DfNQ1DQ4DQ1MQ2`fofnfmflfhfgfdfcfbfaf`f_f^f]f\f[Q6xfTfSfRfPfOfMfLQ6uOIS70Q2yQ2zQ1:Q6zQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19Q3fQ1>Q1Hf0Q1FQ19Q6|O2O2O2O2O2Q2{O4Q35Q36O4Q5`Q6}O4Q6XQ6~O4O4fTQ6rfSQ2lfRQ2mQ1MO1O7O3pB0120Q1aQ1DQ6]Q1DQ4DQ1MQ70Q2yQ2zQ1:Q6zQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19Q3fQ1>Q1HfOf0O2O2O2O2Q2{O4Q35Q36O4Q5`Q6}O4Q6XQ6~O4O4fTQ6rfSQ2lfRQ2mQ1MO1O7O3pB0120Q1aQ1DQ1HfNQ6]O2S71Q1DQ4DQ1MQ70Q2yQ2zQ1:Q6zQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q4HQ2{O4S72Q35Q36O4Q5`Q6}O4Q6XQ6~O4O4fTQ6rfSQ2lfRQ2mQ1MO1O7O3pB0120Q1eQ1DQ1HQ1HfNfOO2fLO2S73O2Q1EQ1Df8Q73O3S74eS75Q74Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5JQ1}Q1|O1Q5KQ1DQ5KQ1DQ1~Q1Df4O2S76f2Q2OQ1DO1O4S77f1Q5MO4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q5OQ5PQ1DQ5PQ1DQ5RQ2=Q1DQ14O2S78O3Q5SO3O4Q2?O7S79Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q5OQ5PQ1DQ5RQ5QQ1DQ5SQ78O3O3O4Q2?O7S7:O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012Ai2F4__x4pB012FQ1DQ1DQ1DQ1DQ1EQ1Df0Q1HQ1Hf1f3O2f2O2O3S7;Q1EQ1Df1Q1Hf2Q1If3f4O2S7<O2S7=O3pB1000pB1125pB112@pB112ApB112Ff0fUfRfTf>f5O5pB2126pB212BpB212CpB212DpB212EpB212=Q1EQ1Df8Q71O3Q5ZQ1Df9Q1DQ4DQ1MQ2`fpfofnfmfifhfefdfcfbfaf`f_f^f]f\Q2SQ19fQO2S7>fUfTfSfQfPfNfMQ2bQ1HQ1HfQfOO2Q1UO2Q1UO2S7?OIQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q31Q2|Q1:Q2SQ19Q7?O2O2Q2{O4Q46Q47O4Q6XQ2zQ1:Q6YQ6\Q33O4O4Q2|Q1:fpO2S7@Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q32Q2{O4S7AQ35Q36O4Q5`Q2zQ1:Q5aQ2|Q1:Q7>O2Q3;O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q72Q3\Q3]O4Q6AQ2zQ1:Q6BQ2|Q1:Q2SQ19Q1IfNfQO2O2O2Q3AO4O4Q6vQ2zQ1:Q2zQ1:Q6wQ6yQ3DO4Q4]Q2zQ1:Q4^Q2|Q1:Q2SQ19Q1IfRfLO2O2O2Q3HO4O4O4O4fUQ6rfTQ2lfSQ2mQ1MO1O7O3pB0120g01K`S7BQ1MfRQ1HfPQ1OO2S7CQ1IQ1HfOfPO2S7DQ1OO2Q1\Q5DQ5EO1fFQ1eQ1DQ1HQ7DfMO2S7EO2Q1EQ1Df9Q7EO3S7FeS7GQ7FQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1{Q1|O1Q1}Q1|O1Q2OQ1DO1Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q2;O4Q2?O7Q2GQ2JpB2122pB2123pB2124Q1PQ1\Q1\O2S7Hf0pB2126pB212BpB212CpB212DpB212ES7IpB212=Q7GQ7Fg01M<S7JQ1PQ1IQ1\g01MgS7KQ5DQ5EO1O1S7LO2S7MQ1IQ1HfPfQO2S7NQ1OO2S7OO2Q1PQ1IQ1\Q1JQ13O1O2S7PQ7OO2g01NGS7QQ1DQ1DQ1PQ1Df0i2G1xpB012GQ1PQ1DQ1Dg01NlQ1Pf1f0O2S7RO1i2H1ypB012HpB012GS7SQ7MQ7Pg01OJS7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ1DQ1DQ1eQ1Dg01P0Q1DQ1Dg01PSQ1If1f0O2O4O2i2I1mpB012Ii2J1npB012JS7UQ1\Q1\Q1eQ1DQ1\O2S7VQ7LQ1JQ13O1g01Q7S7Wg01Q\S7XQ1DQ1DQ1DQ7KQ7KQ1Df0pB012GQ1Df0pB012GQ7XQ1eQ1DQ7Kf0O1O2pB012GS7YQ5DQ5EO1Q1JQ13O1Q1eQ1DQ1JQ13O1O2S7ZO<S7[OBS7\Q7OQ7OQ1eQ1DQ7OO2O<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ5CQ1DQ5DQ5DQ5EO1O1S7]O2S7^Q5?Q1DQ5FQ5GO3S7_O3S7`Q5IO2Q1{Q1|O1O3S7aQ1}Q1|O1Q5KQ1DQ5KQ1DQ2OQ1DO1f2Q5MO4f1Q2OQ1DO1O4S7bQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q2=Q1DQ3{O2S7cO4Q2?O7S7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ5RQ7cO3Q2<Q2>O4Q2?O7S7eQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2;Q2:Q1DQ1JQ13O1O2S7fO3Q2<Q5QQ1DQ6PQ2:Q1DQ1OO2S7gO3S7hO4Q2?O7S7iO8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012AQ1DQ1DQ1DQ1PQ1\f2O2S7jQ1PQ5Yf1O2S7kQ1PQ7PQ1IQ1Hf2f3O2S7lQ1OO2S7mO2pB1000pB1000pB1125pB112@pB112Af0fSfVfUfCfHO5pB2126pB212BpB212CpB212DpB212EO4pB212=O9Q1EQ2Hg01R;S7nQ1MfRg01S;S7oQ1IQ7CQ1\O2O1Q5DQ5EO1O4Q2IO3Q1eQ1DQ1HQ7NfNO2S7pO2Q1EQ1Df:Q7pO3S7qeQ7qQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2>Q2:Q1DQ4{Q1;Q13O1O1S7rO2O3S7sQ5OQ5QQ1DQ5PQ1DQ2>Q7gO3S7tQ2;O3O4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125S7uQ1DQ1EQ1DQ1If0Q7rO2S7vQ1IQ1Hf0Q1OO2S7wQ1\O2O3pB1125S7xf0fWO1pB2126pB212BpB212CpB212DpB212EpB212=Q1EQ1DQ1IfQQ7rO2Q1IQ1HfQQ1OO2Q1\O2O3Q1aQ1DQ1IQ1HfRQ1OO2Q1\O2Q1DQ1EQ2HQ7nQ1MfUQ7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1IfRQ7rO2S7yf0O6Q1EQ2HQ7nQ1MfTQ7oQ7yO1Q5DQ5EO1O4Q2IO3Q1aQ1:g01TKS7zQ2SQ19fSO2S7{g01UgS7|Q4wQ2nQ4wQ1JQ1;Q4nO1S7}O1S7~Q2sQ4wQ7~O2O3S80O2S81O2Q1:Q1EQ1@Q1CO1S82Q2HQ82Q7nQ1MfVf0Q5DQ5EO1O4Q2|Q1Cg01VOS83fVf0g01WSS84Q5DQ5EO1Q1FQ1Ag01XPS85Q19g01Y9S86Q1AQ2dfPO1O4O2O2S87O3O2Q2CQ1CO1S88n0100000020100Q2|Q1CQ83fVQ2SQ19Q1IfTQ7rO2S89O2S8:g01YWS8;Q2dfPO1O1S8<O3S8=O2S8>O3pB012>S8?Q1aQ1:Q2SQ19Q1IfSQ81O2O2Q8?Q1aQ1}Q1BO1S8@Q8;Q2dfOO1O1S8AQ8@Q1EQ82Q2HQ82Q7nQ1MfVQ8:Q5DQ5EO1O4Q2|Q1CQ83fVQ8:f0O3O2Q88n0100000020000Q8>O3i2K1lpB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0Q8>Q88n0100000020100Q8>O3pB012>Q1eQ82Q2|Q1CQ83fUQ2SQ19Q1IfSQ7rO2O2S8BQ8AO3O2S8CO2Q7nQ1MfUQ8BQ5DQ5EO1O4f0O6Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ2dfOO1O4O2O2S8Dg01ZhS8EQ2dfOO1O1O6Q2SQ19Q1IQ1FQ19Q7{O2Q81O2O2Q59fSQ81O2O6g01\ES8FQ19Q7{Q3kQ4wQ19Q80O3S8GO3S8Hg01\jS8IQ7{Q4wQ80O3O6Q1EQ82g01^IS8JQ1MfUQ8HQ5DQ5EO1Q8DO5S8KQ8CO3eQ1EQ82Q8KQ8CQ82eO3Q2_Q1MQ2`fsfrfqfpflfkfhfgfffefdfcfbfaf`f_Q2SQ19fTO2S8LfXfWfVfTfSfQfPQ2bQ1HQ1HfTfRO2Q1UO2Q1UO2S8MOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q3AQ2|Q1:Q2SQ19Q8MO2O2Q2{O4Q6AQ6BO4Q2|Q1:fqO2S8NQ2zQ1:Q2zQ1:Q2{Q3CQ2{O4S8OQ2|Q1:Q2dfPO1O2Q3]O4O4Q2|Q1:fsO2S8PQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q3\Q2{O4S8QQ4]Q4^O4Q6vQ2zQ1:Q6wQ2|Q1:Q8LO2S8RQ3DO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19f=O2O2Q2{O4Q5`Q5aO4Q7@Q2zQ1:Q7AQ2|Q1:Q2SQ19Q1IfQfTO2O2O2Q36O4O4Q2|Q1:frO2S8SQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q35Q2{O4S8TQ2|Q1:Q7{O2Q47O4Q6XQ2zQ1:Q6YQ2|Q1:Q2SQ19Q1IfUfOO2O2O2Q33O4O4O4O4S8UfXQ6rfWQ2lfVQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q1;Q12Q12Q12Q1;Q12Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q4jO1S8VO1S8WO1O1S8XO1S8YO1O1O1S8ZO1O1S8[O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8\Q2sQ1>Q8\O2O3S8]g01_iS8^g01`US8_Q2nQ1=Q3}Q2sQ1=Q1JQ8[O1O2O3Q2nQ1=Q1JQ1;Q1<O1S8`O1S8aQ2sQ1=Q1JQ8YO1O2O3S8bQ80O4S8cQ1KQ2yQ8UfXQ2SQ19Q1JQ12Q12Q12Q12Q1;Q4~O1S8dO1S8eO1O1O1O1O2S8ffWQ2lQ8=Q2mQ1MO1O7S8gQ1eQ3KQ2|Q1?Q8]O2S8hO2Q1EQ3KQ3MQ1MQ6rO2Q8hO3dQ3OQ1EQ2HQ3PQ8]O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ8cQ1KO4O2S8iO2Q1EQ3TQ3WQ8]O1Q8iO3dg01aAS8jQ1MQ2mQ1MO1fVQ8FQ19Q8LQ8GO3Q5DQ5EO1Q87Q8=Q1CQ3YQ3Qg01bdS8kQ1CO2S8lQ3UQ8kQ1Cg01cMS8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q33Q2|Q1:Q2SQ19Q2bQ1HQ1HfUfSO2Q1UO2Q1UO2S8nO2O2Q2{O4Q6XQ6YO4Q8SQ2zQ1:Q8TQ2|Q1:Q2dfQO1O2Q47O4O4Q2|Q1:ftO2S8oQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q46Q2{O4Q5`Q5aO4Q7@Q2zQ1:Q7AQ2|Q1:Q2SQ19fUO2S8pO2Q36O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19f>O2O2Q2{O4Q6AQ6BO4Q8NQ2zQ1:Q8OQ2|Q1:Q2SQ19Q1IfRfUO2O2O2Q3]O4O4Q8PQ2zQ1:Q2zQ1:Q8QQ8RQ4^O4Q6vQ2zQ1:Q6wQ2|Q1:Q2SQ19Q1IfVfPO2O2O2Q3DO4O4O4O4S8qfYQ8FQ19Q6rQ2SQ19Q1KO2S8rO3fXQ2lO5f0O4O2pB012GQ3YQ3ZQ8gO2S8sf0g01d6S8tQ8sO1O;Q1aQ8@Q5=Q1Bg01ePS8ufPO1Q1{Q1BO1S8vO3S8wQ8@Q4DQ1MQ2`ftfsfrfqfmflfifhfgfffefdfcfbfaf`Q8pfYfXfWfUfTfRfQQ8nOIQ2yQ8qfYQ8ffXQ2lQ83fWQ2SQ19Q1IfUQ7rO2S8xO2f0O3Q2mQ1MO1O7O3pB012Kg01fiS8yQ1MfVQ7oQ89O1S8zQ8wfKf1O6Q1LQ1MQ83fVQ8zQ8wO3O2Q1eQ1DQ1HQ1HfTfUO2fRO2S8{O2Q1EQ1Df>Q8{O3S8|eQ8|Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ7aQ1}Q1|O1Q5KQ1DQ5KQ1DQ5KQ1DQ5Lf2Q2OQ1DO1O4f2Q2OQ1DO1O4f1Q2OQ1DO1O4S8}Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q2=Q1DQ15O2S8~O4Q2?O7S90Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ8~Q6QO3S91Q2<Q2>O4Q2?O7S92Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q7sO4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@S93Q1DQ1DQ2MQ1PQ1If2Q1UO2S94f1O2S95Q1PQ1\Q1If2Q7rO2O2pB1000pB1000pB1125pB112@S96f0fYf[fIfOO4pB2126pB212BpB212CpB212DpB212EpB212=Q1PQ1\Q8xO2Q1eQ1DQ1HQ1HfUfVO2fSO2S97O2Q1EQ1Df?Q97O3S98eQ98Q7JQ1PQ1IQ1IfWQ7rO2S99Q7LO2S9:Q1TO2Q1PQ1IQ99Q1JQ13O1O2S9;Q1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ9:Q9;Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQ99Q99Q1eQ1DQ99O2S9<Q7LQ1JQ13O1Q7[OBQ1TQ1TQ1eQ1DQ1TO2S9=O<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ5CQ1DQ5DQ7]O1S9>O2S9?Q7`O3S9@Q5IO2Q1{Q1|O1O3S9AQ1}Q1|O1Q5KQ1DQ5KQ1DQ2OQ1DO1f3Q5MO4f1Q5KQ1DQ5Lf3Q2OQ1DO1O4S9BO4S9CQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q2=Q1DQ1<O2S9DO4Q2?O7S9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2>Q9DO3Q2<Q7cO4Q2?O7S9FQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ7cQ7fO3Q2<Q2DQ1DQ2EQ19O3S9GO4Q2?O7S9HQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ7sQ7fO3Q2<Q9GO4Q2?O7O8S9IO8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012AS9JQ1DQ1DQ1DQ2MQ1PQ5Wf3O2S9KQ1PQ1If4Q1JQ13O1O2Q1TO2S9LQ1PQ1IQ1If3Q7rO2Q1JQ13O1O2Q1TO2pB1000pB1000pB1000pB1125pB112@pB112AS9Mf0f[fYf\fIfNfQO6pB2126pB212BpB212CpB212DpB212EO4pB212=Q1PQ1IQ1IfVQ7rO2S9NQ7LO2Q1TO2eQ1PQ1IQ9NQ7Kg01hDS9OQ1BQ5=Q1BQ8ufRO1Q8vO3O2O1O2Q1TO2S9PeQ9PQ9<g01hdS9QQ1EQ1DQ99Q99O3O1Q2CQ3QQ1DQ1DO2S9RO1S9SQ1@Q9RO1S9Tg01j7S9UQ1IfYQ7rO2S9VQ7KQ9OQ1BQ5=Q1BQ8ufUO1Q8vO3O2O1S9WfYg01kTS9XQ2|Q1DQ7rO2Q2|Q1DQ4{Q12Q13O1O1S9YO2S9ZQ2CQ1DO1Q2CQ1DO1Q9SO5S9[f3f2g01lhS9\Q1EQ1DQ9VQ9VO3Q1^Q1EQ1DQ1IQ9VQ9WO2S9]Q1IfYQ9YO2O3S9^Q1^Q1oQ1^Q1oQ1oO2S9_O2S9`O2f1Q9\Q9^Q9`Q57Q1DQ1IQ9VQ1JQ13O1O2S9aQ9aQ1IfYQ1IQ7rQ1JQ13O1O2S9bO2S9cg01mCS9dQ1DQ1DQ1DQ1If0Q1JQ13O1O2pB012?S9eQ9VQ9Vf1O6g01m`S9fQ1DQ9cQ9ag01n<S9gfYQ7rQ1JQ13O1O3O4O6Q9\Q1oQ9_g01n_S9hQ9\Q1oQ1oQ9hQ9hO4O4S9iO4O4g01o;S9jfYQ9VQ9]Q9[O4eO7g020NS9kQ9VQ9WfYQ9[O4g021eS9lQ1Mf\Q1HfZQ1OO2S9mQ1IQ1HfYfZO2Q1OO2S9nQ7oQ1IfZQ7rO2O1S9oQ5=Q1BQ8ufVO1Q8vO3S9pfPO7Q1NQ1MQ83f\Q9oQ9pO3Q9mQ9nO4Q83f]Q7oQ1If[Q7rO2O1Q5=Q1BQ8ufWO1Q8vO3O3Q1CQ1eQ1Cf0O2S9qQ1EQ1Cf0Q83f^Q7oQ1If\Q7rO2O1Q5=Q1BQ8ufXO1Q8vO3O3O3g023>Q1Mf_Q1If]Q7rO2S9rQ5=Q1BQ8ufYO1Q8vO3S9sQ1eQ1DQ1HQ1Hf\f]O2fZO2S9tO2Q1EQ1DfFQ9tO3S9ueS9vQ9uQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ93Q96f0fafcfQfWO4pB2126pB212BpB212CpB212DpB212EpB212=Q9vQ9uQ7JQ1PQ1IQ1If^Q7rO2S9wQ7LO2S9xQ1TO2Q1PQ1IQ9wQ1JQ13O1O2S9yQ1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ9xQ9yQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQ9wQ9wQ1eQ1DQ9wO2Q7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ9JQ9Mf0fbf`fcfPfUfXO6pB2126pB212BpB212CpB212DpB212EO4pB212=Q1PQ1IQ9rQ7KQ9OQ1BQ9sO2O1O2Q1TO2eO6g024_S9zQ1MQ83f_Q7oQ9rO1Q9sO3Q9rQ9sO4Q1aQ1CQ83f`Q7oQ9wO1Q5=Q1BQ8ufZO1Q8vO3S9{O3Q1CQ9zQ1Mf0Q1If_Q7rO2S9|Q5=Q1BQ8uf[O1Q8vO3O4i2L1opB012Lf0f2f1O6Q9zQ1Mf2Q9wQ9{O4Q1eQ1DQ1HQ1Hf^f_O2f\O2S9}O2Q1EQ1DfHQ9}O3S9~eQ9~Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ7tQ5OQ7sO4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125Q1DQ1EQ1DQ7wQ7vO3pB1125f0feO1pB2126pB212BpB212CpB212DpB212EpB212=Q1EQ1DQ1Hf_Q1OO2Q9|O3Q1aQ1DQ1If`Q7rO2Q1DQ9zQ1Mf5f0Q5=Q1BQ8uf]O1Q8vO3O4pB0120f1Q1Hf`Q1OO2S:0f0O6Q9zQ1Mf4Q:0Q5=Q1BQ8uf\O1Q8vO3O4Q7BQ1Mf5Q1HfaQ1OO2S:1Q1IQ1Hf`faO2S:2Q1OO2Q1JQ13O1Q7]f6Q1eQ1DQ1HQ:2f^O2S:3O2Q1EQ1DfJQ:3O3S:4eS:5Q:4Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1{Q1|O1Q1}Q1|O1Q2OQ1DO1Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q7fO4Q2?O7Q2GQ2JpB2122pB2123pB2124Q1PQ1\Q1JQ13O1O2f0pB2126pB212BpB212CpB212DpB212EpB212=Q:5Q:4Q7JQ1PQ1IQ1JQ13O1Q7KQ7]O1S:6O2S:7Q1IQ1HfafbO2S:8Q1OO2S:9O2Q1PQ1IQ1JQ13O1Q1RO2S::Q:9O2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ:7Q::Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQ1JQ13O1Q1JQ13O1Q7ZQ:6Q1RQ7WQ7XQ1DQ1DQ1DQ7KQ7KQ1Df0pB012GQ1Df0pB012GQ7YQ7]Q1RQ1eQ1DQ1RO2S:;O<S:<OBQ:9Q:9Q1eQ1DQ:9O2O<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ7aQ1}Q1|O1Q7bQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7eQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ7fQ2EO3Q2<Q7hO4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012AQ1DQ1DQ1DQ7jQ7kQ1PQ::Q7mO2pB1000pB1000pB1125pB112@pB112Af0fdfgfffTfYO5pB2126pB212BpB212CpB212DpB212EO4pB212=O9Q1EQ2HQ7nQ1Mf5Q7oQ1IQ:1Q1JQ13O1O2O1Q7]O4Q2IO3Q1eQ1DQ1HQ:8f_O2S:=O2Q1EQ1DfKQ:=O3S:>eQ:>Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2>Q2:Q1DQ9YO2O3S:?Q5OQ5QQ1DQ7tQ7fO3S:@O4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125Q1DQ1EQ1DQ1If0Q9YO2S:AQ1IQ7wQ1JQ13O1O2S:BO3pB1125f0fhO1pB2126pB212BpB212CpB212DpB212EpB212=Q1EQ1DQ1IfbQ9YO2Q1IQ1HfbQ1OO2Q1JQ13O1O2O3Q1aQ1DQ1IQ1HfcQ1OO2Q1JQ13O1O2Q1DQ1EQ2HQ7nQ1Mf8Q7of0O1Q7]O4Q2IO3pB0120f1Q1IfcQ9YO2S:Cf0O6Q1EQ2HQ7nQ1Mf7Q7oQ:CO1Q7]O4Q2IO3Q1aQ1:Q7zQ2SQ19fdO2S:DQ7|Q4wQ2nQ4wQ1JQ12Q1;Q4mO1O1O1S:EQ2sQ4wQ:EO2O3S:FO2S:GO2Q1:Q1EQ82Q2HQ82Q7nQ1Mf9f0Q7]O4Q2|Q1CQ83f9f0Q84Q7]Q1FQ11Q16O1S:HQ85Q19Q86Q:HQ2SQ19Q2bQ1HQ1HfefcO2Q1UO2Q1UO2S:IO2S:JO4O2O2S:KO3O2Q88n0100000020100Q2|Q1CQ83f9Q2SQ19Q1IfeQ9YO2S:LO2S:Mg0265S:NQ:JO1O3S:OO2S:PO3pB012>S:QQ1aQ1:Q2SQ19Q1IfdQ:GO2O2Q:QQ1aQ8@Q:NQ2SQ19Q2bQ1HQ1HfdfbO2Q1UO2Q1UO2O2S:RO1S:SQ8@Q1EQ82Q2HQ82Q7nQ1Mf9Q:MQ7]O4Q2|Q1CQ83f9Q:Mf0O3O2Q88n0100000020000Q:PO3pB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0Q:PQ88n0100000020100Q:PO3pB012>Q1eQ82Q2|Q1CQ83f8Q2SQ19Q1IfdQ9YO2O2S:TQ:SO3O2S:UO2Q7nQ1Mf8Q:TQ7]O4f0O6Q84Q7]Q1FQ:HQ85Q19Q86Q:HQ:RO4O2O2S:Vg027FQ:RO1O6Q2SQ19Q1IQ1FQ19Q:DO2S:WQ:GO2O2Q59fdQ:GO2O6Q8FQ19Q:DQ3kQ4wQ19Q:FO3S:XO3S:YQ8IQ:DQ4wQ:FO3O6Q1EQ82Q8JQ1Mf8Q:YQ7]Q:VO5S:ZQ:UO3eQ1EQ82Q:ZQ:UQ82eO3Q2_Q1MQ2`p+01Ep+01Dp+01Cp+01Bf}f|fyfxfwfvfuftfsfrfqfpQ2SQ19feO2S:[fifhfgfefdfbfaQ:IOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q5`Q2{O4Q2|Q1:Q:JO2Q2{O4Q2|Q1:f~O2S:\Q2zQ1:Q2{Q8oQ2{O4S:]O4Q2|Q1:p+01CO2S:^Q2zQ1:Q2zQ1:Q2{Q2|Q1:fxO2Q2{O4S:_Q2|Q1:Q2dfaO1O2Q2zQ1:Q2{Q7@Q2{O4S:`O4O4Q2|Q1:p+01EO2S:aQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:fzO2Q2{O4S:bQ2|Q1:f|O2S:cQ2zQ1:Q2{Q8SQ2{O4S:dO4Q2|Q1:p+01AO2S:eQ2zQ1:Q2zQ1:Q2{Q2|Q1:fvO2Q2{O4S:fQ2|Q1:Q:[O2S:gQ2zQ1:Q2{Q6XQ2{O4S:hO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q6DQ2{O4Q2|Q1:f}O2S:iQ2zQ1:Q2{Q8PQ2{O4S:jO4Q2|Q1:p+01BO2S:kQ2zQ1:Q2zQ1:Q2{Q2|Q1:fwO2Q2{O4S:lQ2|Q1:Q2SQ19Q1IfbfeO2O2O2Q2zQ1:Q2{Q6vQ2{O4S:mO4O4Q2|Q1:p+01DO2S:nQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:fyO2Q2{O4S:oQ2|Q1:Q:DO2S:pQ2zQ1:Q2{Q8NQ2{O4S:qO4Q2|Q1:p+01@O2S:rQ2zQ1:Q2zQ1:Q2{Q2|Q1:fuO2Q2{O4S:sQ2|Q1:Q2SQ19Q1Ifff`O2O2O2Q2zQ1:Q2{Q6AQ2{O4S:tO4O4O4O4S:ufiQ8ffhQ2lf9Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q12Q1;Q12Q1;Q1;Q12Q1;Q1;Q1;Q8WO1O1O1S:vO1O1O1O1O1S:wO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S:xQ2sQ1>Q:xO2O3S:yQ8^g028cQ2nQ1=Q3}Q2sQ1=Q1JQ:wO1O2O3Q2nQ1=Q2wQ2sQ1=Q1JQ:vO1O2O3Q:FO4S:zQ1KQ2yQ:ufiQ2SQ19Q1JQ12Q12Q1;Q8eO1O1O1O1S:{O2S:|fhQ2lQ:OQ2mQ1MO1O7S:}Q1eQ3KQ2|Q1?Q:yO2S:~O2Q1EQ3KQ3MQ1MQ8fO2Q:~O3dQ3OQ1EQ2HQ3PQ:yO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ:zQ1KO4O2S;0O2Q1EQ3TQ3WQ:yO1Q;0O3dQ8jQ1MQ2mQ1MO1f9Q8FQ19Q:[Q:XO3Q7]Q:KQ:OQ1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q:tQ2|Q1:Q2SQ19Q2bQ1HQ1HfffdO2Q1UO2Q1UO2O2O2Q2{O4Q:rQ:sO4Q:nQ2zQ1:Q:oQ2|Q1:Q2dfbO1O2Q:qO4O4Q2|Q1:p+01FO2S;1Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:f{O2Q2{O4S;2Q:iQ:jO4Q:kQ2zQ1:Q:lQ2|Q1:Q2SQ19ffO2O2S;3Q:mO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q6ZQ2{O4Q:\Q:]O4Q:^Q2zQ1:Q:_Q2|Q1:Q2SQ19Q1IfcffO2O2O2Q:`O4O4Q:aQ2zQ1:Q2zQ1:Q:bQ:gQ:dO4Q:eQ2zQ1:Q:fQ2|Q1:Q2SQ19Q1IfgfaO2O2O2Q:hO4O4O4O4fjQ8FQ19Q8fQ8rO3fiQ2lO5f0O4O2pB012GQ3YQ3ZQ:}O2S;4f0Q8tQ;4O1O;Q8yQ1Mf9Q7oQ:LO1S;5Q:NQ2dQ:IO1O1S;6f@f1O6Q1LQ1MQ83f9Q;5Q;6O3O2Q1eQ1DQ1HQ1HfeffO2fcO2S;7O2Q1EQ1DfOQ;7O3S;8eQ;8Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ7aQ1}Q1|O1Q8}Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q90Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q92Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q:?O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ2MQ95Q1PQ1\Q1If2Q9YO2O2pB1000pB1000pB1125pB112@f0fjflfZf`O4pB2126pB212BpB212CpB212DpB212EpB212=Q1PQ1\Q1IffQ9YO2O2Q1aQ7XQ7]Q7XQ1PQ1IQ1IfhQ9YO2S;9Q7Kf0O1O2Q1TO2pB012JQ1eQ1DQ1HQ1HfffgO2fdO2S;:O2Q1EQ1DfPQ;:O3S;;eQ;;Q7JQ1PQ1IQ;9Q:6O2S;<Q1TO2Q1PQ1IQ;9Q1RO2S;=Q1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ;<Q;=Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQ;9Q;9Q1eQ1DQ;9O2S;>Q:6Q1RQ:<OBQ1TQ1TQ9=O<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ9AQ1}Q1|O1Q9CQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9FQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9HQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ:?Q2EO3S;?Q2<Q9GO4Q2?O7O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012AQ1DQ1DQ1DQ2MQ9KQ9LQ1PQ1IQ1If3Q9YO2Q1RO2Q1TO2pB1000pB1000pB1000pB1125pB112@pB112Af0flfjfmfZf_fbO6pB2126pB212BpB212CpB212DpB212EO4pB212=Q1PQ1IQ1IfgQ9YO2S;@Q:6O2Q1TO2eQ9OQ1BQ:NQ2dQ2bQ1HQ1HfgfeO2Q1UO2Q1UO2O1S;AO1O2S;Bg029OQ;AO1O6Q1PQ1IQ;@Q7KQ;BO1O2Q1TO2S;CeQ;CQ;>Q9QQ1EQ1DQ;9Q;9O3O1Q9SQ9TQ9UQ1IfjQ9YO2S;DQ7KQ9OQ1BQ:NQ2dQ2bQ1HQ1HfjfhO2Q1UO2Q1UO2O1O1O2O1S;EfjQ9XQ9ZQ2|Q1DQ1\O2S;FQ2CQ1DO1Q2CQ1DO1Q9SO5S;Gf3f2Q9\Q1EQ1DQ;DQ;DO3Q1^Q1EQ1DQ1IQ;DQ;EO2S;HQ1IfjQ1\O2O3S;IQ9`O2f1Q9\Q;IQ9`Q57Q1DQ1IQ;DQ1RO2S;JQ;JQ1IfjQ1IQ9YQ1RO2O2S;KQ9dQ1DQ1DQ1DQ1If0Q1RO2pB012?Q;DQ;Df1O6Q9fQ1DQ;KQ;JQ9gfjQ9YQ1RO3O4O6Q9iO4O4Q9jfjQ;DQ;HQ;GO4eO7Q9kQ;DQ;EfjQ;GO4g02:gQ8@Q5=Q1BQ8ufgO1Q8vO3O2Q8@Q7Zg02<=Q8@Q1HflQ1OO2f0Q7KQ9OQ1Bf0O2O1Q1JQ13O1O5g02=QS;LQ1MfAQ1IfmQ9YO2S;MQ:NQ2dQ2bQ1HQ1HfmfkO2Q1UO2Q1UO2O1O1S;NQ1RQ1HfmQ1OO2S;Of1Q1JQ13O1Q:;g02?5S;PQ1PQ1\Q;MO2S;QQ1^Q1PQ1IQ;MQ7KQ9OQ1BQ;NO2O1O2S;RQ1TO2S;SQ9jfmQ;MQ;RQ;GO4S;TO2S;Uf2O3Q;PQ;SQ;Tg02?PS;VQ;QQ;Uf2O3O3f0f<Q1eQ1DQ1HQ1HflfmO2fjO2S;WO2Q1EQ1DfVQ;WO3S;XeQ;Xg02?kS;YQ9OQ1BQ:NQ2dQ2bQ1HQ1HfnflO2Q1UO2Q1UO2O1O1S;ZO2S;[O1Q1PQ1\Q7KQ;[O1O2g02@PS;\Q1HQ1HfofmO2Q1UO2S;]Q1UO2Q1PQ1\Q;]O2Q1PQ1\Q1UO2S;^Q1PQ1\Q2bQ1HQ1HfqfoO2Q1UO2Q1UO2S;_O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1g02AAS;`Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ:@Q2<Q:?O4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ;?Q2<Q7tO4Q2?O7O7Q2GQ2JpB2122pB2123pB2124pB0125Q1Dg02AeS;aQ1PQ:BQ:AO2Q1PQ1IQ:AQ1RO2Q7wO2O2pB1125f0fuO1pB2126pB212BpB212CpB212DpB212Ei2M7__sat36pB212Mi2N4cstrpB212NpB212=O>Q9zQ1MQ83fAQ7oQ;MO1Q;NO3Q;Of1O4Q9lQ1MfBQ1HfnQ1OO2S;bQ1IQ1HfmfnO2Q1OO2S;cQ7oQ1IfnQ9YO2O1S;dQ;ZfCO7Q1NQ1MQ83fBQ;dQ;ZO3Q;bQ;cO4Q83fCQ7oQ1IfoQ9YO2O1Q:NQ2dQ2bQ;]Q1UO2O1O1O3Q1CQ9qQ1EQ1Cf0Q83fDQ7oQ1IfpQ9YO2O1Q:NQ2dQ2bQ1HQ1HfpfnO2Q1UO2Q1UO2O1O1O3O3Q2_Q1MQ2`p+01Qp+01Pp+01Op+01Np+01Jp+01Ip+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|Q2SQ19fqO2S;efuftfsfqfpfnfmQ;_OIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q:_Q2|Q1:Q2SQ19Q;_O2O2Q2{O4Q2|Q1:p+01KO2S;fQ2zQ1:Q2{Q:eQ2{O4S;gO4Q2|Q1:p+01OO2S;hQ2zQ1:Q2zQ1:Q2{Q:aQ2{O4S;iQ2|Q1:Q2dfmO1O2Q2zQ1:Q2{Q:cQ2{O4S;jO4O4Q2|Q1:p+01QO2S;kQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+01GO2Q2{O4S;lQ2|Q1:p+01IO2S;mQ2zQ1:Q2{Q:\Q2{O4S;nO4Q2|Q1:p+01MO2S;oQ2zQ1:Q2zQ1:Q2{Q:^Q2{O4S;pQ2|Q1:Q;eO2S;qQ:bO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fZO2S;rO2Q2{O4Q2|Q1:p+01JO2S;sQ2zQ1:Q2{Q:rQ2{O4S;tO4Q2|Q1:p+01NO2S;uQ2zQ1:Q2zQ1:Q2{Q:nQ2{O4S;vQ2|Q1:Q2SQ19Q1IfnfqO2O2O2Q;2O4O4Q2|Q1:p+01PO2S;wQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;1Q2{O4S;xQ2|Q1:Q2SQ19fpO2O2Q2zQ1:Q2{Q:iQ2{O4S;yO4Q2|Q1:p+01LO2S;zQ2zQ1:Q2zQ1:Q2{Q:kQ2{O4S;{Q2|Q1:Q2SQ19Q1IfrflO2O2O2Q:oO4O4O4O4S;|fuQ:|ftQ2lf1Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q3uO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S;}Q2sQ1>Q;}O2O3S;~g02B?S<0g02BkQ3~Q2nQ1=Q1\Q2sQ1=Q1_O2O3Q2nQ11Q3|O1S<1Q1JQ12Q12Q4uO1S<2O1S<3O1S<4Q2sQ<1Q<4O2O3S<5O4S<6Q1KQ2yQ;|fuQ2HQ1:g02C]S<7Q19Q;rQ2SQ19Q1\O2S<8O3S<9Q2SQ19Q1JQ12Q12Q1;Q1;Q1;Q12Q1;Q2gO1S<:O1S<;O1S<<O1S<=O1O1O1O1S<>O2S<?Q2SQ19Q1JQ12Q12Q12Q1;Q8dO1S<@O1O1O1O1S<AO2S<Bn0100000020000S<CftQ2lf1Q2mQ1MO1O7Q1eQ3KQ2|Q1?Q;~O2S<DO2Q1EQ3KQ3MQ1MQ:|O2Q<DO3dQ3OQ1EQ2HQ3PQ;~O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ<6Q1KO4O2S<EO2Q1EQ3TQ3WQ;~O1Q<EO3dg02DJS<FQ1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q:oQ2|Q1:Q2SQ19Q2bQ1HQ1HfrfpO2Q1UO2Q1UO2O2O2Q2{O4Q;zQ;{O4Q;wQ2zQ1:Q;xQ2|Q1:Q2dfnO1O2Q;yO4O4Q2|Q1:p+01RO2S<GQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+01HO2Q2{O4S<HQ;sQ;tO4Q;uQ2zQ1:Q;vQ2|Q1:Q2SQ19frO2O2Q;2O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19f[O2S<IO2Q2{O4Q;fQ;gO4Q;hQ2zQ1:Q;iQ2|Q1:Q2SQ19Q1IfofrO2O2O2Q;jO4O4Q;kQ2zQ1:Q2zQ1:Q;lQ;qQ;nO4Q;oQ2zQ1:Q;pQ2|Q1:Q2SQ19Q1IfsfmO2O2O2Q:bO4O4O4O4fvf0fuQ2lf2Q2mQ1MO1O7O2pB012HQ2HQ1:Q<7Q19Q;rg02EeS<JO3Q8FQ19Q:|Q3kQ<1Q19Q<5O3O3Q8FQ19Q:|Q8rO3n0100000020101Q<Cg02FJS<KQ<9Q:{Q<>Q<AQ1KQ<1Q<5Q1eQ1DQ<>O2Q1eQ1DQ<AO2O9O4Q<9Q2HQ1eQ2Hf0O2S<LQ1EQ2HQ<7Q19Q<IQ<8O3f0O3Q2HQ1EQ2HQ<7Q19Q2SQ19f]O2Q<8O3f0O3Q4DQ1MQ2`p+01Up+01Tp+01Sp+01Rp+01Np+01Mp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01AQ2SQ19fuO2S<MfyfxfwfuftfrfqQ2bQ1HQ1HfufsO2Q1UO2Q1UO2S<NOIQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;jQ2|Q1:Q2SQ19Q<NO2O2Q2{O4Q;hQ;iO4Q2|Q1:p+01SO2S<OQ2zQ1:Q2zQ1:Q2{Q;mQ2{O4S<PQ2|Q1:Q2dfqO1O2Q;gO4O4Q2|Q1:p+01UO2S<QQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;fQ2{O4S<RQ;oQ;pO4Q;kQ2zQ1:Q;lQ2|Q1:Q<MO2Q;nO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19f^O2S<SO2Q2{O4Q;uQ;vO4Q<GQ2zQ1:Q<HQ2|Q1:Q2SQ19Q1IfrfuO2O2O2Q;tO4O4Q2|Q1:p+01TO2S<TQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;sQ2{O4S<UQ2|Q1:Q2SQ19ftO2O2Q;{O4Q;wQ2zQ1:Q;xQ2|Q1:Q2SQ19Q1IfvfpO2O2O2Q;yO4O4O4O4fyQ2HQ1:f1Q<?Q<Bn0100000020000fxQ2lf5Q2mQ1MO1O7O3i2O2KRpB112Of1Q1EQ2HQ<7Q19Q2SQ19f\O2Q<8O3S<VQ2IO3Q7VQ1EQ1DQ1\Q1FQ19Q<8O2S<WO3S<XdS<YQ<XQ1aQ1DQ<WQ1DQ1EQ2Hg02GiS<ZQ1FQ19Q2SQ19f_O2O2S<[f0O2S<\Q2IO3pB0120f1Q1\f0O6Q1EQ2HQ<ZQ1FQ19Q<SO2Q1\O2S<]Q2IO3Q5ZQ1DQ<[Q1DQ1EQ2HQ<Zf0Q1\O2S<^Q2IO3pB0120f0f_g02HFf_g02Ijf_Q1eQ1DQ1HQ1HfufvO2fsO2S<_O2Q1EQ1Df_Q<_O3S<`eQ<`Q;\Q1HQ1HfwfuO2Q1UO2S<aQ1UO2Q1PQ1\Q<aO2Q;^Q1PQ1\Q2bQ1HQ1HfyfwO2Q1UO2Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ5@Q1DQ5BQ5CQ1DQ5DQ9>O1S<bO2S<cO3S<dQ5?Q1DQ7^Q5GO3S<eO3Q5IO2S<fQ5=Q1|Q5>Q5?Q1DQ<cQ5?Q1DQ9?Q5GO3S<gO3Q5IO2S<hQ1{Q1|O1O3S<iO3S<jQ1}Q1|O1Q5KQ1DQ5KQ1DQ5KQ1DQ76f5Q2OQ1DO1O4S<kf5Q5MO4S<lf1Q5KQ1DQ5KQ1DQ1~Q1Df5O2S<mf2Q2OQ1DO1O4f5Q2OQ1DO1O4O4S<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q5OQ5PQ1DQ5PQ1DQ7cQ2=Q1DQ1;Q14O1S<oO2S<pO3Q9DO3S<qO4Q2?O7S<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ<qQ2AQ2DQ1DQ2EQ11Q1YO1O3S<sO4Q2?O7S<tQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ<pQ9DO3Q2<Q7cO4Q2?O7S<uQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ91Q2<Q<pO4Q2?O7S<vQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q2@Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q2AQ9GO4Q2?O7O7S<wO8O8S<xO8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012Fi2P4__x5pB012PS<yQ1DQ1DQ1DQ1DQ1DQ1EQ1Df0Q1HQ1Hf2f4O2f1O2O3S<zQ1VQ1HQ1Hf3f5O2f2O2S<{Q1[O2S<|Q1PQ1If6f3O2f4O2S<}Q1PQ1If6Q1UO2S<~f7O2S=0Q1^Q1PQ1\f4O2S=1Q1Vf4Q1TO2O2pB1000pB1000S=2pB1000pB1000pB1125pB112@pB112ApB112FpB112PS=3f0f}f{f|fzfff6fnfofqO9pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O2S=4O6Q1EQ2HQ<Zf_Q1\O2S=5Q2IO3Q1DQ1DQ1^Q1EQ2HQ<Zf1f0O2S=6Q2IO3Q1EQ1Df2f1O3S=7pB1000S=8Q1EQ1Df1f0O3S=9Q1EQ2HQ<Zf2f1O2S=:Q2IO3S=;pB1000Q=;Q1EQ1Df3f2O3S=<pB1000g02KBf1f0O2f1n2001000000120000000pB012IpB012JQ1DQ1DQ=8pB112IpB112Jf0faQ1\f1O3S==Q1EQ1DfaQ1\O3S=>Q1aQ1:Q7zQ<JQ7|Q4wQ2nQ4wQ1\Q2sQ4wQ1\O2O3S=?O2S=@O2Q1:Q1EQ1:f0Q<8O3pB012>S=AQ1aQ1:Q2SQ19Q1IQ1\Q=@O2O2Q=AQ1eQ1:Q<8O2S=BQ2SQ19Q1IQ<WQ=@O2O2Q59Q1\Q=@O2O6Q2[Q2\Q<JQ3kQ4wQ19Q=?O3S=CO3S=DQ58Q<JQ4wQ=?O3O6Q1EQ1:Q=DQ<8Q1:eS=EO3Q2_Q1MQ2`p+01Zp+01Yp+01Xp+01Wp+01Sp+01Rp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01Ip+01Hp+01Gp+01FQ2SQ19fzO2S=Ff~f}f|fzfyfwfvQ2bQ1HQ1HfzfxO2Q1UO2Q1UO2S=GOIS=HQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;{Q2|Q1:Q2SQ19Q=GO2O2Q2{O4Q<TQ<UO4S=IQ2|Q1:p+01XO2S=JQ2zQ1:Q2zQ1:Q2{Q;uQ2{O4S=KQ2|Q1:Q2dfvO1O2Q;xO4O4Q2|Q1:p+01ZO2S=LQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;wQ2{O4S=MQ<GQ<HO4Q2|Q1:p+01VO2S=NQ2zQ1:Q2zQ1:Q2{Q;zQ2{O4S=OQ2|Q1:Q=FO2S=PQ;vO4O4S=QO4S=RQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fcO2O2Q2{O4Q<OQ<PO4Q2|Q1:p+01WO2S=SQ2zQ1:Q2zQ1:Q2{Q;oQ2{O4S=TQ2|Q1:Q2SQ19Q1IfwfzO2S=UO2S=VO2Q;iO4O4S=WQ2|Q1:p+01YO2S=XQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;hQ2{O4S=YQ2|Q1:Q2SQ19fyO2S=ZO2S=[Q;lO4Q<QQ2zQ1:Q<RQ2|Q1:Q2SQ19Q1If{fuO2O2O2Q;pO4S=\O4O4S=]O4S=^f~Q<?f}Q2lf:Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q<3O1O1O1O1O1O1S=_Q2sQ1>Q=_O2O3S=`Q4tQ2\Q2nQ1=Q4vQ2sQ1=Q4vO2O3S=aQ2nQ1=Q1\Q2sQ1=Q1\O2O3S=bQ=?O4S=cQ1KQ2yQ2zQ1:Q=RQ2lQ2zQ1:Q=WQ=XQ2zQ1:Q2zQ1:Q=YQ2|Q1:Q<8O2S=dQ;lO4Q<QQ=\O4O4O4S=ef~Q2SQ19Q1JQ12Q12Q12Q12Q12Q1;Q<:O1S=fO1S=gO1S=hO1O1O1O1S=iO2S=jf}Q2lf:Q2mQ1MO1O7Q1eQ3KQ2|Q1?Q=`O2S=kO2Q1EQ3KQ3MQ1MQ<?O2Q=kO3dQ3OQ1EQ2HQ3PQ=`O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ=cQ1KO4O2S=lO2Q1EQ3TQ3WQ=`O1Q=lO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;pQ2|Q1:Q2SQ19Q2bQ1HQ1Hf{fyO2Q1UO2S=mQ1UO2S=nO2O2Q2{O4Q<QQ<RO4S=oQ=XQ2zQ1:Q=YQ2|Q1:Q2dfwO1O2Q;lO4O4Q2|Q1:p+01[O2S=pQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q;kQ2{O4S=qQ<OQ<PO4Q=SQ2zQ1:Q=TQ2|Q1:Q2SQ19f{O2S=rO2S=sQ;iO4O4S=tO4S=uQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q:pQ2{O4Q<TQ<UO4Q=JQ2zQ1:Q=KQ2|Q1:Q2SQ19Q1Ifxf{O2S=vO2S=wO2Q;xO4O4S=xQ=LQ2zQ1:Q2zQ1:Q=MQ3dQ<HO4S=yQ=NQ2zQ1:Q=OQ2|Q1:Q2SQ19Q1If|fvO2O2O2Q;vO4S=zO4O4O4p+01@Q=jf~Q2lf;Q2mQ1MO1O7O2pB012?Q=DQ<8f0O5Q2_Q1MQ=HQ=ef~Q=jf}Q2lf:Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1S={O1O1O1O1O1O1O1O1S=|O1O1O1O1O1O1O1O1S=}Q2sQ1>Q=}O2O3S=~g02KbS>0Q2nQ1=Q1\Q2sQ1=Q1JQ=|O1O2O3Q2nQ11Q1;Q4uO1S>1O1S>2Q1JQ15O1S>3Q2sQ>2Q>3O2O3S>4O2S>5Q1KQ2yQ=ef~Q2SQ19Q1JQ12Q12Q12Q1;Q=gO1S>6O1O1O1O1S>7O2S>8f}Q2lf:Q2mQ1MO1O7Q1eQ3KQ2|Q1?Q=~O2S>9O2Q1EQ3KQ3MQ1MQ=jO2Q>9O3dQ3OQ1EQ2HQ3PQ=~O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ>5Q1KO4O2S>:O2Q1EQ3TQ3WQ=~O1Q>:O3dQ<FQ1:Q3YQ3ZQ2yQ2zQ1:Q=uQ2lQ2zQ1:Q=xQ=LQ2zQ1:Q2zQ1:Q=MQ=dQ<HO4Q=NQ=zO4O4O4p+01@f0f~Q2lf;Q2mQ1MO1O7O2pB012HQ8FQ19Q=jQ3kQ>2Q19Q>4O3O3Q>8g02LNS>;Q=iQ>7Q>2Q>4Q1eQ1DQ>7O2S><O5O4g02MhS>=Q1Mf:Q1HfzQ1OO2S>>Q5=Q1BQ8ufvO1Q8vO3S>?Q1\Q5DQ5EO1f<Q1eQ1DQ1HQ1HfyfzO2fwO2S>@O2Q1EQ1DfcQ>@O3S>AeS>BQ>AQ;\Q=mQ1UO2S>CQ1PQ1\Q=mO2Q;^Q1PQ1\Q2bQ1HQ1Hf}f{O2Q1UO2S>DQ1UO2S>EO2pB1000pB1000S>FQ7IpB212MpB212=Q>BQ>AQ7Jg02OCS>Gg02O]g02P4S>HQ1\O1Q5DQ5EO1O2S>IQ5DQ5EO1O2S>JQ1PQ1Ig02PTS>KQ1\Q1\O2S>LQ1JQ13O1O2S>MQ1JQ13O1O2S>NQ7QQ7XQ1DQ>GQ7KQ1Pg02Q1Q>IQ>MQ7TQ7XQ7XQ7XQ1DQ1DQ1Dg02QSQ7KQ7KQ7KQ1Ig02R3Q>HQ1\O1Q>LQ7WQ1DQ7XQ1DQ1DQ>HQ1Df0pB012GQ7KQ1DQ>KQ1\f0O2pB012Gg02RVQ1\Q1\Q7VO<Q5DQ5EO1Q1JQ13O1Q7ZOBQ5DQ5EO1Q1JQ13O1Q7ZO<S>Og02SCQ1\Q1\O2S>PQ;aQ1^Q1VQ1\Q1\O2S>QQ1EQ1DQ>LQ1\O3S>RO2Q1^Q7HQ>RO2O2S>SQ>LQ1DQ;\Q>DQ1UO2S>TQ1PQ1\Q>DO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01@f}O2Q1UO2S>UQ1UO2S>VO2pB1000pB1000S>WQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zp-0p-0Q1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q;`Q23Q1DO1Q24Q25Q25Q26Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2AQ2;O4Q2?O7g02SeS>XQ23Q1DO1Q24Q25Q25Q26f3O6O7Q27Q23Q1DO1Q24Q25Q25Q26Q>XQ23Q1DO1Q24Q25Q25Q26f4O6Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q5OQ2;O4Q2?O7S>YO7O7Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2>Q7fO3S>ZQ2<Q7fO4Q2?O7O8Q2GQ2JpB2122pB2123pB2124pB0125i2Q4__p1pB012Qi2R4__p2pB012Rp-0p-0Q1DQ;aQ1^Q>Qf1O2Q1^f2Q1EQ1Df0Q1\O3S>[O2O2Q1PQ1If1Q1JQ13O1O2Q1JQ13O1O2pB1000pB1125pB112QpB112Rf0Q7HQ1EQ1Df6Q1\O3f6f7O4pB2126pB212CpB212DpB212EpB212MS>\i2S7__sat37pB212Si2T3z32pB212Ti2U3H32pB212UO4pB212=Q>GQ>IQ9OQ1BQ>?O2O2eO9Q1EQ1@Q8@O1S>]g02TIS>^Q1Mf:Q7oQ1IQ>>Q1\O2O1Q5DQ5EO1O4Q2|Q8@g02UNS>_Q1BQ5DQ5EO1g02UmS>`Q1BQ>HQ1\O1Q>?O3O3O2O3Q1eQ1DQ1HQ1Hfzf{O2fxO2S>aO2Q1EQ1DfdQ>aO3S>beQ>bQ;\Q1HQ1Hf|fzO2Q1UO2S>cQ1UO2Q1PQ1\Q>cO2Q;^Q1PQ1\Q2bQ1HQ1Hf~f|O2Q1UO2S>dQ1UO2S>eO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+01CO1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1If{Q7rO2Q1IQ1Hf{Q1OO2Q1\O2O3Q1aQ1DQ1IQ1Hf|Q1OO2Q1\O2Q1DQ1EQ>]Q>^Q1Mf=Q7of0O1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8ufyO1Q8vO3S>fO2S>gO3pB0120f1Q1If|Q7rO2S>hf0O6Q1EQ>]Q>^Q1Mf<Q7oQ>hO1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8ufxO1Q8vO3O2O3Q1aQ1:Q7zQ2SQ19f}O2S>iQ81O2Q1:Q1EQ1@Q1:O1S>jQ1@Q8@Q>jQ>^Q1Mf>f0Q5DQ5EO1O4Q2|Q1:Q63Q1AQ19Q85Q19Q86Q1Ag02VKS>kf0O1O4O3S>lO2S>mQ2li2V2bsn10112G00021112V00Q2|Q1:g02WKS>nQ8ufzO1O1S>oO2S>pO3pB012>S>qQ1aQ1:Q2SQ19Q1If}Q81O2O2Q>qQ1aQ>]Q>gQ>]Q1EQ>jQ1@Q8@Q>jf0Q>mQ2ln10112G00021112V00S>rQ>pO3pB012LQ1aQ1:Q>nQ8ufyO1O1S>sQ1:Q1EQ>jQ3dQ>pO3pB012>Q1eQ>jQ2|Q1:Q>sO2S>tO2Q63Q1AQ19Q85Q19Q86Q1AQ>kQ>fO1O4O3g02X\S>uQ8ufyO1O1O6Q>^Q1Mf=Q2SQ19Q1If}Q7rO2O2Q5DQ5EO1O4f0O6Q2SQ19Q1IQ1FQ19Q>iO2S>vQ81O2O2Q59f}Q81O2O6Q8FQ19Q>iQ8GO3S>wQ8IQ>iQ4wQ80O3O6Q1EQ>jg02Z;S>xQ1Mf=Q>wQ5DQ5EO1Q8@Q>lpB012VS>yO5S>zQ>tO3eQ1EQ>jQ>zQ>tQ>jeO3Q2_Q1MQ2`p+01^p+01]p+01\p+01[p+01Wp+01Vp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01JQ2SQ19f~O2S>{p+01Cp+01Bp+01Af~f}f{fzQ>eOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;xQ2|Q1:Q2SQ19Q>eO2O2Q2{O4Q=JQ=KO4S>|Q2|Q1:p+01\O2S>}Q2zQ1:Q2zQ1:Q2{Q<GQ2{O4S>~Q2|Q1:Q2dfzO1O2Q<UO4O4Q2|Q1:p+01^O2S?0Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q<TQ2{O4S?1Q=NQ=OO4Q=LQ2zQ1:Q=MQ2|Q1:Q>{O2S?2Q<HO4O4S?3O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fgO2O2S?4Q2{O4Q=SQ=TO4S?5Q=pQ2zQ1:Q=qQ2|Q1:Q2SQ19Q1If{f~O2O2O2Q<PO4O4Q2|Q1:p+01]O2S?6Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q<OQ2{O4S?7Q=dQ<RO4Q=XQ2zQ1:Q=YQ2|Q1:Q2SQ19Q1Ip+01@fyO2O2O2Q;lO4S?8O4O4S?9O4p+01CQ>8p+01BQ2lf>Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q12Q1;Q1;Q12Q1;Q1;Q12Q7}O1O1O1O1O1S?:O1O1O1O1O1O1O1O1S?;O1O1O1O1O1O1O1O1S?<Q2sQ1>Q?<O2O3S?=g02[ZQ8_Q3NQ2nQ1=Q8aQ2sQ1=Q1JQ?;O1O2O3S?>Q2nQ1=Q3}Q2sQ1=Q1JQ?:O1O2O3Q80O5S??Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q>|Q>}Q2zQ1:Q>~Q>pQ<UO4O4Q?0Q?3O4Q2lQ?9O4p+01CQ2SQ19Q1JQ12Q12Q1;Q>6O1O1O1O1O2S?@p+01BQ2lf>Q2mQ1MO1O7S?AQ1eQ3KQ2|Q1?Q?=O2S?BO2Q1EQ3KQ3MQ1MQ>8O2Q?BO3dS?CQ3OQ1EQ2HQ3PQ?=O1Q3NO3dS?DQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ??Q1KO4O2S?EO2Q1EQ3TQ3WQ?=O1Q?EO3dS?Fg02\FS?GQ1MQ2mQ1MO1f>Q8FQ19Q>{Q8GO3Q5DQ5EO1Q>yQ>oQ1:Q3YQ8lQ3UQ8kQ1CQ8mg02]hS?HQ1=Q1:Q?>f0Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;lQ2|Q1:Q2SQ19Q>VO2O2Q2{O4Q=XQ=YO4S?IQ?6Q2zQ1:Q?7Q2|Q1:Q2df{O1O2Q<RO4O4Q2|Q1:p+01_O2S?JQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q<QQ2{O4S?KQ=SQ=TO4Q=pQ2zQ1:Q=qQ2|Q1:Q2SQ19p+01@O2S?LO2S?MQ<PO4O4S?NO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fhO2O2S?OQ2{O4Q=JQ=KO4S?PQ>}Q2zQ1:Q>~Q2|Q1:Q2SQ19Q1If|p+01@O2O2O2Q<UO4O4Q?0Q2zQ1:Q2zQ1:Q?1Q=dQ=OO4Q=LQ2zQ1:Q=MQ2|Q1:Q2SQ19Q1Ip+01AfzO2O2O2Q<HO4S?QO4O4S?RO4S?SO5p+01DQ8FQ19Q>8Q8rO3S?Tp+01CQ2lO5f?O4O2pB012GQ3YQ3ZQ?AO2S?Uf0Q8tQ?UO1O;Q1aQ1:Q2dfzO1Q1:Q4DQ1MQ2`p+01_p+01^p+01]p+01\p+01Xp+01Wp+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01KQ?Lp+01Dp+01Cp+01Bp+01@f~f|f{Q>VOIS?VQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?IQ?6Q2zQ1:Q?7Q3dQ<RO4O4Q?JQ?NO4Q2lQ?RO4p+01DQ?@p+01CQ2lf?Q2mQ1MO1O7O3pB012>Q1aQ1:g02^XS?WQ2dfzO1Q7|Q4wQ2nQ4wQ1ZQ2sQ4wQ1ZO2O3S?XO2S?YO2Q1:Q1EQ1:f0Q2SQ19Q2NQ1FQ19Q2df{O1O2S?ZQ1ZO2O2S?[O3pB012>Q1eQ1:Q2SQ19Q2NQ1FQ19Q2dfzO1O2Q1ZO2O2S?\O2Q2[g02`4S?]Q2dfzO1Q3kQ4wQ19Q?XO3S?^O3S?_g02``S?`Q2dfzO1Q4wQ?XO3O6Q1EQ1:Q?_Q?\Q1:eO3Q2_Q1MQ?VQ?Sp+01DQ?@p+01CQ2lf?Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q12Q1YO1O1O1O1O1S?aO1O1O1O1O1O1O1O1S?bO1O1O1O1O1O1O1O1S?cQ2sQ1>Q?cO2O3S?dQ4tQ?]Q2nQ1=Q8aQ2sQ1=Q1JQ?bO1O2O3Q2nQ1=Q8aQ2sQ1=Q1JQ?aO1O2O3Q?XO4S?eQ1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?IQ?6Q2zQ1:Q?7Q2|Q1:Q?[O2Q<RO4O4Q?JQ?NO4Q2lQ?RO4p+01DQ2SQ19Q1JQ12Q12Q12Q12Q1;Q=fO1S?fO1S?gO1O1O1O1O2S?hp+01CQ2lf?Q2mQ1MO1O7Q1eQ3KQ2|Q1?Q?dO2S?iO2Q1EQ3KQ3MQ1MQ?@O2Q?iO3dS?jQ3OQ1EQ2HQ3PQ?dO1Q3NO3dS?kQ1eQ3TQ2|Q3SQ3UQ3RQ1DQ?eQ1KO4O2S?lO2Q1EQ3TQ3WQ?dO1Q?lO3dS?mQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q<HQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Af~O2Q1UO2S?nQ1UO2S?oO2O2Q2{O4Q=LQ=MO4S?pQ?0Q2zQ1:Q?1Q3dQ=OO4O4Q2|Q1:p+01`O2S?qQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q=NQ2{O4S?rQ=JQ=KO4Q>}Q2zQ1:Q>~Q2|Q1:Q2SQ19p+01AO2S?sO2S?tQ<UO4O4S?uO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fiO2O2S?vQ2{O4Q=XQ=YO4S?wQ?6Q2zQ1:Q?7Q2|Q1:Q2SQ19Q1If}p+01AO2O2O2Q<RO4O4Q?JQ2zQ1:Q2zQ1:Q?KQ=dQ=TO4Q=pQ2zQ1:Q=qQ2|Q1:Q2SQ19Q1Ip+01Bf{O2O2O2Q<PO4S?xO4O4S?yO4p+01EQ?hp+01DQ2lf@Q2mQ1MO1O7O2pB012?Q2[Q?]Q2df{O1Q?^O3Q?[f0O5Q1aQ1Df{Q1DQ4DQ1MQ2`p+01`p+01_p+01^p+01]p+01Yp+01Xp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01LQ?sp+01Ep+01Dp+01Cp+01Ap+01@f}f|Q?oOIS?zQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?pQ?0Q2zQ1:Q?1Q2|Q1:Q2SQ19Q2Nf0Q1ZO2O2O2S?{Q=OO4O4Q?qQ?uO4Q2lQ?yO4p+01EQ?hp+01DQ2lf@Q2mQ1MO1O7O3pB0120Q1aQ1Df{Q1DQ4DQ1MQ?zQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?pQ?0Q2zQ1:Q?1Q4HQ=OO4O4Q?qQ?uO4Q2lQ?yO4p+01EQ?hp+01DQ2lf@Q2mQ1MO1O7O3pB0120Q1aQ1:g02b>S?|Q<8Q1FQ5yQ2nQ5yQ1cQ2sQ5yQ1cO2O3S?}O2S?~O2Q=AQ=BQ2[g02cZS@0Q<8Q63Q5yQ19Q?}O3S@1O3S@2g02dFS@3Q<8Q?}O2O6Q1EQ1:Q@2Q=EO3Q2_Q1MQ?zQ2zQ1:Q2zQ1:Q2zQ1:Q?pQ?0Q2zQ1:Q?1Q2|Q1:Q2SQ19f|O2S@4O2S@5Q=OO4O4Q?qQ?uO4Q2lQ?yO4S@6p+01EQ?hp+01DQ2lf@Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q1;Q12Q12Q12Q1;Q12Q>1O1O1O1S@7O1O1O1O1O1O1O1O1S@8O1O1O1O1O1O1O1O1S@9Q2sQ1>Q@9O2O3S@:Q6:Q@0Q2nQ1=Q4vQ2sQ1=Q1JQ@8O1O2O3Q2nQ1=Q4vQ2sQ1=Q1JQ@7O1O2O3Q?}O4S@;Q1KQ2yQ@6p+01EQ2SQ19Q1JQ12Q12Q1;Q?gO1O1O1O1O2S@<p+01DQ2lf@Q2mQ1MO1O7Q1eQ3KQ2|Q1?Q@:O2S@=O2Q1EQ3KQ3MQ1MQ?hO2Q@=O3dS@>Q3OQ1EQ2HQ3PQ@:O1Q3NO3dS@?Q1eQ3TQ2|Q3SQ3UQ3RQ1DQ@;Q1KO4O2S@@O2Q1EQ3TQ3WQ@:O1Q@@O3dS@AQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q<PQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Bp+01@O2Q1UO2S@BQ1UO2S@CO2O2Q2{O4Q=pQ=qO4Q?JQ2zQ1:Q?KQ2|Q1:Q>iO2S@DQ=TO4O4Q2|Q1:p+01aO2S@EQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q=SQ2{O4S@FQ=XQ=YO4Q?6Q2zQ1:Q?7Q2|Q1:Q2SQ19p+01BO2S@GO2S@HQ<RO4O4O4S@IQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fjO2O2Q2{O4Q=LQ=MO4Q?0Q2zQ1:Q?1Q2|Q1:Q2SQ19Q1If~p+01BO2O2O2Q=OO4O4S@JQ?qQ2zQ1:Q2zQ1:Q?rQ3dQ=KO4Q>}Q2zQ1:Q>~Q2|Q1:Q2SQ19Q1Ip+01Cf|O2O2O2Q<UO4S@KO4O4O4p+01FQ@<p+01EQ2lfAQ2mQ1MO1O7O2pB012?Q@2Q<8f0O5Q1aQ1:g02edS@LQ<8Q@4O2Q1:Q1EQ1:f0Q2SQ19g02g>S@MQ1\Q>vO2O2S@NO3pB012>Q1eQ1:Q2SQ19Q@MQ1\Q1FQ19Q@4O2O2O2S@OO2Q2[g02g[S@PQ<8Q@4O3S@Qg02hGS@RQ<8Q@4O2O6Q1EQ1:Q@QQ@OQ1:eO3Q2_Q1MQ2`p+01ap+01`p+01_p+01^p+01Zp+01Yp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01MQ@Gp+01Fp+01Ep+01Dp+01Bp+01Af~f}Q@COIQ2zQ1:Q@IQ2lQ2zQ1:Q@JQ?qQ2zQ1:Q2zQ1:Q?rQ=dQ=KO4Q>}Q@KO4O4O4p+01FQ@<p+01EQ2lfAQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q8`O1S@SO1O1O1O1S@TO1O1O1O1O1O1O1O1S@UO1O1O1O1O1O1O1O1S@VQ2sQ1>Q@VO2O3S@WQ2uQ@PQ2nQ1=Q4vQ2sQ1=Q1JQ@UO1O2O3Q2nQ1=Q4vQ2sQ1=Q1JQ@TO1O2O3Q2nQ1=Q8aQ2sQ1=Q8aO2O3S@XO4S@YQ1KQ2yQ2zQ1:Q@IQ2lQ2zQ1:Q@JQ?qQ2zQ1:Q2zQ1:Q?rQ2|Q1:Q@NO2Q=KO4Q>}Q@KO4O4O4p+01FQ2SQ19Q1JQ12Q12Q12Q1;Q?fO1S@ZO1O1O1O1O2S@[p+01EQ2lfAQ2mQ1MO1O7Q1eQ3KQ2|Q1?Q@WO2S@\O2Q1EQ3KQ3MQ1MQ@<O2Q@\O3dS@]Q3OQ1EQ2HQ3PQ@WO1Q3NO3dS@^Q1eQ3TQ2|Q3SQ3UQ3RQ1DQ@YQ1KO4O2S@_O2Q1EQ3TQ3WQ@WO1Q@_O3dS@`Q3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q<UQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Cp+01AO2Q1UO2S@aQ1UO2S@bO2O2Q2{O4Q>}Q>~O4Q?qQ2zQ1:Q?rQ?2Q=KO4O4Q2|Q1:p+01bO2S@cQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q=JQ2{O4S@dQ=LQ=MO4Q?0Q2zQ1:Q?1Q2|Q1:Q2SQ19p+01CO2S@eO2S@fQ=OO4O4O4S@gQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fkO2O2Q2{O4Q=pQ=qO4Q?JQ2zQ1:Q?KQ2|Q1:Q2SQ19Q1Ip+01@p+01CO2O2O2Q=TO4O4S@hQ@EQ2zQ1:Q2zQ1:Q@FQ3dQ=YO4Q?6Q2zQ1:Q?7Q2|Q1:Q2SQ19Q1Ip+01Df}O2O2O2Q<RO4S@iO4O4O4p+01GQ@[p+01FQ2lfBQ2mQ1MO1O7O2pB012?Q2[Q@PQ<8Q>iO3Q@Nf0O5Q1aQ1Df}Q1DQ4DQ1MQ2`p+01bp+01ap+01`p+01_p+01[p+01Zp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01NQ@ep+01Gp+01Fp+01Ep+01Cp+01Bp+01@f~Q@bOIS@jQ2yQ2zQ1:Q@gQ2lQ2zQ1:Q@hQ@EQ2zQ1:Q2zQ1:Q@FQ2|Q1:Q2SQ19Q@MQ1\f0O2O2O2Q=YO4Q?6Q@iO4O4O4p+01GQ@[p+01FQ2lfBQ2mQ1MO1O7O3pB0120Q1aQ1Df}Q1DQ4DQ1MQ@jQ2yQ2zQ1:Q@gQ2lQ2zQ1:Q@hQ@EQ2zQ1:Q2zQ1:Q@FQ4HQ=YO4Q?6Q@iO4O4O4p+01GQ@[p+01FQ2lfBQ2mQ1MO1O7O3pB0120Q7BQ1MfAQ1Hp+01BQ1OO2S@kQ1IQ1Hp+01Ap+01BO2S@lQ1OO2Q1\Q5DQ5EO1fBQ1eQ1DQ1HQ@lf~O2S@mO2Q1EQ1DfjQ@mO3S@neS@oQ@nQ;\Q@aQ1UO2S@pQ1PQ1\Q@aO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01Ep+01CO2Q1UO2S@qQ1UO2S@rO2pB1000pB1000S@sQ7IpB212MpB212=Q@oQ@nQ7JQ1PQ7MQ1IQ1Hp+01Bp+01CO2S@tQ1OO2S@uO2Q1PQ7PQ@uO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ7MQ7PQ7\Q@uQ@uQ1eQ1DQ@uO2O<Q@pQ@sQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ<cQ5?Q1DQ5@Q1DQ5BQ9?O3Q<eO3S@vO3Q5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ5KQ1DQ<kf2Q5MO4S@wf1Q5KQ1DQ2OQ1DO1f5Q5KQ1DQ<mf5Q2OQ1DO1O4S@xO4O4S@yQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2=Q1DQ8`O2S@zQ5OQ5PQ1DQ6PQ7cO3O4Q2?O7S@{Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ@zQ5OQ2;O4Q2?O7S@|Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ91Q2<Q5RO4Q2?O7S@}Q2CQ25O1Q7iO8S@~O8SA0O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1EQ1Df4Q1HQ6Sf2O2O3SA1Q1EQ1Df5Q1\O3SA2Q=1Q1PQ<~f4O2SA3Q1PQ7PQ1IQ1Hf4f5O2SA4Q1OO2O2pB1000pB1000SA5pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0fqp+01Gp+01Fp+01Ip+01Hf6f?fuf|O9pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1MfAQ7oQ1IQ@kQ1\O2O1Q5DQ5EO1O4Q2IO3Q1eQ1DQ1HQ@tp+01@O2SA6O2Q1EQ1DfkQA6O3SA7eSA8QA7Q;\Q1HQ1Hp+01Dp+01BO2Q1UO2SA9Q1UO2SA:Q1PQ1\QA9O2Q;^Q1PQ1\Q2bQ1HQ1Hp+01Fp+01DO2Q1UO2SA;Q1UO2SA<O2pB1000pB1000SA=Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+01JO1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1Ip+01CQ7rO2Q1IQ1Hp+01CQ1OO2Q1\O2O3Q1aQ1DQ1IQ1Hp+01DQ1OO2Q1\O2Q1DQ1EQ2HQ7nQ1MfDQ7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1Ip+01DQ7rO2SA>f0O6Q1EQ2HQ7nQ1MfCQ7oQA>O1Q5DQ5EO1O4Q2IO3Q1aQ1:Q7zQ2SQ19p+01EO2SA?Q81O2Q1:Q1EQ82Q2HQ82Q7nQ1MfEf0Q5DQ5EO1O4Q2|Q1CQ83fEf0Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ@GO4O2O2SA@O3O2Q88n0100000020100Q2|Q1CQ83fEQ2SQ19Q1Ip+01FQ7rO2SAAO2SABQ8;Q@GO1O3SACO2SADO3pB012>SAEQ1aQ1:Q2SQ19Q1Ip+01EQ81O2O2QAEQ1aQ8@Q8;Q?sO1SAFQ8@Q1EQ82Q2HQ82Q7nQ1MfEQABQ5DQ5EO1O4Q2|Q1CQ83fEQABf0O3O2Q88n0100000020000QADO3pB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0QADQ88n0100000020100QADO3pB012>Q1eQ82Q2|Q1CQ83fDQ2SQ19Q1Ip+01EQ7rO2O2SAGQAFO3O2SAHO2Q7nQ1MfDQAGQ5DQ5EO1O4f0O6Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ?sO4O2O2SAIQ8EQ?sO1O6Q2SQ19Q1IQ1FQ19QA?O2SAJQ81O2O2Q59p+01EQ81O2O6Q8FQ19QA?Q8GO3SAKQ8IQA?Q4wQ80O3O6Q1EQ82Q8JQ1MfDQAKQ5DQ5EO1QAIO5SALQAHO3eQ1EQ82QALQAHQ82eO3Q2_Q1MQ2`p+01ep+01dp+01cp+01bp+01^p+01]p+01Zp+01Yp+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01QQ2SQ19p+01FO2SAMp+01Jp+01Ip+01Hp+01Fp+01Ep+01Cp+01BQA<OIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q=TQ2|Q1:Q2SQ19QA<O2O2Q2{O4Q?JQ?KO4Q2|Q1:p+01cO2SANQ2zQ1:Q2zQ1:Q2{Q=XQ2{O4SAOQ@HQ=qO4O4Q2|Q1:p+01eO2SAPQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q=pQ2{O4SAQQ?6Q?7O4Q@EQ2zQ1:Q@FQ2|Q1:QAMO2SARQ=YO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fnO2O2Q2{O4Q?0Q?1O4Q@cQ2zQ1:Q@dQ2|Q1:Q2SQ19Q1Ip+01Cp+01FO2O2O2Q=MO4O4Q2|Q1:p+01dO2SASQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q=LQ2{O4SATQ@HQ>~O4Q?qQ2zQ1:Q?rQ2|Q1:Q2SQ19Q1Ip+01Gp+01AO2O2O2Q=KO4O4O4O4SAUp+01JQ@[p+01IQ2lfEQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q1;Q12Q12Q12Q1;Q12Q1;Q1;Q12Q12Q8XO1SAVO1O1O1O1O1SAWO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1SAXQ2sQ1>QAXO2O3SAYQ8^Q8_Q2nQ1=Q3}Q2sQ1=Q1JQAWO1O2O3Q2nQ1=Q4vQ2sQ1=Q1JQAVO1O2O3Q80O4SAZQ1KQ2yQAUp+01JQ2SQ19Q1JQ12Q12Q1;Q@ZO1O1O1O1O2SA[p+01IQ2lQACQ2mQ1MO1O7SA\Q1eQ3KQ2|Q1?QAYO2SA]O2Q1EQ3KQ3MQ1MQ@[O2QA]O3dSA^Q3OQ1EQ2HQ3PQAYO1Q3NO3dSA_Q1eQ3TQ2|Q3SQ3UQ3RQ1DQAZQ1KO4O2SA`O2Q1EQ3TQ3WQAYO1QA`O3dSAaQ8jQ1MQ2mQ1MO1fEQ8FQ19QAMQ8GO3Q5DQ5EO1QA@QACQ1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q=KQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Gp+01EO2Q1UO2SAbQ1UO2SAcO2O2Q2{O4Q?qQ?rO4QASQ2zQ1:QATQ@fQ>~O4O4Q2|Q1:p+01fO2SAdQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q>}Q2{O4SAeQ?0Q?1O4Q@cQ2zQ1:Q@dQ2|Q1:Q2SQ19p+01GO2SAfO2SAgQ=MO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19foO2O2Q2{O4Q?JQ?KO4QANQ2zQ1:QAOQ2|Q1:Q2SQ19Q1Ip+01Dp+01GO2O2O2Q=qO4O4QAPQ2zQ1:Q2zQ1:QAQQ@fQ?7O4Q@EQ2zQ1:Q@FQ2|Q1:Q2SQ19Q1Ip+01Hp+01BO2O2O2Q=YO4O4O4O4SAhp+01KQ8FQ19Q@[Q8rO3SAip+01JQ2lO5f0O4O2pB012GQ3YQ3ZQA\O2SAjf0Q8tQAjO1O;Q1aQ8@Q5=Q1BQ8up+01BO1Q8vO3SAkQ8@Q4DQ1MQ2`p+01fp+01ep+01dp+01cp+01_p+01^p+01[p+01Zp+01Yp+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01RQAfp+01Kp+01Jp+01Ip+01Gp+01Fp+01Dp+01CQAcOIQ2yQAhp+01KQA[p+01JQ2lQ83fFQ2SQ19Q1Ip+01GQ7rO2SAlO2f0O3Q2mQ1MO1O7O3pB012KQ8yQ1MfEQ7oQAAO1SAmQAkfOf1O6Q1LQ1MQ83fEQAmQAkO3O2Q1eQ1DQ1HQ1Hp+01Fp+01GO2p+01DO2SAnO2Q1EQ1DfoQAnO3SAoeQAoQ;\Q1HQ1Hp+01Hp+01FO2Q1UO2SApQ1UO2Q1PQ1\QApO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01Jp+01HO2Q1UO2Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ93Q96f0p+01Lp+01Nf{p+01BO4pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\QAlO2Q1eQ1DQ1HQ1Hp+01Gp+01HO2p+01EO2SAqO2Q1EQ1DfpQAqO3SAreQArQ7JQ1PQ1IQ1Ip+01IQ7rO2SAsQ7LO2SAtQ1TO2Q1PQ1IQAsQ1JQ13O1O2SAuQ1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQAtQAuQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQAsQAsQ1eQ1DQAsO2SAvQ7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<Q;\Q1HQ1Hp+01Ip+01GO2Q1UO2SAwQ1UO2Q1PQ1\QAwO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01Kp+01IO2Q1UO2Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ5CQ1DQ5DQ<bO1SAxO2SAyQ5?Q1DQ<dQ5?Q1DQ9?Q7_O3SAzO3SA{O3Q5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ<lf1Q5KQ1DQ5Lf5Q@xO4O4SA|Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ@zQ5OQ5PQ1DQ5PQ1DQ7cQ2>O3Q9DO3O4Q2?O7SA}Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q@|Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q92Q2CQ25O1Q9IO8SA~O8SB0O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1EQ1Df4Q1HQ1Hf2f0O2f1O2O3SB1QA2Q1PQ1\f3O2SB2Q1PQ<~f3O2SB3Q1PQ1If6Q1JQ13O1O2Q1TO2SB4Q1PQ1IQ1If5Q7rO2Q1JQ13O1O2Q1TO2pB1000pB1000pB1000SB5pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0fwp+01Mp+01Np+01Lp+01Of6fEf{p+01Cp+01DO:pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQ1Ip+01HQ7rO2SB6Q7LO2Q1TO2eQ1PQ1IQB6Q7KQ9OQ1BQ5=Q1BQ8up+01DO1Q8vO3O2O1O2Q1TO2SB7eQB7QAvQ9QQ1EQ1DQAsQAsO3O1Q9SQ9TQ9UQ1Ip+01KQ7rO2SB8Q7KQ9OQ1BQ5=Q1BQ8up+01GO1Q8vO3O2O1SB9p+01KQ9[f3f2Q9\Q1EQ1DQB8QB8O3Q1^Q1EQ1DQ1IQB8QB9O2SB:Q1Ip+01KQ9YO2O3SB;Q9`O2f1Q9\QB;Q9`Q57Q1DQ1IQB8Q1JQ13O1O2SB<QB<Q1Ip+01KQ9bO2SB=Q9dQ1DQ1DQ9eQB8QB8f1O6Q9fQ1DQB=QB<Q9gp+01KQ7rQ1JQ13O1O3O4O6Q9iO4O4Q9jp+01KQB8QB:Q9[O4eO7Q9kQB8QB9p+01KQ9[O4Q9lQ1MfKQ1Hp+01LQ1OO2SB>Q1IQ1Hp+01Kp+01LO2Q1OO2SB?Q7oQ1Ip+01LQ7rO2O1SB@Q5=Q1BQ8up+01HO1Q8vO3SBAfLO7Q1NQ1MQ83fKQB@QBAO3QB>QB?O4Q83fLQ7oQ1Ip+01MQ7rO2O1Q5=Q1BQ8up+01IO1Q8vO3O3Q1CQ9qQ1EQ1Cf0Q83fMQ7oQ1Ip+01NQ7rO2O1Q5=Q1BQ8up+01JO1Q8vO3O3O3Q2_Q1MQ2`p+01np+01mp+01lp+01kp+01gp+01fp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01ZQ2SQ19p+01OO2SBBp+01Sp+01Rp+01Qp+01Op+01Np+01Lp+01KQ2bQ1HQ1Hp+01Op+01MO2Q1UO2Q1UO2SBCOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q?rQ2|Q1:Q2SQ19QBCO2O2Q2{O4Q2|Q1:p+01hO2SBDQ2zQ1:Q2{Q?0Q2{O4SBEO4SBFQ2|Q1:p+01lO2SBGQ2zQ1:Q2zQ1:Q2{Q@cQ2{O4SBHQ2|Q1:Q2SQ19p+01KO2O2SBIQATO4O4Q2|Q1:p+01nO2SBJQ2zQ1:Q2zQ1:Q2zQ1:Q2{QASQ2{O4SBKQAdQAeO4Q2|Q1:p+01jO2SBLQ2zQ1:Q2zQ1:Q2{Q?qQ2{O4SBMQ2|Q1:QBBO2SBNQ@dO4O4SBOO4SBPQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fwO2SBQO2SBRQ2{O4Q2|Q1:p+01gO2SBSQ2zQ1:Q2{Q?6Q2{O4SBTO4SBUQ2|Q1:p+01kO2SBVQ2zQ1:Q2zQ1:Q2{Q@EQ2{O4SBWQ2|Q1:Q2SQ19Q1Ip+01Lp+01OO2O2O2QAOO4O4SBXQ2|Q1:p+01mO2SBYQ2zQ1:Q2zQ1:Q2zQ1:Q2{QANQ2{O4SBZQBIQAQO4Q2|Q1:p+01iO2SB[Q2zQ1:Q2zQ1:Q2{Q?JQ2{O4SB\Q2|Q1:Q2SQ19Q1Ip+01Pp+01JO2O2O2Q@FO4SB]O4O4O4p+01SQA[p+01RQ2lf1Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q4NO1O1O1O1O1O1O1SB^O1O1O1O1O1O1O1O1SB_Q2sQ1>QB_O2O3SB`Q4tQ2\Q2nQ1=Q4vQ2sQ1=Q1JQB^O1O2O3Q4UQ=?O4SBaQ1KQ2yQ2zQ1:QBPQ2lQ2zQ1:QBXQBYQ2zQ1:Q2zQ1:QBZQBNQAQO4QB[QB]O4O4O4p+01SQ2SQ19Q1JQ12Q12Q12Q12Q12Q12Q12Q1;Q2fO1O1O1O1O1O1O1O1O1O2SBbp+01RQ2lf1Q2mQ1MO1O7Q1eQ3KQ2|Q1?QB`O2SBcO2Q1EQ3KQ3MQ1MQA[O2QBcO3dSBdQ3OQ1EQ2HQ3PQB`O1Q3NO3dSBeQ1eQ3TQ2|Q3SQ3UQ3RQ1DQBaQ1KO4O2SBfO2Q1EQ3TQ3WQB`O1QBfO3dSBgQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q@FQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Pp+01NO2Q1UO2Q1UO2SBhO2SBiO2Q2{O4QB[QB\O4QBYQ2zQ1:QBZQ2|Q1:Q2SQ19p+01LO2SBjO2QAQO4O4Q2|Q1:p+01oO2SBkQ2zQ1:Q2zQ1:Q2zQ1:Q2{QAPQ2{O4SBlQBSQBTO4QBVQ2zQ1:QBWQ2|Q1:Q2SQ19p+01PO2SBmO2SBnQAOO4O4O4SBoQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19fxO2SBpO2Q2{O4QBDQBEO4QBGQ2zQ1:QBHQ2|Q1:Q2SQ19Q1Ip+01Mp+01PO2O2SBqO2QATO4O4SBrQBJQ2zQ1:Q2zQ1:QBKQ3dQAeO4QBLQ2zQ1:QBMQ2|Q1:Q2SQ19Q1Ip+01Qp+01KO2O2SBsO2Q@dO4SBtO4O4O4p+01TQBbp+01SQ2lf2Q2mQ1MO1O7O2pB012?Q2[Q2\QBBQ=CO3SBuQBBQ57Q1:QBuQ2SQ19Q1Ip+01OQ1\O2SBvO2SBwQBBQ57Q1:QBuQ2SQ19Q1IQ1FQ19QBBO2Q1\O2O2QBwQ58QBBQ4wQ=?O3Q59p+01OQ1\O2O6Q9dQ1DQ1:Q2SQ19O1SBxQBvp+01Og02icSByp+01OO1O6O6O5Q1aQ1:Q7zp+01nQ=@O2Q1:Q1EQ1:g02jDSBzQ19f0g02jiSB{Q19g02kNO2SB|O3SB}g02l3SB~p+01oO1O3pB012>Q1aQ1DQ1FQ19p+01nO2SC0Q1DQ1EQ1:QBzQ19Q4GQB{Q19Q2SQ19Q1JQ13O1O2O2SC1O3SC2QB~p+01oO1O3pB0120Q1aQ1:p+01nQ1:Q1EQ1:QBzQ19f0QC1O3SC3QB~p+01oO1O3pB012>Q1eQ1:QB~p+01nO1O2Q2SQ19QC0O2g02mJSC4p+01nO1O6Q1IQC0Q1\O2QByQC0O1O6Q8FQ19p+01nQ=CO3SC5Q8Ip+01nQ4wQ=?O3O6Q1EQ1:QBzQ19QC5QB|O3QB~p+01nO1Q1:eO3Q2_Q1MQ2`p+01op+01np+01mp+01lp+01hp+01gp+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[QBmp+01Tp+01Sp+01Rp+01Pp+01Op+01Mp+01LQBhOISC6Q2zQ1:QBoQ2lQ2zQ1:QBrQBJQ2zQ1:Q2zQ1:QBKQBnQAeO4QBLQBtO4O4O4SC7p+01TQBbp+01SQ2lf2Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q1;Q12Q12Q1;Q1;Q={O1O1O1O1O1O1O1O1SC8Q2sQ1>QC8O2O3SC9g02niQ2nQ1=Q1\Q2sQ1=Q1JQ={O1SC:O2O3Q2nQ1=Q1JQ13O1Q2sQ1=Q1JQ13O1O2O3Q=?O3SC;Q1KQ2yQC7p+01TQB~p+01oO1p+01SQ2lf2Q2mQ1MO1O7SC<Q1eQ3KQ2|Q1?QC9O2SC=O2Q1EQ3KQ3MQ1MQBbO2QC=O3dSC>Q3OQ1EQ2HQ3PQC9O1Q3NO3dSC?Q1eQ3TQ2|Q3SQ3UQ3RQ1DQC;Q1KO4O2SC@O2Q1EQ3TQ3WQC9O1QC@O3dSCAQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q@dQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Qp+01OO2Q1UO2Q1UO2SCBO2SCCO2Q2{O4QBLQBMO4QBJQ2zQ1:QBKQ2|Q1:Q2SQ19p+01MO2SCDO2QAeO4O4Q2|Q1:p+020O2SCEQ2zQ1:Q2zQ1:Q2zQ1:Q2{QAdQ2{O4SCFQBDQBEO4QBGQ2zQ1:QBHQ2|Q1:Q2SQ19p+01QO2SCGO2SCHQATO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q=[Q2{O4QB[QB\O4QBYQ2zQ1:QBZQ2|Q1:Q2SQ19Q1Ip+01Np+01QO2O2SCIO2QAQO4O4QBkQ2zQ1:Q2zQ1:QBlQCHQBTO4QBVQ2zQ1:QBWQ2|Q1:Q2SQ19Q1Ip+01Rp+01LO2O2SCJO2QAOO4O4O4O4SCKp+01Uf0p+01TQ2lf3Q2mQ1MO1O7O2pB012?QBzQ19Q8FQ19p+01oQ=CO3QB|O3QB~p+01oO1f0O5g02oUSCLQ1MQC6QC<g030lSCMQ1:Q1:g031FSCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCFQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01_p+01]O2Q1UO2SCOQ1UO2SCPO2O2Q2{O4Q2|Q1:p+028O2SCQQ2zQ1:Q2{QBJQ2{O4SCRO4Q2|Q1:p+02<O2SCSQ2zQ1:Q2zQ1:Q2{Q2|Q1:p+022O2SCTQ2{O4SCUQ2|Q1:Q2SQ19p+01[O2SCVO2SCWQ2zQ1:Q2{QBLQ2{O4SCXO4O4Q2|Q1:p+02>O2SCYQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+024O2SCZQ2{O4SC[Q2|Q1:p+026O2SC\Q2zQ1:Q2{QBGQ2{O4SC]O4Q2|Q1:p+02:O2SC^Q2zQ1:Q2zQ1:Q2{QCEQ2{O4SC_Q2|Q1:Q2SQ19p+01_O2SC`O2SCaQ2zQ1:Q2{QBDQ2{O4SCbO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+01HO2O2Q2{O4Q2|Q1:p+027O2SCcQ2zQ1:Q2{QBYQ2{O4SCdO4Q2|Q1:p+02;O2SCeQ2zQ1:Q2zQ1:Q2{Q2|Q1:p+021O2SCfQ2{O4SCgQ2|Q1:Q2SQ19Q1Ip+01\p+01_O2O2O2Q2zQ1:Q2{QB[Q2{O4SChO4O4Q2|Q1:p+02=O2SCiQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+023O2SCjQ2{O4SCkQCaQ2zQ1:Q2{QBVQ2{O4SClO4Q2|Q1:p+029O2SCmQ2zQ1:Q2zQ1:Q2{QBkQ2{O4SCnQ2|Q1:Q2SQ19Q1Ip+01`p+01ZO2SCoO2O2Q2zQ1:Q2{QBSQ2{O4SCpO4O4O4O4p+01cQB~p+02>O1p+01bQ2lfAQ2mQ1MO1O7Q2yQ2cp+02>p+02=p+02<p+02;f>f=f<p+027p+026QC`f;f:f9f8f7f6f5p+023p+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jf4f3f2f1OOp+01cQB~p+02>O1p+01bQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0g031`SCqp+01ap+01_p+01^p+01\p+01[QCPO6O3Q1LQ1Mf0O2SCrO2O2i2W2m'pB012WO2i2X2t6pB012XO2i2Y2t5pB012YO2i2Z2t4pB012ZO2i2[2t3pB012[O2i2\2a7pB012\O2i2]2a6pB012]O2i2^2a5pB012^O2i2_2a4pB012_O2i2`2a3pB012`O2i2a2a2pB012aO2i2b2a1pB012bO2i2c2t2pB012cO2i2d2t1pB012dO2i2e2t0pB012ep+01kQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBlQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01^p+01\O2Q1UO2SCsQ1UO2SCtO2O2Q2{O4QCcQCdO4QCeQ2zQ1:QCgQ2|Q1:Q2SQ19p+01ZO2SCuO2SCvQChO4O4QCiQ2zQ1:Q2zQ1:QCkQ2|Q1:p+025O2SCwQClO4QCmQ2zQ1:QCnQ2|Q1:Q2SQ19p+01^O2SCxO2SCyQCpO4O4O4SCzQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QAgQ2{O4QC\QC]O4SC{QC^Q2zQ1:QC_Q2|Q1:Q2SQ19Q1Ip+01[p+01^O2O2O2QCbO4O4QCSQ2zQ1:Q2zQ1:QCUQCyQCXO4QCQQ2zQ1:QCRQ2|Q1:Q2SQ19Q1Ip+01_p+01YO2O2O2QCFO4SC|O4O4O4p+01bQB~p+02=O1p+01aQ2lf@Q2mQ1MO1O7Q2yQ2cp+02=p+02<p+02;p+02:p+029f=f<p+026p+025QCxf;f:f9f8f7f6f5p+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01if4f3f2f1OOp+01bQB~p+02=O1p+01aQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01`p+01^p+01]p+01[p+01ZQCtO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cO2pB012dp+01jQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBKQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01]p+01[O2Q1UO2SC}Q1UO2SC~O2O2Q2{O4QC\QC]O4QC^Q2zQ1:QC_Q2|Q1:Q2SQ19p+01YO2SD0O2SD1QCbO4O4QCSQ2zQ1:Q2zQ1:QCUQCZQCXO4QCQQ2zQ1:QCRQ2|Q1:Q2SQ19p+01]O2SD2O2SD3QCFO4O4O4SD4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QARQ2{O4QCwQClO4SD5QCmQ2zQ1:QCnQ2|Q1:Q2SQ19Q1Ip+01Zp+01]O2O2O2QCpO4O4QCeQ2zQ1:Q2zQ1:QCgQD3QChO4QCcQ2zQ1:QCdQ2|Q1:Q2SQ19Q1Ip+01^p+01XO2SD6O2O2QBlO4SD7O4O4O4p+01aQB~p+02<O1p+01`Q2lf?Q2mQ1MO1O7Q2yQ2cp+02<p+02;p+02:p+029p+028p+027f<p+025p+024QD2f;f:f9f8f7f6f5p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hf4f3f2f1OOp+01aQB~p+02<O1p+01`Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01_p+01]p+01\p+01Zp+01YQC~O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cp+01iQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBZQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01\p+01ZO2Q1UO2SD8Q1UO2SD9O2O2Q2{O4QCwQClO4SD:QCmQ2zQ1:QCnQ2|Q1:Q2SQ19p+01XO2SD;O2SD<QCpO4O4QCeQ2zQ1:Q2zQ1:QCgQCjQChO4QCcQ2zQ1:QCdQ2|Q1:Q2SQ19p+01\O2SD=O2SD>QBlO4O4SD?O4SD@Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:QA?O2SDAQ2{O4QCZQCXO4SDBQCQQ2zQ1:QCRQ2|Q1:Q2SQ19Q1Ip+01Yp+01\O2O2O2QCFO4O4QC^Q2zQ1:Q2zQ1:QC_QD>QCbO4QC\Q2zQ1:QC]Q2|Q1:Q2SQ19Q1Ip+01]p+01WO2SDCO2O2QBKO4SDDO4O4O4p+01`QB~p+02;O1p+01_Q2lf>Q2mQ1MO1O7Q2yQ2cp+02;p+02:p+029p+028p+027p+026p+025p+024p+023QD=f;f:f9f8f7f6f5p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gf4f3f2f1OOp+01`QB~p+02;O1p+01_Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01^p+01\p+01[p+01Yp+01XQD9O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bQBjQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBHQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01[p+01YO2Q1UO2SDEQ1UO2SDFO2O2Q2{O4QCZQCXO4SDGQCQQ2zQ1:QCRQ2|Q1:Q2SQ19p+01WO2SDHO2SDIQCFO4O4QC^Q2zQ1:Q2zQ1:QC_QCTQCbO4QC\Q2zQ1:QC]QCWQBKO4O4SDJO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+01DO2SDKO2SDLQ2{O4QCjQChO4SDMQCcQ2zQ1:QCdQ2|Q1:Q2SQ19Q1Ip+01Xp+01[O2O2O2QBlO4O4QCmQ2zQ1:Q2zQ1:QCnQCWQCpO4QCwQ2zQ1:QClQ2|Q1:Q2SQ19Q1Ip+01\p+01VO2SDNO2O2QBZO4SDOO4O4O4p+01_QB~p+02:O1p+01^Q2lf=Q2mQ1MO1O7Q2yQ2cp+02:p+029p+028p+027p+026p+025p+024p+023p+022QCVQDHf:f9f8f7f6f5p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01ff4f3f2f1OOp+01_QB~p+02:O1p+01^Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01]p+01[p+01Zp+01Xp+01WQDFO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aQBqQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBWQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Zp+01XO2Q1UO2Q1UO2SDPO2O2Q2{O4QCjQChO4SDQQCcQ2zQ1:QCdQ2|Q1:Q2SQ19p+01VO2SDRO2SDSQBlO4O4QCmQ2zQ1:Q2zQ1:QCnQCfQCpO4QCwQ2zQ1:QClQCvQBZO4O4SDTO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q@fQ2{O4QCTQCbO4SDUQC\Q2zQ1:QC]Q2|Q1:Q2SQ19Q1Ip+01Wp+01ZO2O2SDVO2QBKO4O4QCQQ2zQ1:Q2zQ1:QCRQCvQCFO4QCZQ2zQ1:QCXQ2|Q1:Q2SQ19Q1Ip+01[p+01UO2SDWO2SDXO2QBHO4SDYO4O4O4p+01^QB~p+029O1p+01]Q2lf<Q2mQ1MO1O7Q2yQ2cp+029p+028p+027p+026p+025p+024p+023p+022p+021QCuQDRQDVf9f8f7f6f5p+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ef4f3f2f1OOp+01^QB~p+029O1p+01]Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01\p+01Zp+01Yp+01Wp+01VQDPO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`QBmQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBMQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Yp+01WO2Q1UO2SDZQ1UO2SD[O2O2Q2{O4QCTQCbO4QC\Q2zQ1:QC]Q2|Q1:Q2SQ19p+01UO2SD\O2SD]QBKO4O4QCQQ2zQ1:Q2zQ1:QCRQCEQCFO4QCZQ2zQ1:QCXQD1QBHO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q@HQ2{O4QCfQCpO4QCwQ2zQ1:QClQ2|Q1:Q2SQ19Q1Ip+01Vp+01YO2O2SD^O2QBZO4O4QCcQ2zQ1:Q2zQ1:QCdQD1QBlO4QCjQ2zQ1:QChQ2|Q1:Q2SQ19Q1Ip+01Zp+01TO2SD_O2SD`O2QBWO4O4O4O4p+01]QB~p+028O1p+01\Q2lf;Q2mQ1MO1O7Q2yQ2cp+028p+027p+026p+025p+024p+023p+022p+021p+020QD0QD\QD^QD0f8f7f6f5p+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01df4f3f2f1OOp+01]QB~p+028O1p+01\Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01[p+01Yp+01Xp+01Vp+01UQD[O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_QBsQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QB\Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Xp+01VO2Q1UO2SDaQ1UO2SDbO2O2Q2{O4QCfQCpO4QCwQ2zQ1:QClQ2|Q1:Q2SQ19p+01TO2SDcO2SDdQBZO4O4QCcQ2zQ1:Q2zQ1:QCdQBkQBlO4QCjQ2zQ1:QChQD<QBWO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q?tQ2{O4QCEQCFO4QCZQ2zQ1:QCXQ2|Q1:Q2SQ19Q1Ip+01Up+01XO2O2SDeO2QBHO4O4QC\Q2zQ1:Q2zQ1:QC]QD<QBKO4QCTQ2zQ1:QCbQ2|Q1:Q2SQ19Q1Ip+01Yp+01SO2SDfO2SDgO2QBMO4O4O4O4p+01\QB~p+027O1p+01[Q2lf:Q2mQ1MO1O7Q2yQ2cp+027p+026p+025p+024p+023p+022p+021p+020p+01oQD;QDcQDeQD;QDgf7f6f5p+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cf4f3f2f1OOp+01\QB~p+027O1p+01[Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Zp+01Xp+01Wp+01Up+01TQDbO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^QBiQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBEQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Wp+01UO2Q1UO2SDhQ1UO2SDiO2SDjO2Q2{O4QCEQCFO4SDkQCZQ2zQ1:QCXQ2|Q1:Q2SQ19p+01SO2SDlO2SDmQBHO4O4QC\Q2zQ1:Q2zQ1:QC]QBJQBKO4QCTQ2zQ1:QCbQDIQBMO4O4SDnO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q?MQ2{O4QBkQBlO4SDoQCjQ2zQ1:QChQ2|Q1:Q2SQ19Q1Ip+01Tp+01WO2O2SDpO2QBWO4O4QCwQ2zQ1:Q2zQ1:QClQDIQBZO4QCfQ2zQ1:QCpQ2|Q1:Q2SQ19Q1Ip+01Xp+01RO2SDqO2SDrO2QB\O4SDsO4O4O4p+01[QB~p+026O1p+01ZQ2lf9Q2mQ1MO1O7Q2yQ2cp+026p+025p+024p+023p+022p+021p+020p+01op+01nQDHQDlQDpQDHQDrQDjf6f5p+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bf4f3f2f1OOp+01[QB~p+026O1p+01ZQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Yp+01Wp+01Vp+01Tp+01SQDiO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]QBpQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QBTQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Vp+01TO2Q1UO2SDtQ1UO2SDuO2SDvO2Q2{O4QBkQBlO4SDwQCjQ2zQ1:QChQ2|Q1:Q2SQ19p+01RO2SDxO2SDyQBWO4O4QCwQ2zQ1:Q2zQ1:QClQBYQBZO4QCfQ2zQ1:QCpQDSQB\O4O4SDzO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q?2Q2{O4QBJQBKO4SD{QCTQ2zQ1:QCbQ2|Q1:Q2SQ19Q1Ip+01Sp+01VO2O2SD|O2QBMO4O4QCZQ2zQ1:Q2zQ1:QCXQDSQBHO4QCEQ2zQ1:QCFQ2|Q1:Q2SQ19Q1Ip+01Wp+01QO2O2SD}O2QBEO4SD~O4O4O4p+01ZQB~p+025O1p+01YQ2lf8Q2mQ1MO1O7Q2yQ2cp+025p+024p+023p+022p+021p+020p+01op+01np+01mQDRQDxQD|QDRQD}QDvQ>{f5p+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01af4f3f2f1OOp+01ZQB~p+025O1p+01YQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Xp+01Vp+01Up+01Sp+01RQDuO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\p+01eQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QAeQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Up+01SO2Q1UO2Q1UO2SE0O2SE1O2Q2{O4QBJQBKO4QCTQ2zQ1:QCbQCHQBMO4O4QCZQ2zQ1:Q2zQ1:QCXQBGQBHO4QCEQ2zQ1:QCFQD]QBEO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q@DQ2{O4QBYQBZO4QCfQ2zQ1:QCpQ2|Q1:Q2SQ19Q1Ip+01Rp+01UO2O2SE2O2QB\O4O4QCjQ2zQ1:Q2zQ1:QChQD]QBWO4QBkQ2zQ1:QBlQ2|Q1:Q2SQ19Q1Ip+01Vp+01PO2O2SE3O2QBTO4O4O4O4p+01YQB~p+024O1p+01XQ2lf7Q2mQ1MO1O7Q2yQ2cp+024p+023p+022p+021p+020p+01op+01np+01mp+01lQD\QCGQE2QD\QE3QE1Q>ip+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`f4f3f2f1OOp+01YQB~p+024O1p+01XQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Wp+01Up+01Tp+01Rp+01QQE0O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[p+01ZQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QAQQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Tp+01RO2Q1UO2Q1UO2SE4O2SE5O2Q2{O4QBYQBZO4QCfQ2zQ1:QCpQBnQB\O4O4QCjQ2zQ1:Q2zQ1:QChQBVQBWO4QBkQ2zQ1:QBlQDdQBTO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q@5Q2{O4QBGQBHO4QCEQ2zQ1:QCFQ2|Q1:Q2SQ19Q1Ip+01Qp+01TO2O2SE6O2QBEO4O4QCTQ2zQ1:Q2zQ1:QCbQDdQBMO4QBJQ2zQ1:QBKQ2|Q1:Q2SQ19Q1Ip+01Up+01OO2O2SE7O2QAeO4O4O4O4p+01XQB~p+023O1p+01WQ2lf6Q2mQ1MO1O7Q2yQ2cp+023p+022p+021p+020p+01op+01np+01mp+01lp+01kQDcQBmQE6QDcQE7QE5Q@4p+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^f3f2f1OOp+01XQB~p+023O1p+01WQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Vp+01Tp+01Sp+01Qp+01PQE4O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012Zp+01YQCMQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QATQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Sp+01QO2Q1UO2Q1UO2SE8O2SE9O2Q2{O4QBGQBHO4QCEQ2zQ1:QCFQBNQBEO4O4QCTQ2zQ1:Q2zQ1:QCbQBLQBMO4QBJQ2zQ1:QBKQDmQAeO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q=sQ2{O4QBVQBWO4QBkQ2zQ1:QBlQ2|Q1:Q2SQ19Q1Ip+01Pp+01SO2O2SE:O2QBTO4O4QCfQ2zQ1:Q2zQ1:QCpQDmQB\O4QBYQ2zQ1:QBZQ2|Q1:Q2SQ19Q1Ip+01Tp+01NO2O2SE;O2QAQO4O4O4O4p+01WQB~p+022O1p+01VQ2lf5Q2mQ1MO1O7Q2yQ2cp+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jQDlQBBQE:QDlQE;QE9Q=rp+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\f2f1OOp+01WQB~p+022O1p+01VQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Up+01Sp+01Rp+01Pp+01OQE8O6O3QCrO2O2pB012WO2pB012XO2pB012Yp+01XQCMQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QAOQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01Rp+01PO2Q1UO2Q1UO2SE<O2SE=O2Q2{O4QBVQBWO4SE>QBkQ2zQ1:QBlQ2|Q1:Q2SQ19p+01NO2SE?O2SE@QBTO4O4QCfQ2zQ1:Q2zQ1:QCpQB[QB\O4QBYQ2zQ1:QBZQDyQAQO4O4SEAO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q=PQ2{O4QBLQBMO4SEBQBJQ2zQ1:QBKQ2|Q1:Q2SQ19Q1Ip+01Op+01RO2O2SECO2QAeO4O4QCEQ2zQ1:Q2zQ1:QCFQDyQBEO4QBGQ2zQ1:QBHQ2|Q1:Q2SQ19Q1Ip+01Sp+01MO2O2SEDO2QATO4SEEO4O4O4p+01VQB~p+021O1p+01UQ2lf4Q2mQ1MO1O7Q2yQ2cp+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01iQDxQE?QECQDxQEDQE=Q=Fp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01Zf1OOp+01VQB~p+021O1p+01UQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Tp+01Rp+01Qp+01Op+01NQE<O6O3QCrO2O2pB012WO2pB012Xp+01WQCMQ1CQ1CQ1^Q1EQ3ZQ2yQCKp+01UQB~p+020O1p+01TQ2lf3Q2mQ1MO1O7Q2yQ2cp+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hQCGQCDQCIQCGQCJQCCQ=Zp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01XOOp+01UQB~p+020O1p+01TQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01Sp+01Qp+01Pp+01Np+01MQCBO6O3QCrO2O2pB012Wf2Q9\Q1EQ3ZQC<Q2yQ2cp+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gQBmQBjQBqQBmQBsQBiQBpp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01Xp+01WOOp+01TQB~p+01oO1p+01SQ2lf2Q2mQ1MO1O7SEFO3Q1^Q1EQ1Cf2QCqp+01Rp+01Pp+01Op+01Mp+01LQBhO6O3SEGQ1LQ1Mf2O2SEHO2Q1eQ3ZQEFO2Q9\QEGQEHQ1aQ1DQ1\Q1DQ1EQ1Cf3Q3QQ1CQ1DQ1CQ2HQ3QQ1CQ1DO2SEIg033ZSEJQ1cf0O2Q3UQ1CQ1DQ83Q83Q2HQ1CQ<^Q83Q83p+01SQ7oQ1Hp+01QQ1OO2O1SEKQ5=Q1BQ8up+01MO1Q8vO3SELO3Q7oQ1Hp+01QQ1RO2O1Q:NQ2dQCBO1O1SEMO3SENQ83QENQ7oQ1Hp+01Pf0O2O1Q5=Q1BQ8uQ1\O1Q8vO3SEOO3n0100000020101SEPQ7oQ1Hp+01PQ1cO2O1QEOO3Q7oQ1Hp+01PQ1KO2O1g0347SEQQ2df0O1O1O3Q1cO4Q3UQ1CQ1DQEPf0O4n0100000020101Q83f1Q7oQ1Hp+01SQ1OO2O1Q5=Q1BQ8uQ1IQ2Np+01OQ1ZO2g035HSERf0Q1cO2SESO2O1Q8vO3O3i2f2m4i2g2r'n200112G00012112f12gO3i2h1rpB012hQ1aQ1Dp+01LQ1DQ1EQ1Cf3Q83QENQEKQ5=Q1BQ8uQ1If0QERQ1\Q1cO2O2O1Q8vO3O3O3pB0120Q1aQ1Dp+01LQ1DQ1EQ1Cf3Q83QENQEKQ5=Q1BQ8uf0O1Q8vO3O3O3pB0120Q1aQ1CQ83fOQ7oQ1Ip+01PQ7rO2O1SETQ5=Q1BQ8up+01LO1Q8vO3SEUO3Q1CQ1EQ1Cf0Q83QENQEKQELO3SEVO3i2i2m2pB012iQ1aQ1CQ83fcQ7oQ1Ip+01PQ9YO2O1Q:NQ2dQBhO1O1SEWO3Q1CQ1EQ1CQ83f0Q7oQ1Ip+01QQ7rO2O1SEXQELO3QEVO3i2j2m1pB012jQ1aQ1CQ83p+01RQETQEUO3Q1CQ1EQ1CQ83Q83f0Q7oQ1Ip+01QQ9YO2O1QEMO3QEXQELO3QEVO3i2k2m0pB012kQ1eQ1CQ83Q83Q83p+01RQ7oQ1Hp+01PQ1OO2O1SEYQEUO3Q7oQ1Hp+01PQ1RO2O1QEWO3SEZQEYQEUO3O2fcfbO6fOfNO6f2f1O6Q1Ip+01LQ1\O2QByp+01LO1O6Q2Np+01LQ1ZO2fwO6Q1EQ1Cf2Q3QQ1CQ1DQ1CQ2HQEIQ3NQ3UQ1CQ1DQ83Q83Q2HQ1CQ2IQEZQ83QEZQ7oQ1Hp+01OQ1\O2O1QEOO3n0100000020101SE[Q7oQ1Hp+01OQ1cO2O1SE\QEOO3Q7oQ1Hp+01OQ1KO2O1SE]QEQQ2dQ1\O1O1O3Q1cO4Q3UQ1CQ1DQE[Q1\O4n0100000020101Q83f1Q7oQ1Hp+01RQ1OO2SE^O1Q5=Q1BQ8uQ1IQ2Np+01NQ1ZO2QESO2O1Q8vO3O3SE_n200112G00012112f12gO3efxfFO6Q1EQ1Cf2Q3QQ1CQ1DQ1CQ2HQEIQEJQ1cQ1HQ1Hp+01Op+01PO2p+01MO2SE`O2Q3UQ1CQ1DQ83Q83Q2HQ1CQ<ZQE`Q1\O2QEZQ83QEZQ7oQ1Hp+01OQE`O2O1QEOO3n0100000020101SEaQE\QEOO3QE]QEQQ2dQE`O1O1O3Q1cO4Q3UQ1CQ1DQEaQE`O4n0100000020101QE_n200112G00012112f12gO3eQEGef9O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q2`p+01op+01np+01mp+01lp+01hp+01gp+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[QBmp+01Tp+01Sp+01Rp+01Pp+01Op+01Mp+01LQBhQC<OJeO4OBi2l3sfEpB212lOBi2m4EQm2pB212mpB212ii2n2WRpB212ni2o3dSCpB212oi2p9diet_hullpB212pi2q3dHdpB212qi2r3dHlpB212ri2s3dHapB212si2t2MIpB212tQ8;Q2dp+01BO1O1g035hSEbp,4CE__p+01BQ1eQ1DQ1HQ1Hp+01Ep+01FO2p+01CO2SEcO2Q1EQ1DfnQEcO3SEdeSEeQEdQ;\QAbQ1UO2SEfQ1PQ1\QAbO2Q;^Q1PQ1\Q2bQAwQ1UO2O2pB1000pB1000SEgQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2BQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q2@Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q2AQ2:Q1DQC:O2SEhO4Q2?O7O7O8Q2GQ2JpB2122pB2123pB2124pB0125SEiQ1DQ2LQ1^Q2MQ1Vf1QC:O2O2pB1000pB1125SEjf0p+01IfxO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212li2u2SOpB212ui2v1HpB212vpB212uQ@MQ1\f}O2g037Lf}O1O6Q>vg037mSEkf}Q@oQ@nQ@pQ@sQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2BQ2CQ25O1Q<wO8Q2GQ2JpB2122pB2123pB2124pB0125SElQ1DQ2LQ1^Q2MQ1Vf1Q1TO2O2pB1000pB1125SEmf0p+01EftO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6OBpB212lOBpB212lQ2Nf{Q1ZO2fgO6Q?Zg039JSEnp,4CE__f{Q1eQ1DQ1HQ1Hf~p+01@O2SEof|O2SEpO2Q1EQ1DfhQEpO3SEqeSErQEqQ;\Q?nQ1UO2SEsQ1PQ1\Q?nO2Q;^Q1PQ1\Q@bO2pB1000pB1000SEtQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQElQEmf0p+01CfrO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212lQ>og03:lSEup,4CE__fzQ1eQ1DQ1HQ1Hf}f~O2f{O2SEvO2Q1EQ1DfgQEvO3SEweQEwQ;\Q>UQ1UO2Q1PQ1\Q>UO2Q;^Q1PQ1\Q@CO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQEiQEjf0p+01BfqO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212li2w2RKpB212wpB212vpB212wOBOBpB212lpB212OpB212vpB212OpB212OpB212vpB012OQ1EQ2HQ<VQ3NO3Q<YQ<XQ1aQ1DQ<WQ1DQ1EQ2HQ<\Q3NO3pB0120f1Q1\f0O6Q1EQ2HQ<]Q3NO3Q5ZQ1DQ<[Q1DQ1EQ2HQ<^Q3NO3pB0120f0f_Q=4O6Q1EQ2HQ=5Q3NO3Q1DQ1DQ1^Q1EQ2HQ=6Q3NO3g03<ISExQ=7O1SEypB1000SEzQExQ=9O1Q1EQ2HQ=:Q3NO3SE{pB1000SE|QE{QExQ=<O1pB1000g03<bf1f0O2SE}f1n2001000000120000000pB012HpB012GQ1DQ1DQEzpB112HpB112GQ==QExQ=>O1Q1aQ1:Q3eQBpQ2SQ19Q1IfvfyO2O2SE~O2Q1:Q1EQ1:f0Q2SQ19Q3fQ1>Q1HQ1FQ19Q=ZO2SF0Q1FQ19Q=VO2SF1O2O2O2SF2O3pB012>Q1eQ1:Q2SQ19Q3fQ1>Q1HQ1FQ19QBpO2Q1FQ19QE~O2O2O2O2SF3O2Q3kQ1>Q19Q3lQ3mQ3nQBpO1Q3nQE~O1O3O3SF4Q3pQBpQE~O2O6Q1EQ1:QF4QF3Q1:eO3Q2_Q1MQ=HQ=^f~Q<Bf}Q2lf:Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q6kO1O1O1O1O1SF5O1O1O1O1O1O1O1O1SF6Q2sQ1>QF6O2O3SF7Q3zQ3mQ2nQ1=Q8aQ2sQ1=Q1JQF5O1O2O3Q6oQ6pO4SF8Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q=IQ=JQ2zQ1:Q=KQ2|Q1:QF2O2Q;xO4O4Q=LQ=QO4Q2lQ=]O4f~Q2SQ19Q1JQ12Q12Q1;Q<@O1O1O1O1O2SF9f}Q2lf:Q2mQ1MO1O7Q1eQ3KQ2|Q1?QF7O2SF:O2Q1EQ3KQ3MQ1MQ<BO2QF:O3dQ3OQ1EQ2HQ3PQF7O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQF8Q1KO4O2SF;O2Q1EQ3TQ3WQF7O1QF;O3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q=oQ=XQ2zQ1:Q=YQ3dQ;lO4O4Q=pQ=tO4Q2lQ2zQ1:Q=xQ=LQ2zQ1:Q2zQ1:Q=MQ=PQ<HO4Q=NQ=zO4O4SF<O4p+01@QF9f~Q2lf;Q2mQ1MO1O7O2pB012?Q3kQ1>Q19Q3lQ3mQ3nQ=ZO1Q3nQ=VO1O3O3QF2f0O5Q1aQ1DfyQ1DQ4DQ1MQ2`p+01[p+01Zp+01Yp+01Xp+01Tp+01Sp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01Ip+01Hp+01GQ=rp+01@f~f}f{fzfxfwQ=nOISF=Q2yQ2zQ1:Q2zQ1:Q2zQ1:Q=oQ=XQ2zQ1:Q=YQ2|Q1:Q2SQ19Q3fQ1>Q1Hf0Q1FQ19Q=wO2O2O2O2O2Q;lO4O4Q=pQ=tO4Q2lQF<O4p+01@QF9f~Q2lf;Q2mQ1MO1O7O3pB0120Q1aQ1DQ=UQ1DQ4DQ1MQF=Q2yQ2zQ1:Q2zQ1:Q2zQ1:Q=oQ=XQ2zQ1:Q=YQ2|Q1:Q2SQ19Q3fQ1>Q1Hfzf0O2O2O2O2Q;lO4O4Q=pQ=tO4Q2lQF<O4p+01@QF9f~Q2lf;Q2mQ1MO1O7O3pB0120Q1aQ1DQ1HfyQ=UO2SF>Q1DQ4DQ1MQF=Q2yQ2zQ1:Q2zQ1:Q2zQ1:Q=oQ=XQ2zQ1:Q=YQ4HQ;lO4O4Q=pQ=tO4Q2lQF<O4p+01@QF9f~Q2lf;Q2mQ1MO1O7O3pB0120Q>BQ>AQ>CQ>FQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ5@Q1DQ5BQ7^O3Q5GO3Q5IO2Q1{Q1|O1O3SF?Q1}Q1|O1Q5KQ1DQ77f1Q5KQ1DQ@xf3Q2OQ1DO1O4O4SF@Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q79Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ<pQ6QO3SFAQ2<Q78O4Q2?O7Q2CQ25O1Q7:O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ7;Q1PQ1If5Q1UO2SFBf4O2Q1EQ1Df2Q1Hf3Q1If4f5O2O2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01@p+01Bf~p+01Afjf6fuO7pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DfcQF>O3Q5ZQ1DfdQ1DQ4DQ1MQ2`p+01\p+01[p+01Zp+01Yp+01Up+01Tp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01Ip+01HQ@4p+01Ap+01@f~f|f{fyfxQ2bQ>cQ1UO2SFCOISFDQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;vQ2|Q1:Q2SQ19QFCO2O2Q2{O4Q=NQ=OO4SFEQ=LQ2zQ1:Q=MQ4HQ<HO4SFFO4Q>}Q2zQ1:Q2zQ1:Q>~Q<TQ<UO4Q=JQ2zQ1:Q=KQ@5Q;xO4O4SFGO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q:gQ2{O4Q<QQ<RO4SFHQ=XQ2zQ1:Q=YQ2|Q1:Q2SQ19Q1Ifyf|O2O2O2Q;lO4O4Q=pQ2zQ1:Q2zQ1:Q=qQ=sQ<PO4Q=SQ2zQ1:Q=TQ2|Q1:Q2SQ19Q1If}fwO2O2O2Q;iO4O4SFIO4SFJO4p+01AQF9p+01@Q2lf<Q2mQ1MO1O7O3pB0120Q1aQ1:Q3eQ<JQ:DO2Q1:Q1EQ1:f0Q2SQ19Q3fQ1>Q1HQ1\Q1FQ19Q:[O2SFKO2O2O2SFLO3pB012>Q1eQ1:Q2SQ19Q3fQ1>Q1HQ1\Q:WO2O2O2SFMO2Q3kQ1>Q19Q3lQ3mQ3nQ<JO1Q3nQ:DO1O3O3SFNQ3pQ<JQ:DO2O6Q1EQ1:QFNQFMQ1:eO3Q2_Q1MQFDQ2zQ1:Q2zQ1:Q2zQ1:QFEQ=LQ2zQ1:Q=MQ:gQ<HO4O4Q>}QFGO4SFOQ2lQFJO4p+01AQF9p+01@Q2lf<Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q1;Q1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q6hO1O1O1SFPO1O1O1O1O1SFQO1O1O1O1O1O1O1O1SFRO1O1O1O1O1O1O1O1SFSQ2sQ1>QFSO2O3SFTQ3zQ3mQ2nQ1=Q4TQ2sQ1=Q1JQFRO1O2O3Q2nQ1=Q1\Q2sQ1=Q1JQFQO1O2O3Q2nQ1=Q8aQ2sQ1=Q1JQFPO1O2O3O4SFUQ1KQ2yQ2zQ1:QFOQ2lQ2zQ1:Q2zQ1:QFHQ=XQ2zQ1:Q=YQ2|Q1:QFLO2Q;lO4O4Q=pQFIO4O4p+01AQ2SQ19Q1JQ12Q12Q12Q12Q12Q<;O1SFVO1SFWO1O1O1O1O2SFXp+01@Q2lf<Q2mQ1MO1O7Q1eQ3KQ2|Q1?QFTO2SFYO2Q1EQ3KQ3MQ1MQF9O2QFYO3dQ3OQ1EQ2HQ3PQFTO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQFUQ1KO4O2SFZO2Q1EQ3TQ3WQFTO1QFZO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q;iQ2|Q1:Q2SQ19Q>EO2O2Q2{O4Q=SQ=TO4Q=pQ2zQ1:Q=qQ;3Q<PO4O4Q?6Q2zQ1:Q2zQ1:Q?7Q<QQ<RO4Q=XQ2zQ1:Q=YQ@DQ;lO4O4O4SF[Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q;3Q2{O4Q=NQ=OO4SF\Q=LQ=yO4Q>}Q2zQ1:Q2zQ1:Q>~Q@5Q<UO4Q=JQ2zQ1:Q=KQ2|Q1:Q2SQ19Q1If~fxO2O2O2Q;xO4O4SF]O4O4p+01BQFXp+01AQ2lf=Q2mQ1MO1O7O2pB012?Q3kQ1>Q19Q3lQ3mQ3nQ<JO1Q3nQ:[O1O3O3QFLf0O5Q1aQ1DfeQ1DQ4DQ1MQ2`p+01]p+01\p+01[p+01Zp+01Vp+01Up+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01IQ>ip+01Bp+01Ap+01@f}f|fzfyQ>EOISF^Q2yQ2zQ1:QF[Q2lQ2zQ1:Q2zQ1:QF\Q=LQ2zQ1:Q=MQ2|Q1:Q2SQ19Q3fQ1>Q1HQ1\f0O2O2O2O2Q<HO4O4Q>}QF]O4O4p+01BQFXp+01AQ2lf=Q2mQ1MO1O7O3pB0120Q1aQ1DQ1HQ1\feO2SF_Q1DQ4DQ1MQF^Q2yQ2zQ1:QF[Q2lQ2zQ1:Q2zQ1:QF\Q=LQFFO4Q>}QF]O4O4p+01BQFXp+01AQ2lf=Q2mQ1MO1O7O3pB0120Q1aQ1:Q2RQ=rQ2SQ19QF_O2SF`O2Q1:Q1EQ1:f0Q2SQ19Q1If|Q1HQ1\ffO2SFaO2SFbO2SFcO3pB012>SFdQ1aQ1:Q2SQ19Q1If{Q1FQ19QF`O2SFeO2O2SFfQFdQ1aQ1:Q2SQ19Q1If{QF_O2O2SFgQFdQ1eQ1:QFgO2QFfQ2ZQF_f{O2O6Q2SQ19Q1IQ1FQ19Q=rO2QFeO2O2Q59f{QFeO2O6Q2[Q2\Q=rQF`O3SFhQ2^Q=rQF`O2O6Q1EQ1:QFhQFgQ1:eO3Q2_Q1MQF^Q2zQ1:QF[Q2lQ2zQ1:Q2zQ1:QF\Q=LQ2zQ1:Q=MQ2|Q1:Q2SQ19QFaO2SFiO2Q<HO4O4Q>}QF]O4O4p+01BQFXp+01AQ2lf=Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q4SO1SFjO1O1O1O1SFkO1O1O1O1O1O1O1O1SFlO1O1O1O1O1O1O1O1SFmQ2sQ1>QFmO2O3SFnQ2uQ2\Q2nQ1=Q4TQ2sQ1=Q1JQFlO1O2O3Q2nQ1=Q4vQ2sQ1=Q1JQFkO1O2O3Q2nQ1=Q4TQ2sQ1=Q4TO2O3SFoO4SFpQ1KQ2yQ2zQ1:QF[Q2lQ2zQ1:Q2zQ1:QF\Q=LQ2zQ1:Q=MQ2|Q1:QFcO2Q<HO4O4Q>}QF]O4O4p+01BQ2SQ19Q1JQ12Q12Q1;QFWO1O1O1O1O2SFqp+01AQ2lf=Q2mQ1MO1O7Q1eQ3KQ2|Q1?QFnO2SFrO2Q1EQ3KQ3MQ1MQFXO2QFrO3dQ3OQ1EQ2HQ3PQFnO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQFpQ1KO4O2SFsO2Q1EQ3TQ3WQFnO1QFsO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q>|Q>}Q2zQ1:Q>~Q?4Q<UO4O4Q?0Q?3O4Q2lQ2zQ1:Q2zQ1:Q?5Q=pQ2zQ1:Q=qQ3dQ<PO4O4Q?6Q2zQ1:Q2zQ1:Q?7Q@DQ<RO4Q=XQ?8O4O4O4p+01CQFqp+01BQ2lf>Q2mQ1MO1O7O2pB012?Q2[Q2\Q@4QFiO3QFcf0O5Q1eQ1DQ1HQ1Hf|f}O2fzO2SFtO2Q1EQ1DffQFtO3SFueQFuQ;\Q>dQ1UO2Q1PQ1\Q>dO2Q;^Q1PQ1\Q?oO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ6PQ2;O3SFvQ5OQ5QQ1DQ2>Q5PQ1DQ2;Q5RO3O3O4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ1EQ1DQ1IQ6SQ1\O2SFwQ1If0Q1HQ1\f1O2O2O3pB1125pB112@f0fmp+01DO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1IQ1Hf|ffO2Q1\O2QFbO3Q5ZQ1DQ1IQ1Hf}fgO2SFxQ1\O2SFyQ1DQ4DQ1MQ?VQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?IQ?6Q2zQ1:Q?7Q?OQ<RO4O4Q?JQ?NO4SFzQ2lQ2zQ1:Q2zQ1:Q?PQ>}Q2zQ1:Q>~Q4HQ<UO4O4Q?0Q2zQ1:Q2zQ1:Q?1Q?2Q=OO4Q=LQ?QO4SF{O4O4p+01DQFqp+01CQ2lf?Q2mQ1MO1O7O3pB0120Q1aQ1:Q7zQ<JQ7|Q4wQ2nQ4wQ1cQ2sQ4wQ1cO2O3SF|O2SF}O2Q1:Q1EQ3QQ1:Q1:O2SF~Q3UQ1:Q1:f0Q2SQ19Q1IQ1Hf~fhO2SG0Q1\O2O2SG1O4Q3UQ1:Q1:Q2SQ19Q1cO2SG2Q2SQ19QG0O2SG3O4SG4O3pB012>SG5Q1aQ1:Q2SQ19Q1IQ1\QF}O2O2QG5Q1aQ1DQFxQ1DQ1EQF~Q3UQ1:Q1:QG2Q4GO4QG4O3pB0120Q1eQF~Q3UQ1:Q1:QG2Q2SQ19QFxO2O4SG6O2QFyQByQFxO1O6Q2SQ19Q1IQ<WQF}O2O2Q59Q1\QF}O2O6Q2[Q2\Q<JQ3kQ4wQ19QF|O3O3SG7Q58Q<JQ4wQF|O3O6Q1EQF~Q3UQ1:Q1:QG7Q2SQ19QFyO2O4QG6QF~eO3Q2_Q1MQ?VQ2zQ1:QFzQ2lQ2zQ1:Q2zQ1:Q?PQ>}Q2zQ1:Q>~Q2|Q1:QG1O2Q<UO4O4Q?0QF{O4O4p+01DQFqp+01CQ2lf?Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q12Q12Q12Q<3O1O1SG8O1O1O1O1O1O1O1O1SG9O1O1O1O1O1O1O1O1SG:Q2sQ1>QG:O2O3SG;Q4tQ2\Q2nQ1=Q4vQ2sQ1=Q1JQG9O1O2O3Q2nQ1=Q1\Q2sQ1=Q1JQG8O1SG<O2O3QF|O4SG=Q1KQ2yQ2zQ1:QFzQ2lQ2zQ1:Q2zQ1:Q?PQ>}Q2zQ1:Q>~Q2|Q1:QG3O2Q<UO4O4Q?0Q2zQ1:Q2zQ1:Q?1Q2|Q1:QG2O2SG>Q=OO4Q=LQ?QO4O4O4p+01DQ2SQ19Q1JQ12Q12Q12Q1;QFVO1SG?O1O1O1O1O2SG@p+01CQ2lf?Q2mQ1MO1O7Q1eQ3KQ2|Q1?QG;O2SGAO2Q1EQ3KQ3MQ1MQFqO2QGAO3dQ3OQ1EQ2HQ3PQG;O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQG=Q1KO4O2SGBO2Q1EQ3TQ3WQG;O1QGBO3dQ3XQF~QF~Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q?pQ?0Q2zQ1:Q?1Q?vQ=OO4O4Q?qQ?uO4Q2lQ2zQ1:Q2zQ1:Q?wQ?6Q2zQ1:Q?7Q2|Q1:g03=CQ1:Q1:f0O3O2Q<RO4O4Q?JQ2zQ1:Q2zQ1:Q?KQ2|Q1:g03=`Q1:Q1:f0O3O2Q=TO4Q=pQ?xO4O4O4p+01EQG@p+01DQ2lf@Q2mQ1MO1O7O2pB012?Q3UQ1:Q1:QG7QG1O4QG4f0O5Q7BQ1Mf?Q1Hp+01@Q1OO2SGCQ1IQEoQ1OO2Q1If|Q1OO2SGDQ5DQ5EO1f@QErQEqQEsQEtQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2@Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5QQ1DQ2>Q7gO3SGEO4Q2?O7O8Q2GQ2JpB2122pB2123pB2124pB0125Q1DQ2KQ1PQ1\Q1If1Q1OO2O2pB1000pB1125f0p+01DfsO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=QErQEqQ7JQ1PQ1IQ1If}Q1OO2SGFQ7LO2SGGQ1IQ1Hp+01@p+01AO2SGHQ1OO2SGIO2Q1PQ1IQGFQ1JQ13O1O2SGJQGIO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQGGQGJQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQGFQGFQ1eQ1DQGFO2Q7LQ1JQ13O1Q7[OBQGIQGIQ1eQ1DQGIO2O<QEsQEtQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zg03>=SGKQA;Q1UO2QExQ1EQ1DQ1UQ1\O3O1SGLQ1EQ1DQAbQ1Ig03>^SGMQ1UQAcO2Q1bQAbQ1UO2SGNO2O3pB1000g03?;SGOQAbQ1UQ1eg03?bg03@HO2Q1VQ1\Q1UO2eSGPO3Q1^Q1PQ1\QGNO2Q1VQGNQ1UO2O2Q9hg03@nSGQQApQ1UO2SGReQGRQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ<dQ5?Q1DQ9?Q7^O3O3Q5IO2Q<iO3Q1}Q1|O1Q5KQ1DQ5KQ1DQ<kf2Q2OQ1DO1O4f1Q5KQ1DQ2OQ1DO1f3Q@xO4O4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ@zQ5OQ5PQ1DQ5PQ1DQ5RQ5SO3SGSQ2>O3O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26g03BKSGTQ23Q1DO1Q24Q25Q25Q26Q@|O6Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ5SQ2>O3Q2<Q5RO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ91Q2<Q5SO4Q2?O7SGUQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQGEQ7fO3Q2<Q5QQ1DQGSQ7gO3O4Q2?O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1EQ1Df4Q1HQ1Hf1f2O2f0O2O3QA2g03BoSGVpB1000Q1PQ1If4f2O2f3O2Q1PQ<~f5O2Q1PQ1IQ1If4Q1OO2Q1JQ13O1O2Q1IQ1Hf5f6O2Q1OO2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0frp+01Hp+01Jp+01Ip+01Gf9f@f{f}O9pB2126Q1PQ1IQ1Ip+01FQ1OO2Q1JQ13O1O2Q1IQ1Hp+01Hp+01IO2Q1OO2O2ei2x2H1pB212xi2y2H0pB212ypB212vpB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1Mf?Q7oQ1IQGCQGDO2O1Q5DQ5EO1O4Q2IO3Q1eQ1DQ1HQGHf}O2SGWO2Q1EQ1DfiQGWO3SGXeQGXQ;\Q@BQ1UO2Q1PQ1\Q@BO2Q;^Q1PQ1\Q2bQA9Q1UO2SGYO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQF?Q1}Q1|O1QF@Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5RQ5OQ5PQ1DQ5PQ1DQ2>Q5SO3SGZQ78O3O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQFAQ2<Q5SO4Q2?O7Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQFvQ5OQ5QQ1DQ5PQ1DQ5SQ7gO3SG[Q5QQ1DQ78Q7gO3O3O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1EQ1Df1Q1HQ1Hf0f2O2SG\f3O2O3Q1PQFBf3O2SG]Q1EQ1DQ1IQ7lQ1\O2Q1IQ1Hf4Q1OO2SG^Q1If5Q1OO2O2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Fp+01Ep+01Hfpp+01Gf6f{O7pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1IQ1Hp+01@fiO2Q1\O2Q1IQ1Hp+01AQ1OO2QGFO2O3Q1aQ1DQ1IQ@kQ1If~Q1OO2O2Q1DQ1EQ2HQ7nQ1MfBQ7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1IQ1Hp+01AfjO2Q1\O2SG_f0O6Q1EQ2HQ7nQ1MfAQ7oQG_O1Q5DQ5EO1O4Q2IO3Q1aQ1:Q7zQ2SQ19Q1Hp+01BfkO2SG`O2SGaQ=@O2Q1:Q1EQ82Q2HQ82Q7nQ1MfCf0Q5DQ5EO1O4SGbQ2|Q1CQ83fCf0Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ<JO4O2O2SGcO3O2Q88n0100000020100Q2|Q1CQ83fCQ2SQ19Q1Hp+01CflO2SGdO2SGeQ8;Q<8O1SGfO3SGgO2SGhO3pB012>Q1aQ1:Q2SQ19Q1IQG`Q=@O2O2Q1:Q1EQ82Q2HQ82QGbQ2|Q1CQ83fCf0Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ<8O4O2O2SGiO3O2Q88n0100000020100QGhO3pB012>Q1aQ1DQG`Q1DQ1EQ82Q2HQ82Q7nQ1MfCQ4GQ5DQ5EO1O4Q2|Q1CQ83fCQ4GQGiO3O2Q88n0100000020100QGhO3pB0120Q1aQ8@QGfQ8@Q1EQ82Q2HQ82Q7nQ1MfCQGeQ5DQ5EO1O4SGjQ2|Q1CQ83fCQGef0O3O2Q88n0100000020000QGhO3pB012KQ5ZQ2HQ7nQ1MfBQ2SQ19Q1IQG`Q1\O2SGkO2SGlQ5DQ5EO1O4Q2HQ1EQ2Hf0QGjO3pB012>g03CLSGmQ7XQ2HQ7nQ1MfBQGlO3Q7nQ1MfBQGaO3Q5DQ5EO1Q5DQ5EO1QGmQ1:Q7XQ2HpB1000Q7nQ1MfBO2SGnQGnQGlQGaQ1eQ1:Q7XQ2HpB1000pB1000QGnO2QGmQ1DQ1:QBxQBxQGkQG`Q1eQ1DQ1:pB1000QBxO2SGoQA8QA7QA:QA=Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQFvQ5OQ6PO4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125pB012@SGpQ1DQ1DQ1EQ1DQFwQ6SO3pB1125pB112@SGqf0frp+01IO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O8O8Q1eQ7XQ5DQ5EO1O2O8Q2If0O6Q1EQ2HQ2IQ7nQ1MfBQGaQ5DQ5EO1O4O3Q5ZQ2HQ2IQ2HQ1EQ82Q2HQ82f0Q2|Q1CQ83fDQ2SQ19Q1Hp+01DfmO2SGrO2SGsQGfO3O2SGtQ88n0100000020100QGtO3pB012>QGmQ1:Q8@Q1Ci2z4datapB112zSGuQ83fCO1Q83fCO1Q2SQ19Q1IQGdQ1\O2SGvO2SGwQGeQ1eQ1:QGupB1000Q83fCO1O2QGmQ1DQ1:QBxQBxQGvQGdQGoQ1eQ1DQ1HQ1Hp+01Cp+01DO2p+01AO2SGxO2Q1EQ1DflQGxO3SGyeQGyQ;\Q@qQ1UO2Q1PQ1\Q@qO2Q;^Q1PQ1\QAcO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQGpQGqf0fsp+01JO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O8O8Q1EQGuQ83fCQGwO2Q83fCQGeO2O3Q5ZQGuQ83fDQ2SQ19Q1IQGrQ1\O2SGzO2SG{O2QGuQ1EQ82Q2|Q1Cf0QGfO1O2Q2|Q1CQ83fEQ2SQ19Q1Hp+01EfnO2SG|O2QGfO3O2SG}O3pB012LQ1aQ1DQGrQ1DQ1EQ82Q2|Q1CQ83fEQ4GQGfO3O2QG}O3pB0120Q1eQ82QGtO2QGzQByQGrO1O6Q83fDQGsO2f0O6pB212vQGjf0O6pB212vQGiQ8EQ<8O1SG~O6QGkQByQG`O1O6Q2SQ19Q1IQ1FQ19QGaO2Q=@O2O2Q59QG`Q=@O2O6Q8FQ19QGaQ=CO3SH0Q8IQGaQ4wQ=?O3O6Q1EQ82Q8JQ1MfBQH0Q5DQ5EO1QGcO5SH1Q2|Q1CQ83fBQGaQGfO3O2SH2O3eQ1EQ82QH1QH2Q82eO3Q2_Q1MQ2`p+01cp+01bp+01ap+01`p+01\p+01[p+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01OQDKp+01Hp+01Gp+01Fp+01Dp+01Cp+01Ap+01@QGYOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q<RQ2|Q1:Q2SQ19QGYO2O2Q2{O4Q?6Q?7O4Q@EQ2zQ1:Q@FQ2|Q1:Q2SQ19flO2O2SH3Q=YO4O4QANQ2zQ1:Q2zQ1:QAOQ=pQ=qO4Q?JQ2zQ1:Q?KQDLQ=TO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QH3Q2{O4Q>}Q>~O4Q?qQ2zQ1:Q?rQ2|Q1:QGeO2Q=KO4O4Q@cQ2zQ1:Q2zQ1:Q@dQG>Q=MO4Q?0Q2zQ1:Q?1Q2|Q1:Q2SQ19Q1Ip+01Ef~O2O2O2Q=OO4O4O4O4SH4p+01HQG@p+01GQ2lfCQ2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q12Q12Q12Q12QFjO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1SH5Q2sQ1>QH5O2O3SH6Q8^Q8_QFoQ=bQ=?O4SH7Q1KQ2yQH4p+01HQ2SQ19Q1JQ12Q12Q1;QG?O1O1O1O1SH8O2SH9p+01GQ2lQGgQ2mQ1MO1O7SH:Q1eQ3KQ2|Q1?QH6O2SH;O2Q1EQ3KQ3MQ1MQG@O2QH;O3dQ3OQ1EQ2HQ3PQH6O1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQH7Q1KO4O2SH<O2Q1EQ3TQ3WQH6O1QH<O3dQ8jQ1MQ2mQ1MO1fCQ8FQ19QGeQ=CO3Q5DQ5EO1QGcQGgQ1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q=OQ2|Q1:Q2SQ19Q@rO2O2Q2{O4Q?0Q?1O4Q@cQ2zQ1:Q@dQ2|Q1:Q2SQ19fmO2O2SH=Q=MO4O4QASQ2zQ1:Q2zQ1:QATQ>}Q>~O4Q?qQ2zQ1:Q?rQDAQ=KO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QH=Q2{O4Q?6Q?7O4Q@EQ2zQ1:Q@FQ2|Q1:QGsO2Q=YO4O4QANQ2zQ1:Q2zQ1:QAOQG>Q=qO4Q?JQ2zQ1:Q?KQ2|Q1:Q2SQ19Q1Ip+01Fp+01@O2O2O2Q=TO4O4O4O4p+01IQ8FQ19QG@Q8rO3p+01HQ2lO5f0O4O2pB012GQ3YQ3ZQH:O2SH>f0Q8tQH>O1O;Q8yQ1MfCQ7oQGdO1SH?QEOfMQ9fQ1:QH?QGwg03CiQGvQGdQ57Q1DQGvQGvQGdQ1eQ1DQGvO2Q9fQ1DQGdQGvQ9fQ1DQGvQGdQByQGdO1O4O4O6O3O4Q1EQ1:QGwQH?O3Q5ZQ1:QG{Q1:Q1EQ2HQ7nQ1MfEf0Q9OQ1BQEOO2SH@O4Q2IO3pB012>f2Q7oQGrO1f0O6pB212vO6Q1LQ1MQ83fCQH?QEOO3O2Q1eQ1DQ1HQ1Hp+01Dp+01EO2p+01BO2SHAO2Q1EQ1DfmQHAO3SHBeQHBQ;\QA;Q1UO2Q1PQ1\QA;O2Q;^Q1PQ1\Q2bQApQ1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ<cQ9@O3SHCQ5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ@wf1Q5KQ1DQ@xf5Q2OQ1DO1O4O4SHDQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5RQ5OQ5PQ1DQ5PQ1DQ2>Q<pO3Q7cO3O4Q2?O7SHEQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q90Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q6PO4Q2?O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1EQ1Df1Q1HQ1Hf0f4O2f2O2O3SHFQB2Q1PQ1\f5O2SHGQ=0Q1PQ1\QA4O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Lp+01Jp+01Iftp+01Kf6fxfyp+01@O9pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\QGrO2QEeQEdQ7JQ1PQ1IQ1Hp+01FfoO2SHHQ7LO2SHIQ1TO2Q1PQ1IQHHQ1JQ13O1O2SHJQ1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQHIQHJQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQHHQHHQ1eQ1DQHHO2Q7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<QEfQEgQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>QA{Q5IO2Q1{Q1|O1O3Q1}Q1|O1QHDQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QHEQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ<pQ7cO3Q2<Q2>O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ>ZQ2<Q9GO4Q2?O7SHKQ2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ6PQ7fO3Q2<Q9GO4Q2?O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQHFQ1PQ1If5f3O2SHLf1O2Q1PQFBf6O2SHMQ1PQ1If3Q1JQ13O1O2Q1TO2SHNQ1PQ1IQA4Q1JQ13O1O2Q1TO2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Mp+01Kp+01Jfup+01Lf6f~p+01Ap+01BO9pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQG|Q7LO2Q1TO2eQ1PQ1IQG|Q7KQH@O1SHOO2Q1TO2SHPeQHPQ9fQ1DQ1IQHHQ1\O2SHQQHHQByQHHO1O4Q9QQ1EQ1DQHHQHQO3O1Q9SQ9TQ9UQ1Hp+01HfqO2SHRQHOQHRQ9XQ;FQ2|Q1DQ1JQ13O1O2Q2CQ1DO1Q2CQ1DO1Q9SO5SHSf3f2Q9\Q1EQ1DQHRQ1IQHRQ1\O2SHTO3Q1^Q1EQ1DQ1IQHRQHOO2SHUQ1IQHRQ1JQ13O1O2SHVO3SHWQ9`O2f1Q9\QHWQ9`Q57Q1DQHVQ1IQHTQ1JQ13O1O2SHXQ1IQHRQ7PO2SHYQ9dQ1DQ1DQ9eQHRQHTf1O6Q9fQ1DQHYQHXQ9gQHRQ1\Q1JQ13O1O3O4O6Q9iO4O4Q9jQHRQHRQHUQHSO4eO7Q9kQHRQHOQHRQHSO4Q;LQ1MfIQ1Hp+01IfrO2SHZQEOQ1JQ13O1Q1Hp+01JQ1OO2SH[fMQ1JQ13O1Q7ZQ;PQ1PQ1\QHZO2SH\Q1^Q1PQ1IQHZQHOO2SH]Q1TO2SH^Q9jQHZQHZQH]QHSO4SH_O2SH`f0O3Q;PQH^QH_Q;VQH\QH`f0O3O3fLfKQ1eQ1DQ1HQ1Hp+01Ip+01JO2p+01GO2SHaO2Q1EQ1DfrQHaO3SHbeQHbQ;YQH@O1SHcQ1PQ1\QHOO2SHdQ;\Q1HQ1Hp+01Lp+01JO2Q1UO2SHeQ1UO2Q1PQ1\QHeO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01Np+01LO2Q1UO2Q1UO2SHfO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zp-0Q1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ9?Q<eO3SHgQ5IO2Q1{Q1|O1O3SHhQ1}Q1|O1Q5KQ1DQ5Lf1Q5KQ1DQ@xf3Q76O4O4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5SQ5OQ5PQ1DQ5PQ1DQ5RQ2>O3Q2=Q1DQ1WO2SHiO3O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<QHiO4Q2?O7SHjQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQFAQ2<Q2>O4Q2?O7Q2CQ25O1Q;`Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ:@Q2<QGSO4Q2?O7Q>XQ23Q1DO1Q24Q25Q25Q26f7O6O7O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PpB012Qp-0Q1DQ1DQ1DQ1DQ1DQ1EQ1Df2Q1HQ1Hf1f0O2f3O2O3Q=1Q1PQ<~f2O2Q;aQ1PQ1IQ1Hf3Q1OO2Q1JQ13O1O2QA4O2f8O2pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB112Qf0Q1PQ1IQ1Hp+01QfzO2SHkQ1JQ13O1O2QE^O2p+01Pp+01Ofzp+01Qp+01Rf7f~p+01FO9pB2126pB212BpB212CpB212DpB212EpB212MpB212NpB212=O>Q9zQ1MQ83fIQ7oQHZO1QEOO3QH[fMO4Q9lQ1MfJQ1Hp+01KQ1OO2SHlQ1IQ1Hp+01Jp+01KO2Q1OO2SHmQ7oQ1Hp+01JfsO2O1SHnQEOfKO7Q1NQ1MQ83fJQHnQEOO3QHlQHmO4Q83fKQ7oQ1Hp+01KftO2O1QEOO3Q1CQ9qQ1EQ1Cf0Q83fLQ7oQ1Hp+01LfuO2O1QEOO3O3Q2_Q1MQ2`p+01mp+01lp+01kp+01jp+01fp+01ep+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01Zp+01YQE?p+01Rp+01Qp+01Pp+01Np+01Mp+01Kp+01JQHfOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q?KQ2|Q1:Q2SQ19QHfO2O2Q2{O4QBSQBTO4QBVQ2zQ1:QBWQ2|Q1:Q2SQ19fvO2SHoO2SHpQAOO4O4QBYQ2zQ1:Q2zQ1:QBZQAPQAQO4QB[Q2zQ1:QB\QE@Q@FO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QHpQ2{O4QAdQAeO4QBLQ2zQ1:QBMQ2|Q1:Q2SQ19Q1Hp+01MfvO2O2O2Q@dO4O4QBGQ2zQ1:Q2zQ1:QBHQG>QATO4QBDQ2zQ1:QBEQ2|Q1:Q2SQ19Q1Ip+01Op+01IO2O2O2Q?rO4O4O4O4SHqp+01RQH9p+01QQ2lf1Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q1;Q12Q1;Q<2O1O1O1O1SHrO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1SHsQ2sQ1>QHsO2O3SHtQ<0g03EEQ2nQ1=Q8aQ2sQ1=Q1JQHrO1O2O3Q=aQ2nQ<1Q1JQFjO1SHuQ2sQ<1QHuO2O3SHvO4SHwQ1KQ2yQHqp+01RQ2HQ1:g03F7SHxQ19QHoQG2O3SHyQ2SQ19Q1JQ12Q12Q1;Q=hO1O1O1O1SHzO2SH{Q2SQ19Q1JQ12Q12Q12Q12Q<<O1SH|O1O1O1O1SH}O2SH~n0100000020000SI0p+01QQ2lf1Q2mQ1MO1O7Q1eQ3KQ2|Q1?QHtO2SI1O2Q1EQ3KQ3MQ1MQH9O2QI1O3dQ3OQ1EQ2HQ3PQHtO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQHwQ1KO4O2SI2O2Q1EQ3TQ3WQHtO1QI2O3dQ<FQ1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:QBFQBGQ2zQ1:QBHQBRQATO4O4QBJQBOO4Q2lQ2zQ1:Q2zQ1:QBUQBVQ2zQ1:QBWQ2|Q1:Q2SQ19Q1Hp+01NfwO2O2O2QAOO4O4QBYQ2zQ1:Q2zQ1:QBZQG>QAQO4QB[QB]O4O4O4p+01Sf0p+01RQ2lf2Q2mQ1MO1O7O2pB012HQ2HQ1:QHyQ8FQ19QH9Q3kQ<1Q19QHvO3O3Q8FQ19QH9Q8rO3n0100000020101QI0Q<KQHyQH8QHzQH}Q1KQ<1QHvQ1eQ1DQHzO2Q1eQ1DQH}O2O9O4QHyQ2HQ<LQ1EQ2HQHxQ19QBQQG2O3f0O3Q2HQ1EQ2HQHxQ19Q=ZQG2O3f0O3Q4DQ1MQ2`p+021p+020p+01op+01np+01jp+01ip+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]QDxp+01Vp+01Up+01Tp+01Rp+01Qp+01Op+01NQE<OIQ2yQ2zQ1:Q2zQ1:Q2zQ1:QE>QBkQ2zQ1:QBlQ=PQBTO4O4QCfQEAO4Q2lQ2zQ1:Q2zQ1:QEBQBJQ2zQ1:QBKQ2|Q1:Q2SQ19QHkO2O2QAeO4O4QCEQ2zQ1:Q2zQ1:QCFQG>QBEO4QBGQEEO4O4O4p+01VQ2HQ1:f1QH{QH~n0100000020000p+01UQ2lf5Q2mQ1MO1O7O3i2{2K5pB112{f1Q1EQ2HQHxQ19QBpQG2O3SI3Q2IO3Q1eQ1DQ1cO2Q1EQ1DQ1cQ7|Q19QG2O2SI4O3SI5dSI6QI5Q1aQ1DQI4Q1DQ1EQ2Hg03FdSI7Q7|Q19Q=rO2f0O2SI8Q2IO3pB0120f1Q1cf0O6Q1EQ2HQI7Q7|Q19Q=FO2Q1cO2SI9Q2IO3Q1DQ1DQ1^Q1EQ2HQI7f1f0O2SI:Q2IO3Q1Vf2f1O2pB1000SI;Q1Vf1f0O2Q1EQ2HQI7f2f1O2SI<Q2IO3SI=pB1000QI=Q1Vf3f2O2pB1000g03GAf1f0O2f1n2001000000120000000pB012IpB012JQ1DQ1DQI;pB112IpB112Jf0Q7|Q19Q@4O2SI>Q1cf1O3SI?Q1VQI>Q1cO2Q5ZQ1DQ7|Q19Q>iO2SI@Q1DQ1Vf0Q1cO2SIApB0120f0f}g03Gap,4CE__f}Q1eQ1DQ1HQ1Hp+01Tp+01UO2p+01RO2SIBO2Q1EQ1Df}QIBO3SICeQICQ;\QDtQ1UO2Q1PQ1\QDtO2Q;^Q1PQ1\QDbO2pB1000pB1000Q1iQ1RQ1JQ4iO1SIDO2Q1kQ1PQ1\QIDO2Q1VQ1\Q1QQ1RQIDO2SIEO2pB1000pB1000Q1nQ1oQ1pQ1RQIDf1O3pB0000pB0121Q1nQ1oQ1PQ1\QIEO2pB1000pB1121Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ<jQ1}Q1|O1Q<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<tQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<uQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q2@Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q2AQ2DQ1DQ2EQ11Q4iO1O3O4Q2?O7O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ<zQ<|Q<}Q=0Q1^Q=1Q1Vf4QIEO2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01^p+01\p+01]p+01[p+01Gf8p+01Op+01Pp+01RO9pB2126pB212BpB212CpB212DpB212EpB212MpB212Si2|7__sat38pB212|pB212=O3SIFO6Q1Vf}Q1cO2Q2_Q1MQ2`p+025p+024p+023p+022p+01np+01mp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01aQDRp+01Zp+01Yp+01Xp+01Vp+01Up+01Sp+01RQDuOIQ2zQ1:Q2zQ1:Q2zQ1:QDwQCjQ2zQ1:QChQ?2QBWO4O4QCwQDzO4SIGQ2lQ2zQ1:Q2zQ1:QD{QCTQ2zQ1:QCbQ2|Q1:Q2SQ19Q1Hp+01Uf~O2O2O2QBMO4O4SIHQCZQ2zQ1:Q2zQ1:QCXQG>QBHO4QCEQD~O4O4O4p+01ZQH{p+01YQ2lf9Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q@SO1O1O1O1O1O1O1SIIO1O1O1O1O1O1O1O1SIJQ2sQ1>QIJO2O3SIKQ4tQ2\Q2nQ1=Q4vQ2sQ1=Q1JQIIO1O2O3Q@XQ=?O4SILQ1KQ2yQ2zQ1:QIGQ2lQ2zQ1:QIHQCZQ2zQ1:Q2zQ1:QCXQ?2QBHO4QCEQD~O4O4O4p+01ZQ>8p+01YQ2lf9Q2mQ1MO1O7Q1eQ3KQ2|Q1?QIKO2SIMO2Q1EQ3KQ3MQ1MQH{O2QIMO3dQ3OQ1EQ2HQ3PQIKO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQILQ1KO4O2SINO2Q1EQ3TQ3WQIKO1QINO3dQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:QDkQCZQ2zQ1:QCXQ?MQBHO4O4QC\QDnO4Q2lQ2zQ1:Q2zQ1:QDoQCjQ2zQ1:QChQ2|Q1:Q2SQ19Q1Hp+01Vp+01@O2O2O2QBWO4O4QCwQ2zQ1:Q2zQ1:QClQ3dQBZO4QCfQDsO4O4O4p+01[Q>8p+01ZQ2lf:Q2mQ1MO1O7O2pB012?Q2[Q2\Q>{Q=CO3SIOQ>{Q57Q1:QIOQ2SQ19Q1If~Q1\O2SIPO2SIQQ>{Q57Q1:QIOQ2SQ19Q1IQ1FQ19Q>{O2Q1\O2O2QIQQ58Q>{Q4wQ=?O3Q59f~Q1\O2O6Q9dQ1DQ1:QBxQIPf~QByf~O1O6O6O5Q>=Q1Mf9Q1Hp+01VQ1OO2SIRQ5=Q1BQ8up+01RO1Q8vO3SISQ1\Q5DQ5EO1f;Q1eQ1DQ1HQ1Hp+01Up+01VO2SITp+01SO2SIUO2Q1EQ1Df~QIUO3SIVeSIWQIVQ;\QDhQ1UO2SIXQ1PQ1\QDhO2Q;^Q1PQ1\QD[O2pB1000pB1000SIYQ7IpB212MpB212=QIWQIVQ7JQ>JQ>NQ>OQ>PQ>SQ>LQ1DQ;\QDZQ1UO2Q1PQ1\QDZO2Q;^Q1PQ1\QDFO2pB1000pB1000Q>\pB212SpB212TpB212UO4pB212=Q>GQ>IQ9OQ1BQISO2O2eO9Q1EQ>]Q>^Q1Mf9Q7oQ1IQIRQ1\O2O1Q5DQ5EO1O4Q2|Q8@Q>_Q1BQ5DQ5EO1Q>`Q1BQ>HQ1\O1QISO3O3O2O3Q1eQ1DQ1HQ1Hp+01Vp+01WO2SIZp+01TO2SI[O2Q1EQ1Dp+01@QI[O3SI\eSI]QI\Q;\QDaQ1UO2SI^Q1PQ1\QDaO2Q;^Q1PQ1\QDPO2pB1000pB1000SI_Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+01^O1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1Ip+01WQ7rO2Q1IQ1Hp+01WQ1OO2SI`Q1\O2O3Q1aQ1DQ1IQ1Hp+01XQ1OO2SIaQ1\O2Q1DQ1EQ>]Q>^Q1Mf<Q7of0O1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8up+01UO1Q8vO3SIbO2SIcO3pB0120f1Q1Ip+01XQ7rO2SIdf0O6Q1EQ>]Q>^Q1Mf;Q7oQIdO1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8up+01TO1Q8vO3O2O3Q1aQ1:Q7zQD0Q81O2Q1:Q1EQ>jQ1@Q8@Q>jQ>^Q1Mf=f0Q5DQ5EO1O4Q>mQ2ln10112G00021112V00Q2|Q1:Q>nQ8up+01VO1O1SIeO2SIfO3pB012>SIgQ1aQ1:Q2SQ19Q1Ip+01YQ81O2O2QIgQ1aQ>]QIcQ>]Q1EQ>jQ>rQIfO3pB012LQ1aQ1:Q>nQ8up+01UO1O1SIhQ1:Q1EQ>jQ3dQIfO3pB012>Q1eQ>jQ2|Q1:QIhO2SIiO2Q63Q1AQ19Q85Q19Q86Q1AQ>kQIbO1O4O3Q>uQ8up+01UO1O1O6Q>^Q1Mf<Q2SQ19Q1Ip+01YQ7rO2O2Q5DQ5EO1O4f0O6Q2SQ19Q1IQ1FQ19QD0O2SIjQ81O2O2Q59p+01YQ81O2O6Q8FQ19QD0Q8GO3SIkQ8IQD0Q4wQ80O3O6Q1EQ>jQ>xQ1Mf<QIkQ5DQ5EO1Q>yO5SIlQIiO3eQ1EQ>jQIlQIiQ>jeO3Q2_Q1MQ2`p+029p+028p+027p+026p+022p+021p+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01eQCup+01^p+01]p+01\p+01Zp+01Yp+01Wp+01VQDPOISImQ2zQ1:Q2zQ1:Q2zQ1:QDQQCcQ2zQ1:QCdQ@fQBlO4O4QCmQDTO4SInQ2lQ2zQ1:Q2zQ1:QDUQC\Q2zQ1:QC]Q2|Q1:Q2SQ19Q1Hp+01Yp+01CO2O2O2QBKO4O4SIoQCQQ2zQ1:Q2zQ1:QCRQ@fQCFO4QCZQDYO4O4SIpO4p+01^Q>8p+01]Q2lf=Q2mQ1MO1Q?=Q??Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:QDQQCcQ2zQ1:QCdQIfQBlO4O4QCmQDTO4Q2lQIpO4p+01^Q?@p+01]Q2lf=Q2mQ1MO1O7SIqQ?CQ?DQ?FQ?GQ1MQ2mQ1MO1f=Q8FQ19QCuQ8GO3Q5DQ5EO1Q>yQIeQ1:Q3YQ8lQ3UQ8kQ1CQ8mQ?HQ1=Q1:Q?>f0Q2zQ1:Q2zQ1:Q2zQ1:QDGQCQQ2zQ1:QCRQDLQCFO4O4QC^QDJO4SIrQ2lQ2zQ1:Q2zQ1:QDMQCcQ2zQ1:QCdQ2|Q1:Q2SQ19Q1Hp+01Zp+01DO2O2O2QBlO4O4SIsQCmQ2zQ1:Q2zQ1:QCnQDLQCpO4QCwQDOO4O4SItO4O5p+01_Q?Tp+01^Q2lO5f>O4O2pB012GQ3YQ3ZQIqO2SIuf0Q8tQIuO1O;Q1aQ1:Q2dp+01VO1Q1:Q4DQ1MQ2`p+02:p+029p+028p+027p+023p+022p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fQCVp+01_p+01^p+01]p+01[p+01Zp+01Xp+01WQDFOISIvQ2yQ2zQ1:Q2zQ1:Q2zQ1:QDGQCQQ2zQ1:QCRQ3dQCFO4O4QC^QDJO4Q2lQItO4p+01_Q?@p+01^Q2lf>Q2mQ1MO1O7O3pB012>Q1aQ1:Q?WQ2dp+01VO1Q?YO2Q1:Q1EQ1:f0Q2SQ19Q2NQ1FQ19Q2dp+01WO1O2SIwQ1ZO2O2SIxO3pB012>Q1eQ1:Q2SQ19Q2NQ1FQ19Q2dp+01VO1O2Q1ZO2O2SIyO2Q2[Q?]Q2dp+01VO1Q?^O3SIzQ?`Q2dp+01VO1Q4wQ?XO3O6Q1EQ1:QIzQIyQ1:eO3Q2_Q1MQIvQ2zQ1:Q2zQ1:Q2zQ1:QDGQCQQ2zQ1:QCRQ2|Q1:Q2dp+01WO1O2QCFO4O4QC^QDJO4Q2lQItO4p+01_Q?@p+01^Q2lf>Q2mQ1MO1Q?dQ?eQ1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:QDGQCQQ2zQ1:QCRQ2|Q1:QIxO2QCFO4O4QC^QDJO4Q2lQItO4p+01_Q?hp+01^Q2lf>Q2mQ1MO1O7Q?jQ?kQ?mQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:QD:QCmQ2zQ1:QCnQ3dQCpO4O4QCeQD?O4Q2lQ2zQ1:Q2zQ1:QDBQCQQ2zQ1:QCRQ2|Q1:Q2SQ19Q1Hp+01[p+01EO2O2O2QCFO4O4SI{QC^Q2zQ1:Q2zQ1:QC_QDAQCbO4QC\QDDO4O4SI|O4p+01`Q?hp+01_Q2lf?Q2mQ1MO1O7O2pB012?Q2[Q?]Q2dp+01WO1Q?^O3QIxf0O5Q1aQ1Dp+01WQ1DQ4DQ1MQ2`p+02;p+02:p+029p+028p+024p+023p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gQD=p+01`p+01_p+01^p+01\p+01[p+01Yp+01XQD9OISI}Q2yQ2zQ1:Q2zQ1:Q2zQ1:QD:QCmQ2zQ1:QCnQ?{QCpO4O4QCeQD?O4Q2lQI|O4p+01`Q?hp+01_Q2lf?Q2mQ1MO1O7O3pB0120Q1aQ1Dp+01WQ1DQ4DQ1MQI}Q2yQ2zQ1:Q2zQ1:Q2zQ1:QD:QCmQ2zQ1:QCnQ4HQCpO4O4QCeQD?O4Q2lQI|O4p+01`Q?hp+01_Q2lf?Q2mQ1MO1O7O3pB0120Q1aQ1:Q?|QDKQ?~O2Q1:Q1EQ1:f0Q2SQ19QERQAJQ1cO2O2SI~O3pB012>Q1eQ1:Q2SQ19QERQ1FQ19QDKO2Q1cO2O2SJ0O2Q2[Q@0QDKQ@1O3SJ1Q@3QDKQ?}O2O6Q1EQ1:QJ1QJ0Q1:eO3Q2_Q1MQI}Q2zQ1:QD@Q2lQI|O4p+01`Q?hp+01_Q2lf?Q2mQ1MO1Q@:Q@;Q1KQ2yQ2zQ1:QD@Q2lQ2zQ1:QI{QC^Q2zQ1:Q2zQ1:QC_Q2|Q1:QI~O2QCbO4QC\QDDO4O4O4p+01`Q@<p+01_Q2lf?Q2mQ1MO1O7Q@>Q@?Q@AQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:QD4Q2lQ2zQ1:Q2zQ1:QD5QCmQ2zQ1:QCnQ2|Q1:Q2SQ19Q1Hp+01\p+01FO2O2O2QCpO4O4SJ2QCeQ2zQ1:Q2zQ1:QCgQ3dQChO4QCcQD7O4O4O4p+01aQ@<p+01`Q2lf@Q2mQ1MO1O7O2pB012?Q2[Q@0QA?Q@1O3QI~f0O5Q1aQ1Dp+01EQ1DQ4DQ1MQ2`p+02<p+02;p+02:p+029p+025p+024p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hQD2p+01ap+01`p+01_p+01]p+01\p+01Zp+01YQC~OISJ3Q2yQ2zQ1:QD4Q2lQ2zQ1:QJ2QCeQ2zQ1:Q2zQ1:QCgQ2|Q1:Q2SQ19QESO2O2QChO4QCcQD7O4O4O4p+01aQ@<p+01`Q2lf@Q2mQ1MO1O7O3pB0120Q1aQ1DQGMp+01EQ1dO2SJ4Q1DQ4DQ1MQJ3Q2yQ2zQ1:QD4Q2lQ2zQ1:QJ2QCeQ2zQ1:Q2zQ1:QCgQ4HQChO4QCcQD7O4O4O4p+01aQ@<p+01`Q2lf@Q2mQ1MO1O7O3pB0120Q1aQ1:Q@LQ2SQ19QJ4O2SJ5QD;O2Q1:Q1EQ1:f0Q2SQ19Q@MQ1FQ19Q2SQ19QGMp+01FQ1dO2SJ6O2SJ7O2SJ8QIjO2O2SJ9O3pB012>Q1eQ1:Q2SQ19Q@MQ1FQ19QJ5O2Q1FQ19QD;O2O2O2SJ:O2Q2[Q@PQJ5QD;O3SJ;Q@RQJ5QD;O2O6Q1EQ1:QJ;QJ:Q1:eO3Q2_Q1MQJ3Q2zQ1:QD4Q2lQ2zQ1:QJ2QCeQ2zQ1:Q2zQ1:QCgQ2|Q1:QJ7O2QChO4QCcQD7O4O4O4p+01aQ@<p+01`Q2lf@Q2mQ1MO1Q@WQ@YQ1KQ2yQ2zQ1:QD4Q2lQ2zQ1:QJ2QCeQ2zQ1:Q2zQ1:QCgQ2|Q1:QJ9O2QChO4QCcQD7O4O4O4p+01aQ@[p+01`Q2lf@Q2mQ1MO1O7Q@]Q@^Q@`Q3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:QCzQ2lQ2zQ1:Q2zQ1:QC{QC^Q2zQ1:QC_Q2|Q1:Q2SQ19Q1Hp+01]p+01GO2O2O2QCbO4O4SJ<QCSQ2zQ1:Q2zQ1:QCUQ3dQCXO4QCQQC|O4O4O4p+01bQ@[p+01aQ2lfAQ2mQ1MO1O7O2pB012?Q2[Q@PQJ7QD0O3QJ9f0O5Q1aQ1DQJ6Q1DQ4DQ1MQ2`p+02=p+02<p+02;p+02:p+026p+025p+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01iQCxp+01bp+01ap+01`p+01^p+01]p+01[p+01ZQCtOISJ=Q2yQ2zQ1:QCzQ2lQ2zQ1:QJ<QCSQ2zQ1:Q2zQ1:QCUQ2|Q1:Q2SQ19Q@Mf0Q1FQ19QCuO2O2O2O2QCXO4QCQQC|O4O4O4p+01bQ@[p+01aQ2lfAQ2mQ1MO1O7O3pB0120Q1aQ1Dp+01YQ1DQ4DQ1MQJ=Q2yQ2zQ1:QCzQ2lQ2zQ1:QJ<QCSQ2zQ1:Q2zQ1:QCUQ2|Q1:Q2SQ19Q@MQGMp+01GQ1dO2f0O2O2O2QCXO4QCQQC|O4O4O4p+01bQ@[p+01aQ2lfAQ2mQ1MO1O7O3pB0120Q1aQ1DQ1IQ2Np+01YQ1ZO2QERp+01FQ1cO2O2Q1DQ4DQ1MQJ=Q2yQ2zQ1:QCzQ2lQ2zQ1:QJ<QCSQ2zQ1:Q2zQ1:QCUQ4HQCXO4QCQQC|O4O4O4p+01bQ@[p+01aQ2lfAQ2mQ1MO1O7O3pB0120Q7BQ1Mf@Q1Hp+01]Q1OO2SJ>Q1IQ1Hp+01\p+01]O2SJ?Q1OO2Q1\Q5DQ5EO1fAQ1eQ1DQ1HQJ?p+01ZO2SJ@O2Q1EQ1Dp+01FQJ@O3SJAeSJBQJAQ;\QCsQ1UO2SJCQ1PQ1\QCsO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01`p+01^O2Q1UO2Q1UO2O2pB1000pB1000SJDQ7IpB212MpB212=QJBQJAQ7JQ1PQ7MQ1IQ1Hp+01]p+01^O2SJEQ1OO2SJFO2Q1PQ7PQJFO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ7MQ7PQ7\QJFQJFQ1eQ1DQJFO2O<QJCQJDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQHhQ1}Q1|O1Q5KQ1DQ5KQ1DQ5KQ1DQ76f4Q2OQ1DO1O4SJGf2Q5MO4f1Q2OQ1DO1O4SJHQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7eQ2CQ25O1Q@~O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FQ1DQ1DQ1DQ1DQ7jQ7kQG]Q1PQ7PQ1IQ1Hf3f4O2Q1OO2O2pB1000pB1000pB1000pB1125pB112@pB112ApB112Ff0p+01bp+01ap+01dp+01cp+01Qp+01Vp+01XO7pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1Mf@Q7oQ1IQJ>Q1\O2O1Q5DQ5EO1O4Q2IO3Q1eQ1DQ1HQJEp+01[O2SJIO2Q1EQ1Dp+01GQJIO3SJJeQJJQ;\QCOQ1UO2Q1PQ1\QCOO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01ap+01_O2Q1UO2Q1UO2SJKO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+01eO1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1Ip+01^Q7rO2Q1IQ1Hp+01^Q1OO2Q1\O2O3Q1aQ1DQ1IQ1Hp+01_Q1OO2Q1\O2Q1DQ1EQ2HQ7nQ1MfCQ7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1Ip+01_Q7rO2SJLf0O6Q1EQ2HQ7nQ1MfBQ7oQJLO1Q5DQ5EO1O4Q2IO3Q1aQ1:Q7zQ2SQ19p+01`O2SJMQ81O2Q1:Q1EQ82Q2HQ82Q7nQ1MfDf0Q5DQ5EO1O4Q2|Q1CQ83fDf0Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ2SQ19Q1IQ2Np+01]Q1ZO2SJNQERp+01JQ1cO2SJOO2SJPO2SJQO4O2O2SJRO3O2Q88n0100000020100Q2|Q1CQ83fDQ2SQ19Q1Ip+01aQ7rO2SJSO2SJTQ8;QJQO1O3SJUO2SJVO3pB012>SJWQ1aQ1:Q2SQ19Q1Ip+01`Q81O2O2QJWQ1aQ8@Q8;Q2SQ19Q1IQ2Np+01\Q1ZO2QERp+01IQ1cO2O2O2SJXO1SJYQ8@Q1EQ82Q2HQ82Q7nQ1MfDQJTQ5DQ5EO1O4Q2|Q1CQ83fDQJTf0O3O2Q88n0100000020000QJVO3pB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0QJVQ88n0100000020100QJVO3pB012>Q1eQ82Q2|Q1CQ83fCQ2SQ19Q1Ip+01`Q7rO2O2SJZQJYO3O2SJ[O2Q7nQ1MfCQJZQ5DQ5EO1O4f0O6Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQJXO4O2O2SJ\Q8EQJXO1O6Q2SQ19Q1IQ1FQ19QJMO2Q81O2O2Q59p+01`Q81O2O6Q8FQ19QJMQ8GO3SJ]Q8IQJMQ4wQ80O3O6Q1EQ82Q8JQ1MfCQJ]Q5DQ5EO1QJ\O5SJ^QJ[O3eQ1EQ82QJ^QJ[Q82eO3Q2_Q1MQ2`p+02@p+02?p+02>p+02=p+029p+028p+025p+024p+023p+022p+021p+020p+01op+01np+01mp+01lQ2SQ19p+01aO2SJ_p+01ep+01dp+01cp+01ap+01`p+01^p+01]QJKOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCbQ2|Q1:Q2SQ19QJKO2O2Q2{O4QC^QC_O4QCYQ2zQ1:QC[QD3QC]O4O4Q2|Q1:p+02@O2SJ`Q2zQ1:Q2zQ1:Q2zQ1:Q2{QC\Q2{O4SJaQCQQCRO4QCSQ2zQ1:QCUQ2|Q1:QJ_O2SJbQCXO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+01JO2O2Q2{O4QCmQCnO4QCiQ2zQ1:QCkQ2|Q1:Q2SQ19Q1Hp+01`p+01JO2O2O2QClO4O4Q2|Q1:p+02?O2SJcQ2zQ1:Q2zQ1:Q2zQ1:Q2{QCwQ2{O4SJdQ2|Q1:QJQO2QCdO4QCeQ2zQ1:QCgQ2|Q1:Q2SQ19Q1Ip+01bp+01\O2SJeO2O2QChO4O4O4O4SJfp+01eQ@[p+01dQ2lfDQ2mQ1MO1QAYQAZQ1KQ2yQJfp+01eQA[p+01dQ2lQJUQ2mQ1MO1O7SJgQA^QA_QAaQ8jQ1MQ2mQ1MO1fDQ8FQ19QJ_Q8GO3Q5DQ5EO1QJRQJUQ1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QChQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01bp+01`O2Q1UO2SJhQ1UO2SJiO2O2Q2{O4QCeQCgO4QJcQ2zQ1:QJdQCyQCdO4O4Q2|Q1:p+02AO2SJjQ2zQ1:Q2zQ1:Q2zQ1:Q2{QCcQ2{O4SJkQCmQCnO4QCiQ2zQ1:QCkQ2|Q1:Q2SQ19p+01bO2SJlO2SJmQClO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QBIQ2{O4QC^QC_O4QCYQ2zQ1:QC[Q2|Q1:Q2SQ19Q1Hp+01ap+01KO2O2O2QC]O4O4QJ`Q2zQ1:Q2zQ1:QJaQ2|Q1:Q2SQ19Q1IQ2Np+01^Q1ZO2QERp+01KQ1cO2SJnO2O2O2QCRO4QCSQ2zQ1:QCUQ2|Q1:Q2SQ19Q1Ip+01cp+01]O2SJoO2O2QCXO4O4O4O4SJpp+01fQAip+01eQ2lO5f0O4O2pB012GQ3YQ3ZQJgO2SJqf0Q8tQJqO1O;Q1aQ8@Q5=Q1BQ8uQJPO1Q8vO3SJrQ8@Q4DQ1MQ2`p+02Ap+02@p+02?p+02>p+02:p+029p+026p+025p+024p+023p+022p+021p+020p+01op+01np+01mQJlp+01fp+01ep+01dp+01bp+01ap+01_p+01^QJiOIQ2yQJpp+01fQA[p+01eQ2lQ83fEQ2SQ19Q1Ip+01bQ7rO2SJsO2f0O3Q2mQ1MO1O7O3pB012KQ8yQ1MfDQ7oQJSO1SJtQJrfLf1O6Q1LQ1MQ83fDQJtQJrO3O2Q1eQ1DQ1HQ1Hp+01ap+01bO2p+01_O2SJuO2Q1EQ1Dp+01KQJuO3SJveQJvQ;\Q1HQ1Hp+01cp+01aO2Q1UO2SJwQ1UO2Q1PQ1\QJwO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01ep+01cO2Q1UO2SJxQ1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ93Q96f0p+01gp+01ip+01Wp+01]O4pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\QJsO2Q1eQ1DQ1HQ1Hp+01bp+01cO2p+01`O2SJyO2Q1EQ1Dp+01LQJyO3SJzeQJzQ7JQ1PQ1IQ1Ip+01dQ7rO2SJ{Q7LO2SJ|Q1TO2Q1PQ1IQJ{Q1JQ13O1O2SJ}Q1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQJ|QJ}Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQJ{QJ{Q1eQ1DQJ{O2SJ~Q7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<Q;\Q1HQ1Hp+01dp+01bO2Q1UO2SK0Q1UO2Q1PQ1\QK0O2Q;^Q1PQ1\Q2bQ1HQ1Hp+01fp+01dO2Q1UO2SK1Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ<cQAzO3SK2Q5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ5KQ1DQJGf4Q5MO4f1Q5KQ1DQ5Lf4Q2OQ1DO1O4O4SK3Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9FQ2CQ25O1QA~O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FQ1DQ1DQ1DQ1DQ2MQ9KQ1PQFBf2O2Q1PQ1If5Q1JQ13O1O2Q1TO2Q1PQ1IQ1If4Q7rO2Q1JQ13O1O2Q1TO2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112Ff0p+01hp+01ip+01gp+01jp+01Wp+01\p+01^p+01_O8pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQ1Ip+01cQ7rO2SK4Q7LO2Q1TO2eQ1PQ1IQK4Q7KQ9OQ1BQ5=Q1BQ8uQ1IQ2Np+01_Q1ZO2QERp+01LQ1cO2O2O1Q8vO3O2O1O2Q1TO2SK5eQK5QJ~Q9QQ1EQ1DQJ{QJ{O3O1Q9SQ9TQ9UQ1Ip+01fQ7rO2SK6Q7KQ9OQ1BQ5=Q1BQ8uQ1IQ2Np+01bQ1ZO2QERp+01OQ1cO2O2O1Q8vO3O2O1SK7p+01fQ9[f3f2Q9\Q1EQ1DQK6QK6O3Q1^Q1EQ1DQ1IQK6QK7O2SK8Q1Ip+01fQ9YO2O3SK9Q9`O2f1Q9\QK9Q9`Q57Q1DQ1IQK6Q1JQ13O1O2SK:QK:Q1Ip+01fQ9bO2SK;Q9dQ1DQ1DQ9eQK6QK6f1O6Q9fQ1DQK;QK:Q9gp+01fQ7rQ1JQ13O1O3O4O6Q9iO4O4Q9jp+01fQK6QK8Q9[O4eO7Q9kQK6QK7p+01fQ9[O4Q9lQ1MfJQ1Hp+01gQ1OO2SK<Q1IQ1Hp+01fp+01gO2Q1OO2SK=Q7oQ1Ip+01gQ7rO2O1SK>Q5=Q1BQ8uQ1IQ2Np+01cQ1ZO2QERp+01PQ1cO2O2O1Q8vO3SK?fKO7Q1NQ1MQ83fJQK>QK?O3QK<QK=O4Q83fKQ7oQ1Ip+01hQ7rO2O1Q5=Q1BQ8uQ1IQ2Np+01dQ1ZO2QERp+01QQ1cO2O2O1Q8vO3O3Q1CQ9qQ1EQ1Cf0Q83fLQ7oQ1Ip+01iQ7rO2O1Q5=Q1BQ8uQ1IQ2Np+01eQ1ZO2QERp+01RQ1cO2O2O1Q8vO3O3O3Q2_Q1MQ2`p+02Ip+02Hp+02Gp+02Fp+02Bp+02Ap+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026p+025Q2SQ19p+01jO2SK@p+01np+01mp+01lp+01jp+01ip+01gp+01fQ2bQ1HQ1Hp+01jp+01hO2Q1UO2SKAQ1UO2SKBOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCgQ2|Q1:Q2SQ19QKBO2O2Q2{O4Q2|Q1:p+02CO2SKCQ2zQ1:Q2{QCmQ2{O4SKDO4Q2|Q1:p+02GO2SKEQ2zQ1:Q2zQ1:Q2{QCiQ2{O4SKFQ2|Q1:Q2SQ19p+01fO2O2SKGQJdO4O4Q2|Q1:p+02IO2SKHQ2zQ1:Q2zQ1:Q2zQ1:Q2{QJcQ2{O4SKIQJjQJkO4Q2|Q1:p+02EO2SKJQ2zQ1:Q2zQ1:Q2{QCeQ2{O4SKKQ2|Q1:QK@O2SKLQCkO4O4O4SKMQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QDmQ2{O4Q2|Q1:p+02BO2SKNQ2zQ1:Q2{QCQQ2{O4SKOO4Q2|Q1:p+02FO2SKPQ2zQ1:Q2zQ1:Q2{QCSQ2{O4SKQQ2|Q1:Q2SQ19Q1Hp+01ip+01SO2O2O2QC[O4O4SKRQ2|Q1:p+02HO2SKSQ2zQ1:Q2zQ1:Q2zQ1:Q2{QCYQ2{O4SKTQ2|Q1:Q2SQ19Q1IQ2Np+01fQ1ZO2QERp+01SQ1cO2O2O2O2QJaO4Q2|Q1:p+02DO2SKUQ2zQ1:Q2zQ1:Q2{QC^Q2{O4SKVQ2|Q1:Q2SQ19Q1Ip+01kp+01eO2SKWO2O2QCUO4SKXO4O4O4p+01nQA[p+01mQ2lf1Q2mQ1MO1QB`QBaQ1KQ2yQ2zQ1:QKMQ2lQ2zQ1:QKRQKSQ2zQ1:Q2zQ1:QKTQKLQJaO4QKUQKXO4O4O4p+01nQBbp+01mQ2lf1Q2mQ1MO1O7QBdQBeQBgQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCUQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01kp+01iO2Q1UO2SKYQ1UO2SKZO2SK[O2Q2{O4QKUQKVO4QKSQ2zQ1:QKTQ2|Q1:Q2SQ19p+01gO2SK\O2SK]QJaO4O4Q2|Q1:p+02JO2SK^Q2zQ1:Q2zQ1:Q2zQ1:Q2{QJ`Q2{O4SK_QKNQKOO4QKPQ2zQ1:QKQQ2|Q1:Q2SQ19p+01kO2SK`O2SKaQC[O4O4O4SKbQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QDdQ2{O4QKCQKDO4QKEQ2zQ1:QKFQ2|Q1:Q2SQ19Q1Hp+01jp+01TO2O2SKcO2QJdO4O4SKdQKHQ2zQ1:Q2zQ1:QKIQ3dQJkO4QKJQ2zQ1:QKKQ2|Q1:Q2SQ19Q1Ip+01lp+01fO2SKeO2SKfO2QCkO4SKgO4O4O4p+01oQBbp+01nQ2lf2Q2mQ1MO1O7O2pB012?Q2[Q2\QK@Q=CO3SKhQK@Q57Q1:QKhQ2SQ19Q1Ip+01jQ1\O2SKiO2SKjQK@Q57Q1:QKhQ2SQ19Q1IQ1FQ19QK@O2Q1\O2O2QKjQ58QK@Q4wQ=?O3Q59p+01jQ1\O2O6Q9dQ1DQ1:QBxQKip+01jQByp+01jO1O6O6O5Q1aQ1:Q7zp+02IQ=@O2Q1:Q1EQ1:QB}QB~p+02JO1O3pB012>Q1aQ1DQ1FQ19p+02IO2SKkQ1DQ1EQ1:QC2QB~p+02JO1O3pB0120Q1aQ1:p+02IQ1:Q1EQ1:QC3QB~p+02JO1O3pB012>Q1eQ1:QB~p+02IO1O2Q2SQ19QKkO2QC4p+02IO1O6Q1IQKkQ1\O2QByQKkO1O6Q8FQ19p+02IQ=CO3SKlQ8Ip+02IQ4wQ=?O3O6Q1EQ1:QBzQ19QKlQB|O3QB~p+02IO1Q1:eO3Q2_Q1MQ2`p+02Jp+02Ip+02Hp+02Gp+02Cp+02Bp+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026QK`p+01op+01np+01mp+01kp+01jp+01hp+01gQKZOISKmQ2zQ1:QKbQ2lQ2zQ1:QKdQKHQ2zQ1:Q2zQ1:QKIQKaQJkO4QKJQKgO4O4O4SKnp+01oQBbp+01nQ2lf2Q2mQ1MO1QC9QC;Q1KQ2yQKnp+01oQB~p+02JO1p+01nQ2lf2Q2mQ1MO1O7SKoQC>QC?QCAQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCkQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01lp+01jO2Q1UO2Q1UO2SKpO2SKqO2Q2{O4QKJQKKO4QKHQ2zQ1:QKIQ2|Q1:Q2SQ19p+01hO2SKrO2SKsQJkO4O4Q2|Q1:p+02KO2SKtQ2zQ1:Q2zQ1:Q2zQ1:Q2{QJjQ2{O4SKuQKCQKDO4QKEQ2zQ1:QKFQ2|Q1:Q2SQ19p+01lO2SKvO2SKwQJdO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QD]Q2{O4QKUQKVO4QKSQ2zQ1:QKTQ2|Q1:Q2SQ19Q1Hp+01kp+01UO2O2SKxO2QJaO4O4QK^Q2zQ1:Q2zQ1:QK_QKwQKOO4QKPQ2zQ1:QKQQ2|Q1:Q2SQ19Q1Ip+01mp+01gO2O2SKyO2QC[O4O4O4O4SKzp+020f0p+01oQ2lf3Q2mQ1MO1O7O2pB012?QBzQ19Q8FQ19p+02JQ=CO3QB|O3QB~p+02JO1f0O5QCLQ1MQKmQKoQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKuQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02:p+028O2Q1UO2SK{Q1UO2SK|O2O2Q2{O4Q2|Q1:p+02SO2SK}Q2zQ1:Q2{QKHQ2{O4SK~O4Q2|Q1:p+02WO2SL0Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+02MO2SL1Q2{O4SL2Q2|Q1:Q2SQ19p+026O2SL3O2SL4Q2zQ1:Q2{QKJQ2{O4SL5O4O4Q2|Q1:p+02YO2SL6Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+02OO2SL7Q2{O4SL8Q2|Q1:p+02QO2SL9Q2zQ1:Q2{QKEQ2{O4SL:O4Q2|Q1:p+02UO2SL;Q2zQ1:Q2zQ1:Q2{QKtQ2{O4SL<Q2|Q1:Q2SQ19p+02:O2SL=O2SL>Q2zQ1:Q2{QKCQ2{O4SL?O4O4O4SL@Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+01cO2O2Q2{O4Q2|Q1:p+02RO2SLAQ2zQ1:Q2{QKSQ2{O4SLBO4Q2|Q1:p+02VO2SLCQ2zQ1:Q2zQ1:Q2{Q2|Q1:p+02LO2SLDQ2{O4SLEQ2|Q1:Q2SQ19Q1Hp+029p+01cO2O2O2Q2zQ1:Q2{QKUQ2{O4SLFO4O4SLGQ2|Q1:p+02XO2SLHQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+02NO2SLIQ2{O4SLJQL>Q2zQ1:Q2{QKPQ2{O4SLKO4Q2|Q1:p+02TO2SLLQ2zQ1:Q2zQ1:Q2{QK^Q2{O4SLMQ2|Q1:Q2SQ19Q1Ip+02;p+025O2O2O2Q2zQ1:Q2{QKNQ2{O4SLNO4SLOO4O4O4p+02>QB~p+02YO1p+02=Q2lfAQ2mQ1MO1O7Q2yQ2cp+02Yp+02Xp+02Wp+02Vf>f=f<p+02Rp+02QQL=f;f:f9f8f7f6f5p+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ef4f3f2f1OOp+02>QB~p+02YO1p+02=Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02<p+02:p+029p+027p+026QK|O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cO2pB012dO2pB012ep+02FQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QK_Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+029p+027O2Q1UO2Q1UO2SLPO2O2Q2{O4QLAQLBO4QLCQ2zQ1:QLEQ2|Q1:Q2SQ19p+025O2SLQO2SLRQLFO4O4QLHQ2zQ1:Q2zQ1:QLJQ2|Q1:p+02PO2SLSQLKO4QLLQ2zQ1:QLMQ2|Q1:Q2SQ19p+029O2SLTO2SLUQLNO4O4O4SLVQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QJmQ2{O4QL9QL:O4QL;Q2zQ1:QL<Q2|Q1:Q2SQ19Q1Hp+028p+01bO2O2O2QL?O4O4SLWQL0Q2zQ1:Q2zQ1:QL2QLUQL5O4QK}Q2zQ1:QK~Q2|Q1:Q2SQ19Q1Ip+02:p+024O2O2O2QKuO4SLXO4O4O4p+02=QB~p+02XO1p+02<Q2lf@Q2mQ1MO1O7Q2yQ2cp+02Xp+02Wp+02Vp+02Up+02Tf=f<p+02Qp+02PQLTf;f:f9f8f7f6f5p+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Df4f3f2f1OOp+02=QB~p+02XO1p+02<Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02;p+029p+028p+026p+025QLPO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cO2pB012dp+02EQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKIQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+028p+026O2Q1UO2SLYQ1UO2SLZO2O2Q2{O4QL9QL:O4SL[QL;Q2zQ1:QL<Q2|Q1:Q2SQ19p+024O2SL\O2SL]QL?O4O4QL0Q2zQ1:Q2zQ1:QL2QL7QL5O4QK}Q2zQ1:QK~Q2|Q1:Q2SQ19p+028O2SL^O2SL_QKuO4O4SL`O4SLaQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QJbQ2{O4QLSQLKO4QLLQ2zQ1:QLMQ2|Q1:Q2SQ19Q1Hp+027p+01aO2O2O2QLNO4O4SLbQLCQ2zQ1:Q2zQ1:QLEQL_QLFO4QLAQ2zQ1:QLBQ2|Q1:Q2SQ19Q1Ip+029p+023O2O2O2QK_O4SLcO4O4O4p+02<QB~p+02WO1p+02;Q2lf?Q2mQ1MO1O7Q2yQ2cp+02Wp+02Vp+02Up+02Tp+02Sp+02Rf<p+02Pp+02OQL^f;f:f9f8f7f6f5p+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cf4f3f2f1OOp+02<QB~p+02WO1p+02;Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02:p+028p+027p+025p+024QLZO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cp+02DQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKTQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+027p+025O2Q1UO2SLdQ1UO2SLeO2O2Q2{O4QLSQLKO4SLfQLLQ2zQ1:QLMQ2|Q1:Q2SQ19p+023O2SLgO2SLhQLNO4O4QLCQ2zQ1:Q2zQ1:QLEQLIQLFO4QLAQ2zQ1:QLBQ2|Q1:Q2SQ19p+027O2SLiO2SLjQK_O4O4SLkO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:QJMO2SLlQ2{O4QL7QL5O4QK}Q2zQ1:QK~Q2|Q1:Q2SQ19Q1Hp+026p+01`O2O2O2QKuO4O4SLmQL;Q2zQ1:Q2zQ1:QL<QLjQL?O4QL9Q2zQ1:QL:Q2|Q1:Q2SQ19Q1Ip+028p+022O2O2O2QKIO4SLnO4O4O4p+02;QB~p+02VO1p+02:Q2lf>Q2mQ1MO1O7Q2yQ2cp+02Vp+02Up+02Tp+02Sp+02Rp+02Qp+02Pp+02Op+02NQLif;f:f9f8f7f6f5p+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02Bf4f3f2f1OOp+02;QB~p+02VO1p+02:Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+029p+027p+026p+024p+023QLeO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bQK\QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKFQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+026p+024O2Q1UO2Q1UO2SLoO2O2Q2{O4QL7QL5O4SLpQK}Q2zQ1:QK~Q2|Q1:Q2SQ19p+022O2SLqO2SLrQKuO4O4QL;Q2zQ1:Q2zQ1:QL<QL1QL?O4QL9Q2zQ1:QL:QL4QKIO4O4SLsO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QCaQ2{O4QLIQLFO4QLAQ2zQ1:QLBQ2|Q1:Q2SQ19Q1Hp+025p+01_O2O2O2QK_O4O4SLtQLLQ2zQ1:Q2zQ1:QLMQL4QLNO4QLSQ2zQ1:QLKQ2|Q1:Q2SQ19Q1Ip+027p+021O2SLuO2O2QKTO4SLvO4O4O4p+02:QB~p+02UO1p+029Q2lf=Q2mQ1MO1O7Q2yQ2cp+02Up+02Tp+02Sp+02Rp+02Qp+02Pp+02Op+02Np+02MQL3QLqf:f9f8f7f6f5p+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02Bp+02Af4f3f2f1OOp+02:QB~p+02UO1p+029Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+028p+026p+025p+023p+022QLoO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aQKcQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKQQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+025p+023O2Q1UO2SLwQ1UO2SLxO2O2Q2{O4QLIQLFO4QLAQ2zQ1:QLBQ2|Q1:Q2SQ19p+021O2SLyO2SLzQK_O4O4QLLQ2zQ1:Q2zQ1:QLMQLDQLNO4QLSQ2zQ1:QLKQLRQKTO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QCyQ2{O4QL1QL?O4QL9Q2zQ1:QL:Q2|Q1:Q2SQ19Q1Hp+024p+01^O2O2SL{O2QKIO4O4QK}Q2zQ1:Q2zQ1:QK~QLRQKuO4QL7Q2zQ1:QL5Q2|Q1:Q2SQ19Q1Ip+026p+020O2O2O2QKFO4O4O4O4p+029QB~p+02TO1p+028Q2lf<Q2mQ1MO1O7Q2yQ2cp+02Tp+02Sp+02Rp+02Qp+02Pp+02Op+02Np+02Mp+02LQLQQLyQL{f9f8f7f6f5p+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02Bp+02Ap+02@f4f3f2f1OOp+029QB~p+02TO1p+028Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+027p+025p+024p+022p+021QLxO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`QK`QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKKQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+024p+022O2Q1UO2SL|Q1UO2SL}O2O2Q2{O4QL1QL?O4QL9Q2zQ1:QL:Q2|Q1:Q2SQ19p+020O2SL~O2SM0QKIO4O4QK}Q2zQ1:Q2zQ1:QK~QKtQKuO4QL7Q2zQ1:QL5QL]QKFO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QD3Q2{O4QLDQLNO4QLSQ2zQ1:QLKQ2|Q1:Q2SQ19Q1Hp+023p+01]O2O2SM1O2QKTO4O4QLAQ2zQ1:Q2zQ1:QLBQL]QK_O4QLIQ2zQ1:QLFQ2|Q1:Q2SQ19Q1Ip+025p+01oO2O2O2QKQO4O4O4O4p+028QB~p+02SO1p+027Q2lf;Q2mQ1MO1O7Q2yQ2cp+02Sp+02Rp+02Qp+02Pp+02Op+02Np+02Mp+02Lp+02KQL\QL~QM1QL\f8f7f6f5p+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?f4f3f2f1OOp+028QB~p+02SO1p+027Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+026p+024p+023p+021p+020QL}O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_QKfQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKVQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+023p+021O2Q1UO2SM2Q1UO2SM3O2O2Q2{O4QLDQLNO4SM4QLSQ2zQ1:QLKQ2|Q1:Q2SQ19p+01oO2SM5O2SM6QKTO4O4QLAQ2zQ1:Q2zQ1:QLBQK^QK_O4QLIQ2zQ1:QLFQLhQKQO4O4SM7O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QD>Q2{O4QKtQKuO4QL7Q2zQ1:QL5Q2|Q1:Q2SQ19Q1Hp+022p+01\O2O2SM8O2QKFO4O4SM9QL9Q2zQ1:Q2zQ1:QL:QLhQKIO4QL1Q2zQ1:QL?Q2|Q1:Q2SQ19Q1Ip+024p+01nO2O2SM:O2QKKO4SM;O4O4O4p+027QB~p+02RO1p+026Q2lf:Q2mQ1MO1O7Q2yQ2cp+02Rp+02Qp+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02JQLgQM5QM8QLgQM:f7f6f5p+02Gp+02Fp+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>f4f3f2f1OOp+027QB~p+02RO1p+026Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+025p+023p+022p+020p+01oQM3O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^QK[QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKDQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+022p+020O2Q1UO2SM<Q1UO2SM=O2SM>O2Q2{O4QKtQKuO4SM?QL7Q2zQ1:QL5Q2|Q1:Q2SQ19p+01nO2SM@O2SMAQKFO4O4QL9Q2zQ1:Q2zQ1:QL:QKHQKIO4QL1Q2zQ1:QL?QLrQKKO4O4SMBO4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QCWQ2{O4QK^QK_O4QLIQ2zQ1:QLFQ2|Q1:Q2SQ19Q1Hp+021p+01[O2O2SMCO2QKQO4O4SMDQLSQ2zQ1:Q2zQ1:QLKQLrQKTO4QLDQ2zQ1:QLNQ2|Q1:Q2SQ19Q1Ip+023p+01mO2O2SMEO2QKVO4SMFO4O4O4p+026QB~p+02QO1p+025Q2lf9Q2mQ1MO1O7Q2yQ2cp+02Qp+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02IQLqQM@QMCQLqQMEQM>f6f5p+02Fp+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=f4f3f2f1OOp+026QB~p+02QO1p+025Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+024p+022p+021p+01op+01nQM=O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]QDcQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QKOQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+021p+01oO2Q1UO2Q1UO2SMGO2SMHO2Q2{O4QK^QK_O4QLIQ2zQ1:QLFQ2|Q1:Q2SQ19p+01mO2SMIO2SMJQKQO4O4QLSQ2zQ1:Q2zQ1:QLKQKSQKTO4QLDQ2zQ1:QLNQLzQKVO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QCvQ2{O4QKHQKIO4QL1Q2zQ1:QL?Q2|Q1:Q2SQ19Q1Hp+020p+01ZO2O2SMKO2QKKO4O4QL7Q2zQ1:Q2zQ1:QL5QLzQKFO4QKtQ2zQ1:QKuQ2|Q1:Q2SQ19Q1Ip+022p+01lO2SMLO2SMMO2QKDO4O4O4O4p+025QB~p+02PO1p+024Q2lf8Q2mQ1MO1O7Q2yQ2cp+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02HQLyQMIQMKQLyQMMQMHQCuf5p+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<f4f3f2f1OOp+025QB~p+02PO1p+024Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+023p+021p+020p+01np+01mQMGO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\p+02@QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QJkQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+020p+01nO2Q1UO2SMNQ1UO2SMOO2SMPO2Q2{O4QKHQKIO4QL1Q2zQ1:QL?QKwQKKO4O4QL7Q2zQ1:Q2zQ1:QL5QKEQKFO4QKtQ2zQ1:QKuQM0QKDO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QD1Q2{O4QKSQKTO4QLDQ2zQ1:QLNQ2|Q1:Q2SQ19Q1Hp+01op+01YO2O2SMQO2QKVO4O4QLIQ2zQ1:Q2zQ1:QLFQM0QKQO4QK^Q2zQ1:QK_Q2|Q1:Q2SQ19Q1Ip+021p+01kO2SMRO2SMSO2QKOO4O4O4O4p+024QB~p+02OO1p+023Q2lf7Q2mQ1MO1O7Q2yQ2cp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02GQL~QKvQMQQL~QMSQMPQD0p+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<p+02;f4f3f2f1OOp+024QB~p+02OO1p+023Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+022p+020p+01op+01mp+01lQMOO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[p+025QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QJaQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01op+01mO2Q1UO2Q1UO2SMTO2SMUO2Q2{O4QKSQKTO4QLDQ2zQ1:QLNQKaQKVO4O4QLIQ2zQ1:Q2zQ1:QLFQKPQKQO4QK^Q2zQ1:QK_QM6QKOO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QD<Q2{O4QKEQKFO4QKtQ2zQ1:QKuQ2|Q1:Q2SQ19Q1Hp+01np+01XO2O2SMVO2QKDO4O4QL1Q2zQ1:Q2zQ1:QL?QM6QKKO4QKHQ2zQ1:QKIQ2|Q1:Q2SQ19Q1Ip+020p+01jO2SMWO2SMXO2QJkO4O4O4O4p+023QB~p+02NO1p+022Q2lf6Q2mQ1MO1O7Q2yQ2cp+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02FQM5QK`QMVQM5QMXQMUQD;p+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029f3f2f1OOp+023QB~p+02NO1p+022Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+021p+01op+01np+01lp+01kQMTO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012Zp+024QCMQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QJdQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+01np+01lO2Q1UO2SMYQ1UO2SMZO2SM[O2Q2{O4QKEQKFO4QKtQ2zQ1:QKuQKLQKDO4O4QL1Q2zQ1:Q2zQ1:QL?QKJQKKO4QKHQ2zQ1:QKIQMAQJkO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QDIQ2{O4QKPQKQO4QK^Q2zQ1:QK_Q2|Q1:Q2SQ19Q1Hp+01mp+01WO2SM\O2SM]O2QKOO4O4QLDQ2zQ1:Q2zQ1:QLNQMAQKVO4QKSQ2zQ1:QKTQ2|Q1:Q2SQ19Q1Ip+01op+01iO2SM^O2SM_O2QJaO4O4O4O4p+022QB~p+02MO1p+021Q2lf5Q2mQ1MO1O7Q2yQ2cp+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02EQM@QK@QM]QM@QM_QM[QDHp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027f2f1OOp+022QB~p+02MO1p+021Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+020p+01np+01mp+01kp+01jQMZO6O3QCrO2O2pB012WO2pB012XO2pB012Yp+023QCMQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QC[Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+01mp+01kO2Q1UO2SM`Q1UO2SMaO2SMbO2Q2{O4QKPQKQO4QK^Q2zQ1:QK_Q2|Q1:Q2SQ19p+01iO2SMcO2SMdQKOO4O4QLDQ2zQ1:Q2zQ1:QLNQKUQKVO4QKSQ2zQ1:QKTQMJQJaO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QDSQ2{O4QKJQKKO4QKHQ2zQ1:QKIQ2|Q1:Q2SQ19Q1Hp+01lp+01VO2SMeO2SMfO2QJkO4O4QKtQ2zQ1:Q2zQ1:QKuQMJQKDO4QKEQ2zQ1:QKFQ2|Q1:Q2SQ19Q1Ip+01np+01hO2SMgO2SMhO2QJdO4O4O4O4p+021QB~p+02LO1p+020Q2lf4Q2mQ1MO1O7Q2yQ2cp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02DQMIQMcQMfQMIQMhQMbQDRp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026p+025f1OOp+021QB~p+02LO1p+020Q2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01op+01mp+01lp+01jp+01iQMaO6O3QCrO2O2pB012WO2pB012Xp+022QCMQ1CQ1CQ1^Q1EQ3ZQ2yQKzp+020QB~p+02KO1p+01oQ2lf3Q2mQ1MO1O7Q2yQ2cp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02CQKvQKrQKxQKvQKyQKqQD\p+02Ap+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026p+025p+024p+023OOp+020QB~p+02KO1p+01oQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+01np+01lp+01kp+01ip+01hQKpO6O3QCrO2O2pB012Wf2Q9\Q1EQ3ZQKoQ2yQ2cp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02BQK`QK\QKcQK`QKfQK[QDcp+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026p+025p+024p+023p+022OOp+01oQB~p+02JO1p+01nQ2lf2Q2mQ1MO1O7SMiO3Q1^Q1EQ1Cf2QCqp+01mp+01kp+01jp+01hp+01gQKZO6O3SMjQEHO2Q1eQ3ZQMiO2Q9\QMjQEHQ9fQ2HQ<Zp+01TQ1\O2SMkQ3NQ1DQ1DQ1^QEzQE|QEyQ1EQ2HQ<Zf3f2O2Q3NO3pB1000QE}f0n2001000000120000000pB012HpB012GSMlQ1DQ1DQE|pB112HpB112GSMmf0p+01UQ1\Q1eQ1DQ1HQ1Hp+01kp+01lO2p+01iO2SMnO2Q1EQ1Dp+01UQMnO3SMoeQMoQ;\QM`Q1UO2Q1PQ1\QM`O2Q;^Q1PQ1\QMTO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQGKQM<Q1UO2QGLQ1EQ1DQM2Q1IQGMQ1UQM3O2Q1bQM2Q1UO2SMpO2O3pB1000QGOQM2Q1UQGPO3Q1^Q1PQ1\QMpO2Q1VQMpQ1UO2O2Q9hQGQQL|Q1UO2SMqeQMqQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ7^Q5@Q1DQ5BQ5GO3O3Q5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ5KQ1DQ9Bf3Q2OQ1DO1O4f1Q5KQ1DQ5KQ1DQ5Mf3Q2OQ1DO1O4f3Q2OQ1DO1O4O4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QGTQ23Q1DO1Q24Q25Q25Q26Q>YO6SMrQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1QMrO8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012AQ1DQ1DQ1DQ>[QGVpB1000Q1PQ94f3O2Q1EQ1Df2Q1\O3QGVpB1000pB1000pB1000pB1125pB112@pB112Af0p+026p+024p+01_flp+01jO5pB2126QExQ1EQ1Dp+01^Q1\O3O1epB212xpB212ypB212vpB212BpB212CpB212DpB212EpB212MpB212=O3pB212vO4Q1EQ2HQ3NQMkO3Q5ZQ2HQ3NQ2HQ1EQ1Cf4Q3QQ1CQ1DQ1CQ2HQEIQEJQ1cp+01VO2SMsQ3UQ1CQ1DQ83Q83Q2HQ1Cf0Q83Q83p+01oQ7oQ1Hp+01mQ1OO2O1SMtQ5=Q1BQ8up+01iO1Q8vO3SMuO3Q7oQ1Hp+01mQ1RO2O1Q:NQ2dQMaO1O1SMvO3SMwQ83QMwQ7oQMeO1SMxQEOO3SMyn0100000020101SMzQ7oQ1Hp+01lQ1cO2O1QEOO3Q7oQ1Hp+01lQ1KO2O1QEQQ2dp+01VO1O1SM{O3Q1cO4Q3UQ1CQ1DQMzp+01VO4n0100000020101Q83f1Q7oQ1Hp+01oQ1OO2SM|O1Q5=Q1BQ8uQ1IQ2Np+01kQ1ZO2QESO2O1Q8vO3O3n200112G00012112f12gO3pB012>Q9fQ2HQEJQ1cp+01UO2SM}Q3NQ1DQ1DQ1^Q1EQ2HQEJf1f0O2SM~Q3NO3Q1Vf1f2O2SN0pB1000Q1Vf0f1O2Q1EQ2HQEJf2f1O2SN1Q3NO3pB1000SN2QN0Q1EQ2HQEJf3f2O2SN3Q3NO3pB1000g03IGf1f0O2f0n2001000000120000000pB012HpB012GQ1DQ1DQN2pB112HpB112Gf0Q1cp+01VQ1eQ1DQ1HQ1Hp+01lp+01mO2p+01jO2SN4O2Q1EQ1Dp+01VQN4O3SN5eQN5Q;\QMYQ1UO2Q1PQ1\QMYO2Q;^Q1PQ1\QMOO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2>Q2AQ2PO4Q2?O7SN6Q2CQ25O1QN6O8Q2GQ2JpB2122pB2123pB2124pB0125Q1DQIAQ1Vf1Q1cO2SN7pB1000pB1125f0p+01]fNO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3pB212vO4Q1EQ2HQ3NQM}O3Q5ZQ2HQ3NQ2HQ1EQ1Cf5Q3QQ1CQ1DQ1CQ2HQEIf0Q3UQ1CQ1DQ83Q83Q83Q83Q83p+020Q7oQ1Hp+01nQ1OO2SN8O1SN9Q5=Q1BQ8up+01jO1Q8vO3O3Q7oQ1Hp+01nQ1RO2O1Q:NQ2dQMZO1O1SN:O3Q7oQM\O1SN;QEOO3SN<Q7oQ1Hp+01mQ1cO2O1QEOO3Q7oQ1Hp+01mQ1KO2O1QEQQ2dp+01WO1O1SN=O3Q1cO4Q3UQ1CQ1DQN<p+01WO4n0100000020101Q83f1Q7oQ1Hp+020Q1OO2O1Q5=Q1BQ8uQ1IQ2Np+01lQ1ZO2QESO2O1Q8vO3O3n200112G00012112f12gO3pB012>Q1aQ1CQ83fPQ7oQ1Ip+01mQ7rO2O1SN>Q5=Q1BQ8uQ1IQ2Np+01iQ1ZO2SN?QERp+01VQ1cO2O2O1Q8vO3SN@O3Q1CQ1EQ1Cf0Q83QN<QN9Q5=Q1BQ8uQ1IQ2Np+01jQ1ZO2QERp+01WQ1cO2O2O1Q8vO3SNAO3SNBO3i2}2m3pB012}Q1aQ1CQ83flQMxQEOO3Q1CQ1EQ1CQ83f0Q7oQ1Ip+01nQ7rO2O1SNCQNAO3QNBO3pB012iQ1aQ1CQ83p+01AQ7oQ1Ip+01mQ9YO2O1QMvO3Q1CQ1EQ1CQ83Q83f0QN;QEOO3QNCQNAO3QNBO3pB012jQ1aQ1CQ83p+01oQN>QMuO3Q1CQ1EQ1CQ83Q83Q83f0Q7oQ1Ip+01nQ9YO2O1QN:O3QN;QEOO3QNCQNAO3QNBO3pB012kQ1eQ1CQ83QMyQMtQN@O3SNDO2p+01Ap+01@O6flfkO6fPfOO6f4f3O6Q1EQ1Cf4QNDO3eQMsf0O6pB212vQ<Zp+01UQ1\O2f0O6pB212vQ1EQ1Cf2Q3QQ1CQ1DQ1CQ2HQEIQEJQ1cQ1HQ1Hp+01jp+01kO2p+01hO2SNEO2Q3UQ1CQ1DQ83Q83Q2HQ1CQ<ZQNEQ1\O2Q83Q83p+01mQ7oQ1Hp+01kQ1OO2O1Q5=Q1BQ8up+01gO1Q8vO3O3Q7oQ1Hp+01kQ1RO2O1Q:NQ2dQKZO1O1O3SNFQ83QNFQ7oQ1Hp+01jQNEO2O1QEOO3n0100000020101SNGQ7oQ1Hp+01jQ1cO2O1QEOO3Q7oQ1Hp+01jQ1KO2O1QEQQ2dQNEO1O1O3Q1cO4Q3UQ1CQ1DQNGQNEO4n0100000020101Q83f1QMtQ5=Q1BQ8uQ1IQN?QESO2O1Q8vO3O3n200112G00012112f12gO3eQMjef9O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q2`p+02Jp+02Ip+02Hp+02Gp+02Cp+02Bp+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026QK`p+01op+01np+01mp+01kp+01jp+01hp+01gQKZQKoOJeO4OBpB212lOBi2~4EQm3pB212~pB212}pB212npB212opB212ppB212qpB212rpB212spB212tQ8;Q2dQJPO1O1QEbp,4CE__QJPQ1aQ1Dp+01]Q1DQ1^Q1PQ1\Q1If0QJnO2SNHO2Q1VQNHQC:O2O2pB0120Q1aQ1DQGMp+01JQ1dO2Q1DQ1^Q1PQ1\Q1Ip+01^f0O2SNIO2Q1VQNIQC:O2O2pB0120Q1eQ1DQ1HQ1Hp+01`p+01aO2SNJp+01^O2SNKO2Q1EQ1Dp+01JQNKO3SNLeSNMQNLQ;\QJhQ1UO2SNNQ1PQ1\QJhO2Q;^Q1PQ1\Q2bQK0Q1UO2O2pB1000pB1000SNOQ1jQ1mQ1qQ1rQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1Dg03IgSNPQ1Dg03JPQ1DQ1_O2SNQQAyO3Q<gO3Q5IO2Q5=Q1|g03K9SNRQ5?Q1DQ5@Q1DQ5AQ1DQ4{Q17O1O2Q5CQ1DQ5DQAxO1O2SNSO3Q5?Q1DQ<cQ5GO3O3Q5>Q5?Q1DQ5GQ9?O3Q5IO2O2Q1{Q1|O1O3O3Q1}Q1|O1Q5KQ1DQ5KQ1DQ2OQ1DO1f2Q5KQ1DQ1~Q1Df6O2SNTf3Q2OQ1DO1O4O4f1Q5KQ1DQ5KQ1DQ<mf6Q2OQ1DO1O4f6Q76O4O4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5RQ5OQ5PQ1DQ5PQ1DQHiQ2=Q1DQ4uO2SNUO3Q7cO3O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5RQ2AQ2PO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q2BQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQNUQ7cO3Q2<QHiO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQFAQ2<QNUO4Q2?O7Q2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5QQ1DQ2>g03KeSNVQ1DQ5RQ2FO3O3SNWO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQNWQ2AQEhO4Q2?O7O7O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012Pi304__x6pB0130Q1DQ1DQ1DQ1DQ1DQ1DQ1EQ1Df1Q<{O3Q1Vf2Q1cO2Q1^Q7jQ1Vf2Q1_O2O2Q1PQ1If8f5O2f6O2Q1PQ1If8Q1UO2SNXf9O2SNYQ1^Q1PQ1\Q1If5QGMf6Q1dO2O2SNZO2Q1VQNZQC:O2O2pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB1130f0p+01jp+01hp+01ip+01gp+01Sp+01ff8fDp+01Vp+01\p+01^O;pB2126pB212BpB212CpB212DpB212EpB212MpB212SpB212|pB212=QJOg03LHSN[p+01JQ1cQNMQNLQNNQNOQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ2QpB212BpB212CpB212DpB212ESN\pB212MpB212=O3O6QJNp+01IO6O3O6OBpB212lpB212upB212vpB212uQ@MQJ6p+01YO2g03M1SN]p,4CE__p+01Fp+01YQJBQJAQJCQJDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2BQ2CQ25O1Q2BO8Q2GQ2JpB2122pB2123pB2124pB0125SN^Q1DQ2LQ1^Q2MQ1Vf1Q1_O2O2pB1000pB1125SN_f0p+01`p+01PO2SN`pB2126pB212BpB212CpB212DpB212EpB212MpB212=QJBQJAQJCQJDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q@vQ5IO2Q1{Q1|O1O3Q1}Q1|O1Q<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<uQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q2@O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ<zQ1PQ1If5f2O2f3O2QHMQB2pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01dp+01bp+01cp+01ap+01Mf6p+01Vp+01XO8pB2126pB212BpB212CpB212DpB212EpB212MpB212=O5O6QIjQEkp+01YQJBQJAQJCQJDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQElQEmQN`pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6QJ8QEkQJ6QJBQJAQJCQJDQ1jQ1mQ1qQ1rQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|QNRQ5GQ5>Q5?Q1DQ5GQ5?Q1DQ5@Q1DQ5BQAyO3Q9?O3O3Q5IO2O2Q5=Q1|Q5>Q5?Q1DQNPQ1DQNQQ9?O3Q5GO3Q5IO2Q1{Q1|O1O3O3Q1}Q1|O1Q<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QN6Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<uQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<QNVQ1DQ2>Q2FO3SNaO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQNaQ2AQ9GO4Q2?O7O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ<zQN7Q<}Q=0Q1^Q1PQ1\QGMf4Q1dO2SNbO2Q1VQNbQ1TO2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01fp+01dp+01ep+01cp+01Of8f@p+01Xp+01ZO9pB2126pB212BpB212CpB212DpB212EpB212MpB212SpB212|pB212=O2O6OBpB212lQERp+01EQ1cO2QN[p+01EQ1cQ1eQ1DQ1HQ1Hp+01[p+01\O2p+01YO2SNcO2Q1EQ1Dp+01EQNcO3SNdeSNeQNdQ;\QC}Q1UO2SNfQ1PQ1\QC}O2Q;^Q1PQ1\QCPO2pB1000pB1000SNgQN\pB212MpB212=O3O6QAJQEkp+01EQNeQNdQNfQNgQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q<fQ1{Q1|O1O3SNhQ1}Q1|O1Q<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QN6Q2CQ25O1Q<xO8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ<zQN7Q=2pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01cp+01ap+01bp+01`p+01Lf6f=p+01Up+01WO9pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6OBpB212lQ2Np+01WQ1ZO2p+01CO6QIwQEnp,4CE__p+01WQ1eQ1DQ1HQ1Hp+01Zp+01[O2p+01XO2SNiO2Q1EQ1Dp+01DQNiO3SNjeSNkQNjQ;\QD8Q1UO2SNlQ1PQ1\QD8O2Q;^Q1PQ1\QCtO2pB1000pB1000SNmQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQElQEmf0p+01^p+01NO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212lQIeQEup,4CE__p+01VQ1eQ1DQ1HQ1Hp+01Yp+01ZO2p+01WO2SNnO2Q1EQ1Dp+01CQNnO3SNoeQNoQ;\QDEQ1UO2Q1PQ1\QDEO2Q;^Q1PQ1\QC~O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQEiQEjf0p+01]p+01MO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212lpB212wpB212vpB212wOBpB212{pB212{pB212vpB212{pB212vpB012{Q1EQ2HQI3Q3NO3QI6QI5Q1aQ1DQI4Q1DQ1EQ2HQI8Q3NO3pB0120f1Q1cf0O6Q1EQ2HQI9Q3NO3Q1DQ1DQ1^Q1EQ2HQI:Q3NO3Q1Pf1f2O2pB1000SNpQ1Pf0f1O2Q1EQ2HQI<Q3NO3SNqpB1000QNqQ1Pf2f3O2pB1000g03Nbf1f0O2f1n2001000000120000000pB012HpB012GQ1DQ1DQNppB112HpB112GQI?Q1PQ1cQI>O2Q5ZQ1DQI@Q1DQ1PQ1cf0O2SNrpB0120f0f}QIFO6Q1PQ1cf}O2Q7BQ1Mf9QIRQ1IQITQ1OO2Q1HQITQ1RO2SNsQ5DQ5EO1f:QIWQIVQIXQIYQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ<cQHgO3SNtQ5IO2Q1{Q1|O1O3SNuQ1}Q1|O1Q@yQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q@{Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2PQ2<Q@zO4Q2?O7SNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q@}Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5PQ1DQ6PQ2EO3SNwO4Q2?O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQA1Q1PQ1cf5O2SNxQ=1QA3Q1PQ1\Q1HQA4Q1RO2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Fp+01[p+01Zp+01]p+01\f6f7p+01Jp+01QO9pB2126pB212BpB212CpB212DpB212EpB212MpB212=QIWQIVQ7JQ1PQ1IQ1HQIZQ1RO2SNyQ7LO2SNzQ1IQIZQ1OO2SN{O2Q1PQ1IQNyQ1JQ13O1O2SN|QN{O2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQNzQN|Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQNyQNyQ1eQ1DQNyO2Q7LQ1JQ13O1Q7[OBQN{QN{Q1eQ1DQN{O2O<QIXQIYQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQNwQ7fO3Q2<Q7hO4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ1PQ1IQ1HQ6SQ1RO2Q1JQ13O1O2Q1IQ6SQ1OO2SN}O2pB1125pB112@f0p+01]p+01\O2pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1Mf9Q7oQ1IQIRQNsO2O1Q5DQ5EO1O4Q2IO3QI]QI\QI^QI_Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5JQ1}Q1|O1Q5KQ1DQ5KQ1DQ5KQ1DQ<mf4Q2OQ1DO1O4f2Q2OQ1DO1O4f1Q5MO4SN~Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QGUQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ78Q5OQ5PQ1DQ5QQ1DQ2>Q5RO3SO0Q5UO3SO1O4Q2?O7SO2Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQO0Q2:Q1DQ4{Q<oO1SO3O2SO4O3SO5Q5OQ5QQ1DQG[Q5PQ1DQ5PQ1DQ78Q5SO3SO6Q2EO3O3O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1PQ1If4Q1UO2f2O2SO7Q1EQ1Df4Q5XO3SO8Q1EQ1DQ1IQ5YQO3O2SO9Q1IQG^Q1HQ1Hf5f4O2SO:Q1RO2O2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01\p+01]p+01^p+01Yp+01_p+01Rp+01VO7pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1IQDqQO3O2Q1IQI`QNyO2O3Q1aQ1DQ1IQIaQ1HQ1Hp+01Wp+01XO2Q1RO2O2Q1DQ1EQ2HQ7nQ1Mf<Q7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1IQDfQO3O2SO;f0O6Q1EQ2HQ7nQ1Mf;Q7oQO;O1Q5DQ5EO1O4Q2IO3Q1aQ1:Q7zQD`Q7|Q4wQ2nQ4wQ1JQ1;Q1;Q1;Q5iO1O1O1O1SO<Q2sQ4wQO<O2O3SO=O2SO>O2Q1:Q1EQ82Q2HQ82Q7nQ1Mf=f0Q5DQ5EO1O4SO?Q2|Q1CQ83f=f0QGcO3O2Q88n0100000020100Q2|Q1CQ83f=Q2SQ19Q1IQDWQO3O2SO@O2SOAQGfO3SOBO2SOCO3pB012>Q1aQ1:Q2SQ19Q1IQD_QO>O2O2Q1:Q1EQ82Q2HQ82QO?Q2|Q1CQ83f=f0QGiO3O2Q88n0100000020100QOCO3pB012>Q1aQ8@QGfQ8@Q1EQ82Q2HQ82Q7nQ1Mf=QOAQ5DQ5EO1O4Q2|Q1CQ83f=QOAf0O3O2Q88n0100000020100QOCO3pB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0QOCQ88n0100000020100QOCO3pB012>Q1eQ82Q2|Q1CQ83f<Q2SQ19Q1IQD_QO3O2O2SODQGfO3O2SOEO2Q7nQ1Mf<QODQ5DQ5EO1O4f0O6QGiQG~O6Q2SQ19Q1IQ1FQ19QD`O2QO>O2O2Q59QD_QO>O2O6Q8FQ19QD`Q3kQ4wQ19QO=O3SOFO3SOGQ8IQD`Q4wQO=O3O6Q1EQ82Q8JQ1Mf<QOGQ5DQ5EO1QGcO5SOHQOEO3eQ1EQ82QOHQOEQ82eO3Q2_Q1MQImQ2zQ1:QInQ2lQ2zQ1:QIoQCQQ2zQ1:Q2zQ1:QCRQG>QCFO4QCZQDYO4O4O4SOIp+01^QH~p+01]Q2lf=Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q1;Q1;Q1;Q12Q1;Q12Q12Q12Q12Q1;Q1;Q1;Q12Q12Q12Q12Q12Q8VO1O1O1O1SOJO1O1O1O1O1SOKO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1SOLQ2sQ1>QOLO2O3SOMQ8^Q8_Q2nQ1=Q2vQ2sQ1=Q1JQOKO1O2O3Q2nQ1=Q1\Q2sQ1=Q1JQOJO1O2O3QO=O4SONQ1KQ2yQOIp+01^Q2SQ19Q1JQ12Q12Q1;QH|O1O1O1O1O2SOOp+01]Q2lQOBQ2mQ1MO1O7SOPQ1eQ3KQ2|Q1?QOMO2SOQO2Q1EQ3KQ3MQ1MQH~O2QOQO3dQ3OQ1EQ2HQ3PQOMO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQONQ1KO4O2SORO2Q1EQ3TQ3WQOMO1QORO3dQ8jQ1MQ2mQ1MO1f=Q8FQ19QDXQOFO3Q5DQ5EO1QGcQOBQ1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:QIrQ2lQ2zQ1:QIsQCmQ2zQ1:Q2zQ1:QCnQG>QCpO4QCwQDOO4O4O4p+01_Q8FQ19QH~Q8rO3p+01^Q2lO5f0O4O2pB012GQ3YQ3ZQOPO2SOSf0Q8tQOSO1O;Q8yQ1Mf=Q7oQO@O1SOTQEOfEf1O6Q1LQ1MQ83f=QOTQEOO3O2QNkQNjQNlQNmQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQNSQ5?Q1DQAyQHCO3O3Q5IO2Q1{Q1|O1O3SOUQ1}Q1|O1Q5KQ1DQ5KQ1DQ5KQ1DQNTf7Q2OQ1DO1O4f2Q76O4SOVf1Q5KQ1DQ5Mf7Q5KQ1DQ1~Q1Df7O2f5Q2OQ1DO1O4SOWO4O4SOXQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ@zQ5OQ5PQ1DQ5PQ1DQ7cQ8~O3Q9DO3O4Q2?O7SOYQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QHjQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQHiQ6QO3Q2<Q8~O4Q2?O7SOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ7cQ5OQO1O4Q2?O7SO[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<QO5O4Q2?O7O8O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PpB0130i314__x7pB0131Q1DQ1DQ1DQ1DQ1DQ1DQ1DQ1EQ1Df6Q<{O3SO\Q1PQ1cf7O2SO]Q=1Q1PQ1\f7O2SO^QNYQ1EQ1Df8Q1HQ1If5f6O2SO_Q1KO2O3SO`Q1PQ1\Q1IQ1If6f7O2SOaQO3O2SObO2pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB1130pB1131f0p+01Kp+01bp+01`p+01ap+01_p+01]p+01cf6f<p+01Op+01Pp+01Vp+01ZO=pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\Q1IQDNQO3O2O2QNeQNdQ7JQ1PQ1IQ1IQD6QO3O2SOcQ7LO2SOdQ1TO2Q1PQ1IQOcQ1JQ13O1O2SOeQ1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQOdQOeQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQOcQOcQ1eQ1DQOcO2SOfQ7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<QNfQNgQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQ7^Q5HO3Q5IO2Q1{Q1|O1O3SOgQ1}Q1|O1Q5KQ1DQ5KQ1DQ@xf2Q5MO4f1Q5KQ1DQ2OQ1DO1f5Q76O4O4SOhQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9HQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QO[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQO5Q7fO3Q2<Q9GO4Q2?O7O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ1PQ1If3Q1UO2SOif4O2SOjQHNQ1EQ1Df4Q1HQ5YQ1KO2O3SOkQ1PQ1IQ1IQ7<QO3O2Q1JQ13O1O2Q1TO2pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01cp+01ap+01bp+01^p+01dp+01Wp+01Xp+01[O8pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQ1IQDCQO3O2SOlQ7LO2Q1TO2eQ1PQ1IQOlQHOO2Q1TO2SOmeQOmQOfQ9QQ1EQ1DQOcQOcO3O1Q9SQ9TQ9UQ1IQCoQO3O2SOnQHOQCoQ9XQ2|Q1DQO3O2Q2|Q1DQ4{Q15O1SOoO2SOpQ2CQ1DO1Q2CQ1DO1Q9SO5SOqf3f2Q9\Q1EQ1DQOnQOnO3Q1^Q1EQ1DQ1IQOnQHOO2SOrQ1IQCoQOoO2O3SOsQ9`O2f1Q9\QOsQ9`Q57Q1DQ1IQOnQ1JQ13O1O2SOtQOtQ1IQCoQ1IQO3Q1JQ13O1O2O2SOuQ9dQ1DQ1DQ9eQOnQOnf1O6Q9fQ1DQOuQOtQ9gQCoQO3Q1JQ13O1O3O4O6Q9iO4O4Q9jQCoQOnQOrQOqO4eO7Q9kQOnQHOQCoQOqO4Q;LQ1MfCQ1IQ1Ip+01ap+01[O2SOvQO3O2SOwQEOQ1JQ13O1Q1Hp+01`Q1OO2SOxfcQ1JQ13O1Q7ZQ;PQ1PQ1\QOwO2SOyQ1^Q1PQ1IQOwQHOO2SOzQ1TO2SO{Q9jQOvQOwQOzQOqO4SO|O2SO}f0O3Q;PQO{QO|Q;VQOyQO}f0O3O3fbfEQ1eQ1DQ1HQ1Hp+01_p+01`O2p+01]O2SO~O2Q1EQ1Dp+01IQO~O3SP0eQP0QHcQHdQNNQNOQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zp-0Q1DQ1DQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQAyQK2O3Q5IO2Q1{Q1|O1O3SP1Q1}Q1|O1Q5KQ1DQOVf1Q5KQ1DQ2OQ1DO1f3QOWO4O4SP2Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ@zQ5OQ5PQ1DQ5PQ1DQHiQ2>O3Q7cO3O4Q2?O7SP3Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q92Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQHiQ5OQ5VO4Q2?O7SP4Q2CQ25O1Q;`Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ:@Q2<Q5QQ1DQ5TQO4O3O4Q2?O7Q>XQ23Q1DO1Q24Q25Q25Q26f9O6SP5O7O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PpB0130pB0131pB012Qp-0Q1DQ1DQ1DQ1DQ1DQ1DQ1DQ1EQ1Df6Q1HQ1Hf4f0O2f3O2O3SP6QO]QHGQ1PQNXf3O2SP7QO`Q;aQ1PQ1IQ1Hf5Q1OO2Q1JQ13O1O2SP8QObO2f<O2pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB1130pB1131pB112Qf0Q1PQ1IQ1IQ1Ip+01ip+01cO2SP9QO3O2Q1JQ13O1O2Q1Hp+01hQ1OO2O2p+01Qp+01fp+01gp+01ep+01cp+01ip+01hf7fBp+01Up+01\p+01`O=pB2126pB212BpB212CpB212DpB212EpB212MpB212NpB212=O>Q9zQ1MQ83fCQ7oQOwO1QEOO3QOxfcO4Q9lQ1MfDQ1Hp+01aQ1OO2SP:Q1IQNJQ1OO2SP;Q7oQ1IQJeQO3O2O1SP<QEOfEO7Q1NQ1MQ83fDQP<QEOO3QP:QP;O4Q83fEQ7oQ1IQJoQO3O2O1QEOO3Q1CQ9qQ1EQ1Cf0Q83fFQ7oQ1IQ1Ip+01dp+01^O2QO3O2O1QEOO3O3Q7BQ1Mf1Q1Hp+01dQ1OO2SP=Q1IQ1Hp+01cp+01dO2SP>Q1OO2Q1HQP>Q1JQ13O1O2SP?Q<bf2Q1eQ1DQ1HQP>p+01aO2SP@O2Q1EQ1Dp+01MQP@O3SPAeSPBQPAQ;\QJxQ1UO2SPCQ1PQ1\QJxO2Q;^Q1PQ1\Q2bQ1HQ1Hp+01gp+01eO2Q1UO2Q1UO2O2pB1000pB1000SPDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQNuQ1}Q1|O1Q@yQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q@{Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q@}Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5PQ1DQ6PQ7fO3SPEO4Q2?O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQA1QNxQ=1QA3Q1PQ1\Q1HQA4Q1JQ13O1O2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Tp+01ip+01hp+01kp+01jf6fEp+01Xp+01_O9pB2126pB212BpB212CpB212DpB212EpB212MpB212=QPBQPAQ7JQ1PQ1IQ1HQ1Hp+01dp+01eO2SPFQ1JQ13O1O2SPGQ7KQ<bO1SPHO2SPIQ1IQPFQ1OO2SPJO2Q1PQ1IQPGQ1KO2SPKQPJO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQPIQPKQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQPGQPGQ1eQ1DQPGO2QPHQ1KQ7WQ7XQ1DQ1DQ1DQ7KQ7KQ1Df0pB012GQ1Df0pB012GQ7YQ<bQ1KQ1eQ1DQ1KO2SPLO<SPMOBQPJQPJQ1eQ1DQPJO2O<QPCQPDQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQPEQ5UO3Q2<Q7hO4Q2?O7Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ1PQ1IQ1HQ6SQ1JQ13O1O2Q1KO2QN}O2pB1125pB112@f0p+01kp+01jO2pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1Mf1Q7oQ1IQP=QP?O2O1Q<bO4Q2IO3Q1eQ1DQ1HQPFp+01bO2SPNO2Q1EQ1Dp+01NQPNO3SPOeQPOQ;\QK1Q1UO2Q1PQ1\QK1O2Q;^Q1PQ1\Q2bQ1HQ1Hp+01hp+01fO2Q1UO2Q1UO2SPPO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5JQ1}Q1|O1QN~Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QGUQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QO2Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQO0Q2:Q1DQOoO2SPQO3SPRQ5OQ5QQ1DQG[Q5PQ1DQO6Q7fO3O3O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQO7QO8Q1EQ1DQ1IQ5YQOoO2SPSQ1IQG^Q1HQO:Q1JQ13O1O2O2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01jp+01kp+01lp+01gp+01mp+01`p+01dO7pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1IQ1Ip+01fp+01`O2QOoO2Q1IQ1Hp+01eQ1OO2QPGO2O3Q1aQ1DQ1IQ1Hp+01fQ1OO2Q1HQ1Hp+01ep+01fO2Q1JQ13O1O2O2Q1DQ1EQ2HQ7nQ1Mf4Q7of0O1Q<bO4Q2IO3pB0120f1Q1IQ1Ip+01gp+01aO2QOoO2SPTf0O6Q1EQ2HQ7nQ1Mf3Q7oQPTO1Q<bO4Q2IO3Q1aQ1:Q7zQ2SQ19Q1Ip+01hp+01bO2SPUO2SPVQ7|Q4wQ2nQ4wQ1JQ12Q12Q12Q4lO1O1O1O1SPWQ2sQ4wQPWO2O3SPXO2SPYO2Q1:Q1EQ82Q2HQ82Q7nQ1Mf5f0Q<bO4Q2|Q1CQ83f5f0Q84Q<bQ1FQ1>Q3nQCGO1O2O2SPZO3O2Q88n0100000020100Q2|Q1CQ83f5Q2SQ19Q1IQP9QOoO2SP[O2SP\QEQQCGO1O3SP]O2SP^O3pB012>SP_Q1aQ1:Q2SQ19Q1IQPUQPYO2O2QP_Q1aQ8@QEQQBmO1SP`Q8@Q1EQ82Q2HQ82Q7nQ1Mf5QP\Q<bO4Q2|Q1CQ83f5QP\f0O3O2Q88n0100000020100QP^O3pB012KQ1aQ2HQ2IQ2HQ1EQ82Q2HQ82f0QP^Q88n0100000020100QP^O3pB012>Q1eQ82Q2|Q1CQ83f4Q2SQ19Q1IQPUQOoO2O2SPaQP`O3O2SPbO2Q7nQ1Mf4QPaQ<bO4f0O6Q84Q<bQ1FQ1>Q3nQBmO1O2O2SPcg03OBQBmO1O6Q2SQ19Q1IQ1FQ19QPVO2QPYO2O2Q59QPUQPYO2O6Q8FQ19QPVQ3kQ4wQ19QPXO3SPdO3SPeQ8IQPVQ4wQPXO3O6Q1EQ82Q8JQ1Mf4QPeQ<bQPcO5SPfQPbO3eQ1EQ82QPfQPbQ82eO3Q2_Q1MQ2`p+02Gp+02Fp+02Ep+02Dp+02@p+02?p+02<p+02;p+02:p+029p+028p+027p+026p+025p+024p+023QKrp+01lp+01kp+01jp+01hp+01gp+01ep+01dQPPOIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QCnQ2|Q1:Q2SQ19QPPO2O2Q2{O4QJjQJkO4QKJQ2zQ1:QKKQCHQCkO4O4QKEQ2zQ1:Q2zQ1:QKFQJcQJdO4QKCQ2zQ1:QKDQKsQCgO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QCHQ2{O4QJ`QJaO4QKUQ2zQ1:QKVQ2|Q1:Q2SQ19Q1Hp+01gp+01QO2O2O2QCUO4O4QKPQ2zQ1:Q2zQ1:QKQQG>QC[O4QKNQ2zQ1:QKOQ2|Q1:Q2SQ19QP9O2SPgO2QC_O4O4O4O4SPhp+01lQOOp+01kQ2lf5Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q8ZO1O1SPiO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1SPjQ2sQ1>QPjO2O3SPkQ8^g03P_Q2nQ1=Q2vQ2sQ1=Q1JQPiO1O2O3Q8bQPXO4SPlQ1KQ2yQPhp+01lQ2SQ19Q1JQ12Q12Q12Q<=O1O1O1O1SPmO2SPnp+01kQ2lQP]Q2mQ1MO1O7SPoQ1eQ3KQ2|Q1?QPkO2SPpO2Q1EQ3KQ3MQ1MQOOO2QPpO3dQ3OQ1EQ2HQ3PQPkO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQPlQ1KO4O2SPqO2Q1EQ3TQ3WQPkO1QPqO3dQ8jQ1MQ2mQ1MO1f5Q8FQ19QPgQPdO3Q<bQPZQP]Q1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QC_Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+01ip+01gO2Q1UO2Q1UO2O2O2Q2{O4QKNQKOO4QKPQ2zQ1:QKQQDyQC[O4O4QKSQ2zQ1:Q2zQ1:QKTQJ`QJaO4QKUQ2zQ1:QKVQMdQCUO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QDyQ2{O4QJjQJkO4QKJQ2zQ1:QKKQ2|Q1:Q2SQ19Q1Hp+01hp+01RO2O2O2QCkO4O4QKEQ2zQ1:Q2zQ1:QKFQG>QJdO4QKCQ2zQ1:QKDQ2|Q1:Q2SQ19Q1Ip+01jp+01dO2SPrO2O2QCgO4O4O4O4p+01mQ8FQ19QOOQ8rO3p+01lQ2lO5f0O4O2pB012GQ3YQ3ZQPoO2SPsf0Q8tQPsO1O;Q8yQ1Mf5Q7oQP[O1SPtQEQQ2dp+01QO1O1SPuf=f1O6Q1LQ1MQ83f5QPtQPuO3O2Q1eQ1DQ1HQ1Hp+01hp+01iO2p+01fO2SPvO2Q1EQ1Dp+01RQPvO3SPweQPwQ;\QKAQ1UO2Q1PQ1\QKAO2Q;^Q1PQ1\QKpO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ1DQ1DQOUQ1}Q1|O1QOXQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QOYQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QHjQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QO[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<QPRO4Q2?O7O8O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PpB0130pB0131Q1DQ1DQ1DQ1DQ1DQ1DQ1DQO\QO]Q=1QO^QNYQO`Q1PQ1\Q1IQOaQOoO2SPxO2pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB1130pB1131f0p+01Yp+020p+01np+01op+01mp+01kp+021f6fJp+01]p+01^p+01dp+01hO=pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\Q1IQPrQOoO2O2Q1aQ7XQ<bQ7XQ1PQ1IQ1IQKeQOoO2SPyQ7Kf0O1O2Q1TO2pB012JQ1eQ1DQ1HQ1Hp+01ip+01jO2p+01gO2SPzO2Q1EQ1Dp+01SQPzO3SP{eQP{Q7JQ1PQ1IQPyQPHO2SP|Q1TO2Q1PQ1IQPyQ1KO2SP}Q1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQP|QP}Q7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQPyQPyQ1eQ1DQPyO2SP~QPHQ1KQPMOBQ1TQ1TQ9=O<Q;\QKYQ1UO2Q1PQ1\QKYO2Q;^Q1PQ1\QMaO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQOgQ1}Q1|O1QOhQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9HQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QO[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQPRQ5UO3Q2<Q9GO4Q2?O7O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQOjQHNQOkQ1PQ1IQ1IQ7<QOoO2Q1KO2Q1TO2pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+021p+01op+020p+01lp+022p+01ep+01fp+01iO8pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQ1IQKWQOoO2SQ0QPHO2Q1TO2eQ9OQ1BQEQQ2dp+01SO1O1O2SQ1g03QKQ2dp+01SO1O1O6Q1PQ1IQQ0Q7KQQ1O1O2Q1TO2SQ2eQQ2QP~Q9QQ1EQ1DQPyQPyO3O1Q9SQ9TQ9UQ1IQMgQOoO2SQ3Q7KQ9OQ1BQM{O2O1SQ4QMgQ9XQOpQ2|Q1DQ4|O2Q2CQ1DO1Q2CQ1DO1Q9SO5SQ5f3f2Q9\Q1EQ1DQQ3QQ3O3Q1^Q1EQ1DQ1IQQ3QQ4O2SQ6Q1IQMgQ4|O2O3SQ7Q9`O2f1Q9\QQ7Q9`Q57Q1DQ1IQQ3Q1KO2SQ8QQ8Q1IQMgQ1IQOoQ1KO2O2SQ9Q9dQ1DQ1DQ1DQ1If0Q1KO2pB012?QQ3QQ3f1O6Q9fQ1DQQ9QQ8Q9gQMgQOoQ1KO3O4O6Q9iO4O4Q9jQMgQQ3QQ6QQ5O4eO7Q9kQQ3QQ4QMgQQ5O4Q;LQ1Mf;Q1IQM^QOoO2SQ:QN=Q1KQN8fqQ1JQ13O1QPLQ;PQ1PQ1\QQ:O2SQ;Q1^Q1PQ1IQQ:Q7KQ9OQ1BQN=O2O1O2SQ<Q1TO2SQ=Q9jQM^QQ:QQ<QQ5O4SQ>O2SQ?f0O3Q;PQQ=QQ>Q;VQQ;QQ?f0O3O3fpf=Q1eQ1DQ1HQ1Hp+01mp+01nO2p+01kO2SQ@O2Q1EQ1Dp+01WQQ@O3SQAeQQAQ;YQ9OQ1BQEQQ2dp+01XO1O1SQBO2SQCO1Q1PQ1\Q7KQQCO1O2Q;\QMNQ1UO2Q1PQ1\QMNO2Q;^Q1PQ1\QM=O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zp-0Q1DQ1DQ1DQ1DQ1DQ1DQ1DQP1Q1}Q1|O1QP2Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QP3Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q7dQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q92Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QP4Q2CQ25O1Q;`Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ:@Q2<Q5QQ1DQ5TQPQO3O4Q2?O7QP5O7O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PpB0130pB0131pB012Qp-0Q1DQ1DQ1DQ1DQ1DQ1DQ1DQP6QO]QHGQP7QO`Q;aQ1PQP8QPxO2f<O2pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112PpB1130pB1131pB112Qf0Q1PQ1IQ1IQLuQOoO2Q1KO2Q1Hp+026Q1OO2O2p+01_p+024p+025p+023p+021p+027p+026f7fPp+01cp+01jp+01nO=pB2126pB212BpB212CpB212DpB212EpB212MpB212NpB212=O>Q9zQ1MQ83f;Q7oQQ:O1QN=O3QN8fqO4Q9lQ1Mf<QM|Q1IQ1Hp+01np+01oO2Q1OO2SQDQ7oQ1IQMWQOoO2O1SQEQQBf=O7Q1NQ1MQ83f<QQEQQBO3QM|QQDO4Q83f=Q7oQ1IQMRQOoO2O1QEQQ2dp+01YO1O1O3Q1CQ9qQ1EQ1Cf0Q83f>Q7oQ1IQMLQOoO2O1QEQQ2dp+01ZO1O1O3O3Q2_Q1MQ2`p+02Qp+02Pp+02Op+02Np+02Jp+02Ip+02Fp+02Ep+02Dp+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=QLqp+026p+025p+024p+022p+021p+01op+01nQM=OIQ2zQ1:Q2zQ1:Q2zQ1:QM?QL7Q2zQ1:QL5QCWQKFO4O4QL9QMBO4Q2lQ2zQ1:QMDQLSQ2zQ1:Q2zQ1:QLKQG>QKTO4QLDQMFO4O4O4SQFp+026QPnp+025Q2lf1Q2mQ1MO1Q2nQ1>Q1JQ1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q=|O1SQGO1O1O1O1O1O1O1O1SQHQ2sQ1>QQHO2O3SQIQ>0Q2nQ1=Q1\Q2sQ1=Q1JQQGO1O2O3Q2nQ>2Q1UQ2sQ>2Q1UO2O3SQJO2SQKQ1KQ2yQQFp+026Q>8p+025Q2lf1Q2mQ1MO1O7Q1eQ3KQ2|Q1?QQIO2SQLO2Q1EQ3KQ3MQ1MQPnO2QQLO3dQ3OQ1EQ2HQ3PQQIO1Q3NO3dQ1eQ3TQ2|Q3SQ3UQ3RQ1DQQKQ1KO4O2SQMO2Q1EQ3TQ3WQQIO1QQMO3dQ<FQ1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:QM4QLSQ2zQ1:QLKQD>QKTO4O4QLAQM7O4Q2lQ2zQ1:QM9QL9Q2zQ1:Q2zQ1:QL:QG>QKIO4QL1QM;O4O4O4p+027f0p+026Q2lf2Q2mQ1MO1O7O2pB012HQ8FQ19QPnQ3kQ>2Q19QQJO3O3Q>8Q>;QPmQ>7Q>2QQJQ><O5O4Q>=Q1Mf1Q1Hp+022Q1OO2SQNQ5=Q1BQ8up+01nO1Q8vO3SQOQ1\Q5DQ5EO1f3Q1eQ1DQ1HQ1Hp+021p+022O2p+01oO2SQPO2Q1EQ1Dp+01[QQPO3SQQeSQRQQQQ;\QM2Q1UO2Q1PQ1\QM2O2Q;^Q1PQ1\QLxO2pB1000pB1000Q7IpB212MpB212=QQRQQQQ7JQ>JQ>NQ>OQ>PQ>SQ>LQ1DQ;\QLwQ1UO2Q1PQ1\QLwO2Q;^Q1PQ1\QLeO2pB1000pB1000Q>\pB212SpB212TpB212UO4pB212=Q>GQ>IQ9OQ1BQQOO2O2eO9Q1EQ>]Q>^Q1Mf1Q7oQ1IQQNQ1\O2O1Q5DQ5EO1O4Q2|Q8@Q>_Q1BQ5DQ5EO1Q>`Q1BQ>HQ1\O1QQOO3O3O2O3Q1eQ1DQ1HQ1Hp+022p+023O2p+020O2SQSO2Q1EQ1Dp+01\QQSO3SQTeQQTQ;\QL|Q1UO2Q1PQ1\QL|O2Q;^Q1PQ1\QLoO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+02:O1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1Ip+023Q7rO2Q1IQ1Hp+023Q1OO2Q1\O2O3Q1aQ1DQ1IQ1Hp+024Q1OO2Q1\O2Q1DQ1EQ>]Q>^Q1Mf4Q7of0O1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8up+021O1Q8vO3SQUO2SQVO3pB0120f1Q1Ip+024Q7rO2SQWf0O6Q1EQ>]Q>^Q1Mf3Q7oQQWO1Q5DQ5EO1O4Q2|Q8@Q5=Q1BQ8up+020O1Q8vO3O2O3Q1aQ1:Q7zQLQQ81O2Q1:Q1EQ>jQ1@Q8@Q>jQ>^Q1Mf5f0Q5DQ5EO1O4Q>mQ2ln10112G00021112V00Q2|Q1:Q>nQ8up+022O1O1SQXO2SQYO3pB012>SQZQ1aQ1:Q2SQ19Q1Ip+025Q81O2O2QQZQ1aQ>]QQVQ>]Q1EQ>jQ>rQQYO3pB012LQ1aQ1:Q>nQ8up+021O1O1SQ[Q1:Q1EQ>jQ3dQQYO3pB012>Q1eQ>jQ2|Q1:QQ[O2SQ\O2Q63Q1AQ19Q85Q19Q86Q1AQ>kQQUO1O4O3Q>uQ8up+021O1O1O6Q>^Q1Mf4Q2SQ19Q1Ip+025Q7rO2O2Q5DQ5EO1O4f0O6Q2SQ19Q1IQ1FQ19QLQO2SQ]Q81O2O2Q59p+025Q81O2O6Q8FQ19QLQQ8GO3SQ^Q8IQLQQ4wQ80O3O6Q1EQ>jQ>xQ1Mf4QQ^Q5DQ5EO1Q>yO5SQ_QQ\O3eQ1EQ>jQQ_QQ\Q>jeO3Q2_Q1MQ2`p+02Up+02Tp+02Sp+02Rp+02Np+02Mp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02Bp+02AQL3p+02:p+029p+028p+026p+025p+023p+022QLoOIQ2zQ1:Q2zQ1:Q2zQ1:QLpQK}Q2zQ1:QK~QCaQKuO4O4QL;QLsO4Q2lQ2zQ1:QLtQLLQ2zQ1:Q2zQ1:QLMQG>QLNO4QLSQLvO4O4SQ`O4p+02:Q>8p+029Q2lf5Q2mQ1MO1Q?=Q??Q1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:QLpQK}Q2zQ1:QK~QQYQKuO4O4QL;QLsO4Q2lQQ`O4p+02:Q?@p+029Q2lf5Q2mQ1MO1O7SQaQ?CQ?DQ?FQ?GQ1MQ2mQ1MO1f5Q8FQ19QL3Q8GO3Q5DQ5EO1Q>yQQXQ1:Q3YQ8lQ3UQ8kQ1CQ8mQ?HQ1=Q1:Q?>f0Q2zQ1:Q2zQ1:Q2zQ1:QLfQLLQ2zQ1:QLMQLlQLNO4O4QLCQLkO4Q2lQ2zQ1:QLmQL;Q2zQ1:Q2zQ1:QL<QG>QL?O4QL9QLnO4O4SQbO4O5p+02;Q?Tp+02:Q2lO5f6O4O2pB012GQ3YQ3ZQQaO2SQcf0Q8tQQcO1O;Q1aQ1:Q2dp+022O1Q1:Q4DQ1MQ2`p+02Vp+02Up+02Tp+02Sp+02Op+02Np+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02Cp+02BQLip+02;p+02:p+029p+027p+026p+024p+023QLeOISQdQ2yQ2zQ1:Q2zQ1:Q2zQ1:QLfQLLQ2zQ1:QLMQ3dQLNO4O4QLCQLkO4Q2lQQbO4p+02;Q?@p+02:Q2lf6Q2mQ1MO1O7O3pB012>Q1aQ1:Q?WQ2dp+022O1Q?YO2Q1:Q1EQ1:f0Q2SQ19Q2NQ1FQ19Q2dp+023O1O2SQeQ1ZO2O2SQfO3pB012>Q1eQ1:Q2SQ19Q2NQ1FQ19Q2dp+022O1O2Q1ZO2O2SQgO2Q2[Q?]Q2dp+022O1Q?^O3SQhQ?`Q2dp+022O1Q4wQ?XO3O6Q1EQ1:QQhQQgQ1:eO3Q2_Q1MQQdQ2zQ1:Q2zQ1:Q2zQ1:QLfQLLQ2zQ1:QLMQ2|Q1:Q2dp+023O1O2QLNO4O4QLCQLkO4Q2lQQbO4p+02;Q?@p+02:Q2lf6Q2mQ1MO1Q?dQ?eQ1KQ2yQ2zQ1:Q2zQ1:Q2zQ1:QLfQLLQ2zQ1:QLMQ2|Q1:QQfO2QLNO4O4QLCQLkO4Q2lQQbO4p+02;Q?hp+02:Q2lf6Q2mQ1MO1O7Q?jQ?kQ?mQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:QL[QL;Q2zQ1:QL<Q3dQL?O4O4QL0QL`O4Q2lQ2zQ1:QLbQLCQ2zQ1:Q2zQ1:QLEQG>QLFO4QLAQLcO4O4SQiO4p+02<Q?hp+02;Q2lf7Q2mQ1MO1O7O2pB012?Q2[Q?]Q2dp+023O1Q?^O3QQff0O5Q1aQ1Dp+023Q1DQ4DQ1MQ2`p+02Wp+02Vp+02Up+02Tp+02Pp+02Op+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02Dp+02CQL^p+02<p+02;p+02:p+028p+027p+025p+024QLZOISQjQ2yQ2zQ1:Q2zQ1:Q2zQ1:QL[QL;Q2zQ1:QL<Q?{QL?O4O4QL0QL`O4Q2lQQiO4p+02<Q?hp+02;Q2lf7Q2mQ1MO1O7O3pB0120Q1aQ1Dp+023Q1DQ4DQ1MQQjQ2yQ2zQ1:Q2zQ1:Q2zQ1:QL[QL;Q2zQ1:QL<Q4HQL?O4O4QL0QL`O4Q2lQQiO4p+02<Q?hp+02;Q2lf7Q2mQ1MO1O7O3pB0120Q1aQ1:Q?|QG2Q?~O2Q1:Q1EQ1:f0Q2SQ19QG<O2SQkO3pB012>Q1eQ1:QQkO2Q2[Q@0QG2Q@1O3SQlQ@3QG2Q?}O2O6Q1EQ1:QQlQQkQ1:eO3Q2_Q1MQQjQ2zQ1:QLaQ2lQQiO4p+02<Q?hp+02;Q2lf7Q2mQ1MO1Q@:Q@;Q1KQ2yQ2zQ1:QLaQ2lQ2zQ1:QLbQLCQ2zQ1:Q2zQ1:QLEQ2|Q1:QQkO2SQmQLFO4QLAQLcO4O4O4p+02<Q@<p+02;Q2lf7Q2mQ1MO1O7Q@>Q@?Q@AQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:QLVQ2lQ2zQ1:QLWQL0Q2zQ1:Q2zQ1:QL2Q3dQL5O4QK}QLXO4O4O4p+02=Q@<p+02<Q2lf8Q2mQ1MO1O7O2pB012?QQlQQkf0O5Q1aQ1:Q@LQQkQL\O2Q1:Q1EQ1:f0Q2SQ19Q@MQG<QQ]O2O2SQnO3pB012>Q1eQ1:Q2SQ19Q@MQG<Q1FQ19QL\O2O2O2SQoO2Q2[Q@PQQkQL\O3SQpQ@RQQkQL\O2O6Q1EQ1:QQpQQoQ1:eO3Q2_Q1MQ2`p+02Xp+02Wp+02Vp+02Up+02Qp+02Pp+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02DQLTp+02=p+02<p+02;p+029p+028p+026p+025QLPOIQ2zQ1:QLVQ2lQ2zQ1:QLWQL0Q2zQ1:Q2zQ1:QL2QQmQL5O4QK}QLXO4O4O4p+02=Q@<p+02<Q2lf8Q2mQ1MO1Q@WQ@YQ1KQ2yQ2zQ1:QLVQ2lQ2zQ1:QLWQL0Q2zQ1:Q2zQ1:QL2Q2|Q1:QQnO2QL5O4QK}QLXO4O4O4p+02=Q@[p+02<Q2lf8Q2mQ1MO1O7Q@]Q@^Q@`Q3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:QL@Q2lQ2zQ1:QLGQLHQ2zQ1:Q2zQ1:QLJQ3dQLKO4QLLQLOO4O4O4p+02>Q@[p+02=Q2lf9Q2mQ1MO1O7O2pB012?Q2[Q@PQQkQLQO3QQnf0O5Q1aQ1Dp+025Q1DQ4DQ1MQ2`p+02Yp+02Xp+02Wp+02Vp+02Rp+02Qp+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02EQL=p+02>p+02=p+02<p+02:p+029p+027p+026QK|OISQqQ2yQ2zQ1:QL@Q2lQ2zQ1:QLGQLHQ2zQ1:Q2zQ1:QLJQ2|Q1:Q2SQ19Q@MQG<f0O2O2O2QLKO4QLLQLOO4O4O4p+02>Q@[p+02=Q2lf9Q2mQ1MO1O7O3pB0120Q1aQ1DQ1IQ2Np+025Q1ZO2QERQ1cQ1cO2SQrO2Q1DQ4DQ1MQQqQ2yQ2zQ1:QL@Q2lQ2zQ1:QLGQLHQ2zQ1:Q2zQ1:QLJQ4HQLKO4QLLQLOO4O4O4p+02>Q@[p+02=Q2lf9Q2mQ1MO1O7O3pB0120Q7BQ1Mf8Q1Hp+029Q1OO2SQsQ1IQ1Hp+028p+029O2SQtQ1OO2Q1\Q5DQ5EO1f9Q1eQ1DQ1HQQtp+026O2SQuO2Q1EQ1Dp+01bQQuO3SQveSQwQQvQ;\QK{Q1UO2SQxQ1PQ1\QK{O2Q;^Q1PQ1\Q2bQ1HQ1Hp+02<p+02:O2Q1UO2Q1UO2O2pB1000pB1000SQyQ7IpB212MpB212=QQwQQvQ7JQ1PQ7MQ1IQ1Hp+029p+02:O2SQzQ1OO2SQ{O2Q1PQ7PQQ{O2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQ7MQ7PQ7\QQ{QQ{Q1eQ1DQQ{O2O<QQxQQyQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQNuQ1}Q1|O1Q@yQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q@{Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1QA0O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQA1QNxQA5pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01ip+02>p+02=p+02@p+02?f6fZp+01mp+024O9pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=O9Q1EQ2HQ7nQ1Mf8Q7oQ1IQQsQ1\O2O1Q5DQ5EO1O4Q2IO3Q1eQ1DQ1HQQzp+027O2SQ|O2Q1EQ1Dp+01cQQ|O3SQ}eQQ}Q;\Q1HQ1Hp+02;p+029O2Q1UO2SQ~Q1UO2Q1PQ1\QQ~O2Q;^Q1PQ1\Q2bQ1HQ1Hp+02=p+02;O2Q1UO2Q1UO2SR0O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ7uQ7xf0p+02AO1pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1EQ1DQ1Ip+02:Q7rO2Q1IQ1Hp+02:Q1OO2Q1\O2O3Q1aQ1DQ1IQ1Hp+02;Q1OO2Q1\O2Q1DQ1EQ2HQ7nQ1Mf;Q7of0O1Q5DQ5EO1O4Q2IO3pB0120f1Q1Ip+02;Q7rO2SR1f0O6Q1EQ2HQ7nQ1Mf:Q7oQR1O1Q5DQ5EO1O4Q2IO3Q1aQ1:Q7zQ2SQ19p+02<O2SR2Q81O2Q1:Q1EQ3QQ82Q1:O2SR3Q3UQ82Q1:Q2HQ82Q7nQ1Mf<f0Q5DQ5EO1O4Q2|Q1CQ83f<f0Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ2SQ19Q1IQ2Np+029Q1ZO2SR4QQrO2SR5O2SR6O4O2O2SR7O3O2Q88n0100000020100QR6O4Q3UQ82Q1:Q2|Q1CQ83f<Q2SQ19Q1Ip+02=Q7rO2SR8O2SR9Q8;Q2SQ19Q1IQR4QG<O2O2SR:O1O3SR;O2SR<QR:O4SR=O3pB012>SR>Q1aQ1:Q2SQ19Q1Ip+02<Q81O2O2QR>Q1aQ8@Q8;Q2SQ19Q1IQ2Np+028Q1ZO2SR?QG<O2O2SR@O1SRAQ8@Q1EQR3Q3UQ82Q1:Q2HQ82Q7nQ1Mf<QR9Q5DQ5EO1O4Q2|Q1CQ83f<QR9f0O3O2Q88n0100000020000QR:O4QR=O3pB012KQ1aQ2HQ2IQ2HQ1EQR3Q3UQ82Q1:Q2HQ82f0QR<Q88n0100000020100QR:O4QR=O3pB012>Q1eQR3Q3UQ82Q1:Q2|Q1CQ83f;Q2SQ19Q1Ip+02<Q7rO2O2SRBQRAO3O2QR@O4SRCO2Q7nQ1Mf;QRBQ5DQ5EO1O4f0O6Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQR@O4O2O2Q8EQR@O1O6Q2SQ19Q1IQ1FQ19QR2O2Q81O2O2Q59p+02<Q81O2O6Q8FQ19QR2Q8GO3SRDQ8IQR2Q4wQ80O3O6Q1EQR3Q3UQ82Q1:Q8JQ1Mf;QRDQ5DQ5EO1Q84Q5DQ5EO1Q1FQ1AQ85Q19Q86Q1AQ2SQ19Q1IQR?QQrO2O2SREO4O2O2O5QREO4SRFQRCO3eQ1EQR3QRFQRCQR3eO3Q2_Q1MQ2`p+02\p+02[p+02Zp+02Yp+02Up+02Tp+02Qp+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02HQ2SQ19p+02=O2SRGp+02Ap+02@p+02?p+02=p+02<p+02:p+029QR0OIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QLFQ2|Q1:Q2SQ19QR0O2O2Q2{O4QLCQLEO4Q2|Q1:p+02ZO2SRHQ2zQ1:Q2zQ1:Q2{QLSQ2{O4SRIQLUQLBO4O4Q2|Q1:p+02\O2SRJQ2zQ1:Q2zQ1:Q2zQ1:Q2{QLAQ2{O4SRKQLLQLMO4QLHQ2zQ1:QLJQ2|Q1:QRGO2SRLQLKO4O4O4SRMQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QKGQ2{O4QL;QL<O4QL6Q2zQ1:QL8Q2|Q1:Q2SQ19Q1Hp+02<p+01fO2O2O2QL:O4O4SRNQ2|Q1:p+02[O2SROQ2zQ1:Q2zQ1:Q2zQ1:Q2{QL9Q2{O4SRPQ2|Q1:QR6O2QK~O4QL0Q2zQ1:QL2Q2|Q1:Q2SQ19Q1Ip+02>p+028O2O2O2QL5O4SRQO4O4O4p+02AQ@[p+02@Q2lf<Q2mQ1MO1QAYQAZQ1KQ2yQ2zQ1:QRMQ2lQ2zQ1:QRNQROQ2zQ1:Q2zQ1:QRPQ2|Q1:QR:O2QK~O4QL0QRQO4O4O4p+02AQA[p+02@Q2lQR;Q2mQ1MO1O7SRRQA^QA_QAaQ8jQ1MQ2mQ1MO1f<Q8FQ19QRGQ8GO3SRSQ5DQ5EO1QR7QR;Q1CQ3YQ8lQ3UQ8kQ1CQ8mQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QL5Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02>p+02<O2Q1UO2SRTQ1UO2SRUO2O2Q2{O4QL0QL2O4QROQ2zQ1:QRPQL>QK~O4O4Q2|Q1:p+02]O2SRVQ2zQ1:Q2zQ1:Q2zQ1:Q2{QK}Q2{O4SRWQL;QL<O4QL6Q2zQ1:QL8Q2|Q1:Q2SQ19p+02>O2SRXO2SRYQL:O4O4O4SRZQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QK]Q2{O4QLCQLEO4QRHQ2zQ1:QRIQ2|Q1:Q2SQ19Q1Hp+02=p+01gO2O2O2QLBO4O4SR[QRJQ2zQ1:Q2zQ1:QRKQ2|Q1:Q2SQ19Q1IQ2Np+02:Q1ZO2SR\QQrO2O2O2QLMO4QLHQ2zQ1:QLJQ2|Q1:Q2SQ19Q1Ip+02?p+029O2O2O2QLKO4SR]O4O4O4p+02BQAip+02AQ2lO5f0O4O2pB012GQ3YQ3ZQRRO2g03RcQ82Q1:Q8JQ1Mf<QRSQ5DQ5EO1QR7O5SR^QR<QR6QR:f0O7Q3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:QRZQ2lQ2zQ1:QR[QRJQ2zQ1:Q2zQ1:QRKQ3dQLMO4QLHQR]O4O4O4p+02BQA[p+02AQ2lQ83f=Q2SQ19Q1Ip+02>Q7rO2SR_O2SR`Q8;Q2SQ19Q1IQR\QG<O2O2SRaO1O3Q2mQ1MO1O7O2pB012?QR6QR:g03TAQ82Q1:QR^QR<QR6QR:f0O7O5O;Q1aQ8@Q5=Q1BQ8uQR5O1Q8vO3SRbQ8@Q4DQ1MQ2`p+02]p+02\p+02[p+02Zp+02Vp+02Up+02Rp+02Qp+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02IQRXp+02Bp+02Ap+02@p+02>p+02=p+02;p+02:QRUOIQ2yQ2zQ1:QRZQ2lQ2zQ1:QR[QRJQ2zQ1:Q2zQ1:QRKQ2|Q1:QRaO2QLMO4QLHQR]O4O4O4p+02BQA[p+02AQ2lQ83f=QR`f0O3Q2mQ1MO1O7O3pB012KQ8yQ1Mf<Q7oQR8O1SRcQRbfDf1O6Q1LQ1MQ83f<QRcQRbO3O2Q1eQ1DQ1HQ1Hp+02=p+02>O2p+02;O2SRdO2Q1EQ1Dp+01gQRdO3SReeQReQ;\Q1HQ1Hp+02?p+02=O2Q1UO2SRfQ1UO2Q1PQ1\QRfO2Q;^Q1PQ1\Q2bQ1HQ1Hp+02Ap+02?O2Q1UO2Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ93Q96f0p+02Cp+02Ep+023p+029O4pB2126pB212BpB212CpB212DpB212EpB212MpB212=Q1PQ1\QR_O2Q1eQ1DQ1HQ1Hp+02>p+02?O2p+02<O2SRgO2Q1EQ1Dp+01hQRgO3SRheQRhQ7JQ1PQ1IQ1Ip+02@Q7rO2SRiQ7LO2SRjQ1TO2Q1PQ1IQRiQ1JQ13O1O2SRkQ1TO2Q7QQ1DQ1DQ1PQ1Df0pB012GQ1PQ7SQRjQRkQ7TQ1DQ1DQ1DQ1DQ1DQ1DQ1IQ1Df0pB012GQ1Df0pB012GQ1Df0pB012GQ1IQ7UQRiQRiQ1eQ1DQRiO2SRlQ7LQ1JQ13O1Q7[OBQ1TQ1TQ9=O<Q;\Q1HQ1Hp+02@p+02>O2Q1UO2SRmQ1UO2Q1PQ1\QRmO2Q;^Q1PQ1\Q2bQ1HQ1Hp+02Bp+02@O2Q1UO2Q1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQP1Q1}Q1|O1QA|Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QA}Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QNvQ2CQ25O1QB0O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQB1QNxQB5pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01op+02Dp+02Ep+02Cp+02Ff6f`p+023p+02:p+02;O:pB2126pB212BpB212CpB212DpB212EpB212MO4pB212=Q1PQ1IQ1Ip+02?Q7rO2SRnQ7LO2Q1TO2eQ1PQ1IQRnQ7KQ9OQ1BQ5=Q1BQ8uQ1IQ2Np+02;Q1ZO2QQrO2O1Q8vO3O2O1O2Q1TO2SRoeQRoQRlQ9QQ1EQ1DQRiQRiO3O1Q9SQ9TQ9UQ1Ip+02BQ7rO2SRpQ7KQ9OQ1BQ5=Q1BQ8uQ1IQ2Np+02>Q1ZO2QQrO2O1Q8vO3O2O1SRqp+02BQ9[f3f2Q9\Q1EQ1DQRpQRpO3Q1^Q1EQ1DQ1IQRpQRqO2SRrQ1Ip+02BQ9YO2O3SRsQ9`O2f1Q9\QRsQ9`Q57Q1DQ1IQRpQ1JQ13O1O2SRtQRtQ1Ip+02BQ9bO2SRuQ9dQ1DQ1DQ9eQRpQRpf1O6Q9fQ1DQRuQRtQ9gp+02BQ7rQ1JQ13O1O3O4O6Q9iO4O4Q9jp+02BQRpQRrQ9[O4eO7Q9kQRpQRqp+02BQ9[O4Q9lQ1MfBQ1Hp+02CQ1OO2SRvQ1IQ1Hp+02Bp+02CO2Q1OO2SRwQ7oQ1Ip+02CQ7rO2O1SRxQ5=Q1BQ8uQ1IQ2Np+02?Q1ZO2QQrO2O1Q8vO3SRyfCO7Q1NQ1MQ83fBQRxQRyO3QRvQRwO4Q83fCQ7oQ1Ip+02DQ7rO2O1Q5=Q1BQ8uQ1IQ2Np+02@Q1ZO2QQrO2O1Q8vO3O3Q1CQ9qQ1EQ1Cf0Q83fDQ7oQ1Ip+02EQ7rO2O1Q5=Q1BQ8uQ1IQ2Np+02AQ1ZO2QQrO2O1Q8vO3O3O3Q2_Q1MQ2`p+02ep+02dp+02cp+02bp+02^p+02]p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02Rp+02QQ2SQ19p+02FO2SRzp+02Jp+02Ip+02Hp+02Fp+02Ep+02Cp+02BQ2bQ1HQ1Hp+02Fp+02DO2Q1UO2Q1UO2SR{OIQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QL2Q2|Q1:Q2SQ19QR{O2O2Q2{O4Q2|Q1:p+02_O2SR|Q2zQ1:Q2{QL;Q2{O4SR}O4Q2|Q1:p+02cO2SR~Q2zQ1:Q2zQ1:Q2{QL6Q2{O4SS0Q2|Q1:Q2SQ19p+02BO2O2QRPO4O4Q2|Q1:p+02eO2SS1Q2zQ1:Q2zQ1:Q2zQ1:Q2{QROQ2{O4SS2QRVQRWO4Q2|Q1:p+02aO2SS3Q2zQ1:Q2zQ1:Q2{QL0Q2{O4SS4Q2|Q1:QRzO2SS5QL8O4O4O4SS6Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QM6Q2{O4Q2|Q1:p+02^O2SS7Q2zQ1:Q2{QLLQ2{O4SS8O4Q2|Q1:p+02bO2SS9Q2zQ1:Q2zQ1:Q2{QLHQ2{O4SS:Q2|Q1:Q2SQ19Q1Hp+02Ep+01oO2O2O2QRIO4O4SS;Q2|Q1:p+02dO2SS<Q2zQ1:Q2zQ1:Q2zQ1:Q2{QRHQ2{O4SS=Q2|Q1:Q2SQ19Q1IQ2Np+02BQ1ZO2QG<O2O2O2QRKO4Q2|Q1:p+02`O2SS>Q2zQ1:Q2zQ1:Q2{QLCQ2{O4SS?Q2|Q1:Q2SQ19Q1Ip+02Gp+02AO2O2O2QLJO4SS@O4O4O4p+02JQA[p+02IQ2lf1Q2mQ1MO1QB`QBaQ1KQ2yQ2zQ1:QS6Q2lQ2zQ1:QS;QS<Q2zQ1:Q2zQ1:QS=QS5QRKO4QS>QS@O4O4O4p+02JQBbp+02IQ2lf1Q2mQ1MO1O7QBdQBeQBgQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QLJQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Gp+02EO2Q1UO2Q1UO2SSAO2SSBO2Q2{O4QS>QS?O4QS<Q2zQ1:QS=Q2|Q1:Q2SQ19p+02CO2SSCO2QRKO4O4Q2|Q1:p+02fO2SSDQ2zQ1:Q2zQ1:Q2zQ1:Q2{QRJQ2{O4SSEQS7QS8O4QS9Q2zQ1:QS:Q2|Q1:Q2SQ19p+02GO2SSFO2SSGQRIO4O4O4SSHQ2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QM0Q2{O4QR|QR}O4QR~Q2zQ1:QS0Q2|Q1:Q2SQ19Q1Hp+02Fp+020O2O2SSIO2QRPO4O4SSJQS1Q2zQ1:Q2zQ1:QS2Q3dQRWO4QS3Q2zQ1:QS4Q2|Q1:Q2SQ19Q1Ip+02Hp+02BO2O2SSKO2QL8O4SSLO4O4O4p+02KQBbp+02JQ2lf2Q2mQ1MO1O7O2pB012?Q2[Q2\QRzQ=CO3SSMQRzQ57Q1:QSMQ2SQ19Q1Ip+02FQ1\O2SSNO2SSOQRzQ57Q1:QSMQ2SQ19Q1IQ1FQ19QRzO2Q1\O2O2QSOQ58QRzQ4wQ=?O3Q59p+02FQ1\O2O6Q9dQ1DQ1:QBxQSNp+02FQByp+02FO1O6O6O5Q1aQ1:Q7zp+02eQ=@O2Q1:Q1EQ1:QB}QB~p+02fO1O3pB012>Q1aQ1DQ1FQ19p+02eO2SSPQ1DQ1EQ1:QC2QB~p+02fO1O3pB0120Q1aQ1:p+02eQ1:Q1EQ1:QC3QB~p+02fO1O3pB012>Q1eQ1:QB~p+02eO1O2Q2SQ19QSPO2QC4p+02eO1O6Q1IQSPQ1\O2QByQSPO1O6Q8FQ19p+02eQ=CO3SSQQ8Ip+02eQ4wQ=?O3O6Q1EQ1:QBzQ19QSQQB|O3QB~p+02eO1Q1:eO3Q2_Q1MQ2`p+02fp+02ep+02dp+02cp+02_p+02^p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02RQSFp+02Kp+02Jp+02Ip+02Gp+02Fp+02Dp+02CQSAOISSRQ2zQ1:QSHQ2lQ2zQ1:QSJQS1Q2zQ1:Q2zQ1:QS2QSGQRWO4QS3QSLO4O4O4SSSp+02KQBbp+02JQ2lf2Q2mQ1MO1QC9QC;Q1KQ2yQSSp+02KQB~p+02fO1p+02JQ2lf2Q2mQ1MO1O7SSTQC>QC?QCAQ3XQ1:Q1:Q3YQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QL8Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Hp+02FO2Q1UO2Q1UO2SSUO2SSVO2Q2{O4QS3QS4O4QS1Q2zQ1:QS2Q2|Q1:Q2SQ19p+02DO2SSWO2QRWO4O4Q2|Q1:p+02gO2SSXQ2zQ1:Q2zQ1:Q2zQ1:Q2{QRVQ2{O4SSYQR|QR}O4QR~Q2zQ1:QS0Q2|Q1:Q2SQ19p+02HO2SSZO2SS[QRPO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLzQ2{O4QS>QS?O4QS<Q2zQ1:QS=Q2|Q1:Q2SQ19Q1Hp+02Gp+021O2O2SS\O2QRKO4O4QSDQ2zQ1:Q2zQ1:QSEQS[QS8O4QS9Q2zQ1:QS:Q2|Q1:Q2SQ19Q1Ip+02Ip+02CO2O2SS]O2QRIO4O4O4O4SS^p+02Lf0p+02KQ2lf3Q2mQ1MO1O7O2pB012?QBzQ19Q8FQ19p+02fQ=CO3QB|O3QB~p+02fO1f0O5QCLQ1MQSRQSTQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QSYQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Vp+02TO2Q1UO2Q1UO2SS_O2O2Q2{O4Q2|Q1:p+02oO2SS`Q2zQ1:Q2{QS1Q2{O4SSaO4Q2|Q1:p+033O2SSbQ2zQ1:Q2zQ1:Q2{Q2|Q1:p+02iO2SScQ2{O4SSdQ2|Q1:Q2SQ19p+02RO2SSeO2SSfQ2zQ1:Q2{QS3Q2{O4SSgO4O4Q2|Q1:p+035O2Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+02kO2SShQ2{O4Q2|Q1:p+02mO2SSiQ2zQ1:Q2{QR~Q2{O4SSjO4Q2|Q1:p+031O2SSkQ2zQ1:Q2zQ1:Q2{QSXQ2{O4SSlQ2|Q1:Q2SQ19p+02VO2SSmO2SSnQ2zQ1:Q2{QR|Q2{O4SSoO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+02?O2O2Q2{O4Q2|Q1:p+02nO2SSpQ2zQ1:Q2{QS<Q2{O4SSqO4Q2|Q1:p+032O2SSrQ2zQ1:Q2zQ1:Q2{Q2|Q1:p+02hO2SSsQ2{O4SStQ2|Q1:Q2SQ19Q1Hp+02Up+02?O2O2O2Q2zQ1:Q2{QS>Q2{O4SSuO4O4Q2|Q1:p+034O2SSvQ2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:p+02jO2SSwQ2{O4SSxQSnQ2zQ1:Q2{QS9Q2{O4SSyO4Q2|Q1:p+030O2SSzQ2zQ1:Q2zQ1:Q2{QSDQ2{O4SS{Q2|Q1:Q2SQ19Q1Ip+02Wp+02QO2O2O2Q2zQ1:Q2{QS7Q2{O4SS|O4O4O4O4p+02ZQB~p+035O1p+02YQ2lfAQ2mQ1MO1O7Q2yQ2cp+035p+034p+033p+032f>f=f<p+02np+02mQSmf;f:f9f8f7f6f5p+02jp+02ip+02hp+02gp+02fp+02ep+02dp+02cp+02bp+02af4f3f2f1OOp+02ZQB~p+035O1p+02YQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Xp+02Vp+02Up+02Sp+02RQS_O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cO2pB012dO2pB012ep+02bQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QSEQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Up+02SO2Q1UO2Q1UO2SS}O2O2Q2{O4QSpQSqO4QSrQ2zQ1:QStQ2|Q1:Q2SQ19p+02QO2SS~O2ST0QSuO4O4QSvQ2zQ1:Q2zQ1:QSxQ2|Q1:p+02lO2ST1QSyO4QSzQ2zQ1:QS{Q2|Q1:Q2SQ19p+02UO2ST2O2ST3QS|O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QRYQ2{O4QSiQSjO4QSkQ2zQ1:QSlQ2|Q1:Q2SQ19Q1Hp+02Tp+02>O2O2O2QSoO4O4QSbQ2zQ1:Q2zQ1:QSdQT3QSgO4QS`Q2zQ1:QSaQ2|Q1:Q2SQ19Q1Ip+02Vp+02PO2O2O2QSYO4O4O4O4p+02YQB~p+034O1p+02XQ2lf@Q2mQ1MO1O7Q2yQ2cp+034p+033p+032p+031p+030f=f<p+02mp+02lQT2f;f:f9f8f7f6f5p+02ip+02hp+02gp+02fp+02ep+02dp+02cp+02bp+02ap+02`f4f3f2f1OOp+02YQB~p+034O1p+02XQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Wp+02Up+02Tp+02Rp+02QQS}O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cO2pB012dp+02aQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS2Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Tp+02RO2Q1UO2Q1UO2ST4O2O2Q2{O4QSiQSjO4QSkQ2zQ1:QSlQ2|Q1:Q2SQ19p+02PO2ST5O2ST6QSoO4O4QSbQ2zQ1:Q2zQ1:QSdQShQSgO4QS`Q2zQ1:QSaQ2|Q1:Q2SQ19p+02TO2ST7O2ST8QSYO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QRLQ2{O4QT1QSyO4QSzQ2zQ1:QS{Q2|Q1:Q2SQ19Q1Hp+02Sp+02=O2O2O2QS|O4O4QSrQ2zQ1:Q2zQ1:QStQT8QSuO4QSpQ2zQ1:QSqQ2|Q1:Q2SQ19Q1Ip+02Up+02OO2O2O2QSEO4O4O4O4p+02XQB~p+033O1p+02WQ2lf?Q2mQ1MO1O7Q2yQ2cp+033p+032p+031p+030p+02op+02nf<p+02lp+02kQT7f;f:f9f8f7f6f5p+02hp+02gp+02fp+02ep+02dp+02cp+02bp+02ap+02`p+02_f4f3f2f1OOp+02XQB~p+033O1p+02WQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Vp+02Tp+02Sp+02Qp+02PQT4O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bO2pB012cp+02`QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS=Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Sp+02QO2Q1UO2Q1UO2ST9O2O2Q2{O4QT1QSyO4QSzQ2zQ1:QS{Q2|Q1:Q2SQ19p+02OO2ST:O2ST;QS|O4O4QSrQ2zQ1:Q2zQ1:QStQSwQSuO4QSpQ2zQ1:QSqQ2|Q1:Q2SQ19p+02SO2ST<O2ST=QSEO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:QR2O2Q2{O4QShQSgO4QS`Q2zQ1:QSaQ2|Q1:Q2SQ19Q1Hp+02Rp+02<O2O2O2QSYO4O4QSkQ2zQ1:Q2zQ1:QSlQT=QSoO4QSiQ2zQ1:QSjQ2|Q1:Q2SQ19Q1Ip+02Tp+02NO2O2O2QS2O4O4O4O4p+02WQB~p+032O1p+02VQ2lf>Q2mQ1MO1O7Q2yQ2cp+032p+031p+030p+02op+02np+02mp+02lp+02kp+02jQT<f;f:f9f8f7f6f5p+02gp+02fp+02ep+02dp+02cp+02bp+02ap+02`p+02_p+02^f4f3f2f1OOp+02WQB~p+032O1p+02VQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Up+02Sp+02Rp+02Pp+02OQT9O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aO2pB012bQSCQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS0Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Rp+02PO2Q1UO2Q1UO2ST>O2O2Q2{O4QShQSgO4QS`Q2zQ1:QSaQ2|Q1:Q2SQ19p+02NO2ST?O2ST@QSYO4O4QSkQ2zQ1:Q2zQ1:QSlQScQSoO4QSiQ2zQ1:QSjQSfQS2O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{Q2|Q1:Q2SQ19p+02;O2O2Q2{O4QSwQSuO4QSpQ2zQ1:QSqQ2|Q1:Q2SQ19Q1Hp+02Qp+02;O2O2O2QSEO4O4QSzQ2zQ1:Q2zQ1:QS{QSfQS|O4QT1Q2zQ1:QSyQ2|Q1:Q2SQ19Q1Ip+02Sp+02MO2O2O2QS=O4O4O4O4p+02VQB~p+031O1p+02UQ2lf=Q2mQ1MO1O7Q2yQ2cp+031p+030p+02op+02np+02mp+02lp+02kp+02jp+02iQSeQT?f:f9f8f7f6f5p+02fp+02ep+02dp+02cp+02bp+02ap+02`p+02_p+02^p+02]f4f3f2f1OOp+02VQB~p+031O1p+02UQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Tp+02Rp+02Qp+02Op+02NQT>O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`O2pB012aQSIQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS:Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Qp+02OO2Q1UO2Q1UO2STAO2O2Q2{O4QSwQSuO4QSpQ2zQ1:QSqQ2|Q1:Q2SQ19p+02MO2STBO2STCQSEO4O4QSzQ2zQ1:Q2zQ1:QS{QSsQS|O4QT1Q2zQ1:QSyQT0QS=O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QL>Q2{O4QScQSoO4QSiQ2zQ1:QSjQ2|Q1:Q2SQ19Q1Hp+02Pp+02:O2O2STDO2QS2O4O4QS`Q2zQ1:Q2zQ1:QSaQT0QSYO4QShQ2zQ1:QSgQ2|Q1:Q2SQ19Q1Ip+02Rp+02LO2O2O2QS0O4O4O4O4p+02UQB~p+030O1p+02TQ2lf<Q2mQ1MO1O7Q2yQ2cp+030p+02op+02np+02mp+02lp+02kp+02jp+02ip+02hQS~QTBQTDf9f8f7f6f5p+02ep+02dp+02cp+02bp+02ap+02`p+02_p+02^p+02]p+02\f4f3f2f1OOp+02UQB~p+030O1p+02TQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Sp+02Qp+02Pp+02Np+02MQTAO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`QSFQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS4Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Pp+02NO2Q1UO2Q1UO2STEO2O2Q2{O4QScQSoO4QSiQ2zQ1:QSjQ2|Q1:Q2SQ19p+02LO2STFO2STGQS2O4O4QS`Q2zQ1:Q2zQ1:QSaQSXQSYO4QShQ2zQ1:QSgQT6QS0O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLUQ2{O4QSsQS|O4QT1Q2zQ1:QSyQ2|Q1:Q2SQ19Q1Hp+02Op+029O2O2STHO2QS=O4O4QSpQ2zQ1:Q2zQ1:QSqQT6QSEO4QSwQ2zQ1:QSuQ2|Q1:Q2SQ19Q1Ip+02Qp+02KO2O2O2QS:O4O4O4O4p+02TQB~p+02oO1p+02SQ2lf;Q2mQ1MO1O7Q2yQ2cp+02op+02np+02mp+02lp+02kp+02jp+02ip+02hp+02gQT5QTFQTHQT5f8f7f6f5p+02dp+02cp+02bp+02ap+02`p+02_p+02^p+02]p+02\p+02[f4f3f2f1OOp+02TQB~p+02oO1p+02SQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Rp+02Pp+02Op+02Mp+02LQTEO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_QSKQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS?Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Op+02MO2Q1UO2Q1UO2STIO2O2Q2{O4QSsQS|O4QT1Q2zQ1:QSyQ2|Q1:Q2SQ19p+02KO2STJO2STKQS=O4O4QSpQ2zQ1:Q2zQ1:QSqQSDQSEO4QSwQ2zQ1:QSuQT;QS:O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QL_Q2{O4QSXQSYO4QShQ2zQ1:QSgQ2|Q1:Q2SQ19Q1Hp+02Np+028O2O2STLO2QS0O4O4QSiQ2zQ1:Q2zQ1:QSjQT;QS2O4QScQ2zQ1:QSoQ2|Q1:Q2SQ19Q1Ip+02Pp+02JO2O2STMO2QS4O4O4O4O4p+02SQB~p+02nO1p+02RQ2lf:Q2mQ1MO1O7Q2yQ2cp+02np+02mp+02lp+02kp+02jp+02ip+02hp+02gp+02fQT:QTJQTLQT:QTMf7f6f5p+02cp+02bp+02ap+02`p+02_p+02^p+02]p+02\p+02[p+02Zf4f3f2f1OOp+02SQB~p+02nO1p+02RQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Qp+02Op+02Np+02Lp+02KQTIO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^QSBQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QR}Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Np+02LO2Q1UO2Q1UO2STNO2STOO2Q2{O4QSXQSYO4QShQ2zQ1:QSgQ2|Q1:Q2SQ19p+02JO2STPO2STQQS0O4O4QSiQ2zQ1:Q2zQ1:QSjQS1QS2O4QScQ2zQ1:QSoQT@QS4O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLjQ2{O4QSDQSEO4QSwQ2zQ1:QSuQ2|Q1:Q2SQ19Q1Hp+02Mp+027O2O2STRO2QS:O4O4QT1Q2zQ1:Q2zQ1:QSyQT@QS=O4QSsQ2zQ1:QS|Q2|Q1:Q2SQ19Q1Ip+02Op+02IO2O2STSO2QS?O4O4O4O4p+02RQB~p+02mO1p+02QQ2lf9Q2mQ1MO1O7Q2yQ2cp+02mp+02lp+02kp+02jp+02ip+02hp+02gp+02fp+02eQT?QTPQTRQT?QTSQTOf6f5p+02bp+02ap+02`p+02_p+02^p+02]p+02\p+02[p+02Zp+02Yf4f3f2f1OOp+02RQB~p+02mO1p+02QQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Pp+02Np+02Mp+02Kp+02JQTNO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]QL~QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QS8Q2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Mp+02KO2Q1UO2Q1UO2STTO2STUO2Q2{O4QSDQSEO4QSwQ2zQ1:QSuQ2|Q1:Q2SQ19p+02IO2STVO2STWQS:O4O4QT1Q2zQ1:Q2zQ1:QSyQS<QS=O4QSsQ2zQ1:QS|QTCQS?O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QL4Q2{O4QS1QS2O4QScQ2zQ1:QSoQ2|Q1:Q2SQ19Q1Hp+02Lp+026O2O2STXO2QS4O4O4QShQ2zQ1:Q2zQ1:QSgQTCQS0O4QSXQ2zQ1:QSYQ2|Q1:Q2SQ19Q1Ip+02Np+02HO2O2STYO2QR}O4O4O4O4p+02QQB~p+02lO1p+02PQ2lf8Q2mQ1MO1O7Q2yQ2cp+02lp+02kp+02jp+02ip+02hp+02gp+02fp+02ep+02dQTBQTVQTXQTBQTYQTUQL3f5p+02ap+02`p+02_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xf4f3f2f1OOp+02QQB~p+02lO1p+02PQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Op+02Mp+02Lp+02Jp+02IQTTO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\p+02\QCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QRWQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Lp+02JO2Q1UO2Q1UO2STZO2ST[O2Q2{O4QS1QS2O4QScQ2zQ1:QSoQS[QS4O4O4QShQ2zQ1:Q2zQ1:QSgQR~QS0O4QSXQ2zQ1:QSYQTGQR}O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLRQ2{O4QS<QS=O4QSsQ2zQ1:QS|Q2|Q1:Q2SQ19Q1Hp+02Kp+025O2O2ST\O2QS?O4O4QSwQ2zQ1:Q2zQ1:QSuQTGQS:O4QSDQ2zQ1:QSEQ2|Q1:Q2SQ19Q1Ip+02Mp+02GO2O2ST]O2QS8O4O4O4O4p+02PQB~p+02kO1p+02OQ2lf7Q2mQ1MO1O7Q2yQ2cp+02kp+02jp+02ip+02hp+02gp+02fp+02ep+02dp+02cQTFQSZQT\QTFQT]QT[QLQp+02ap+02`p+02_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wf4f3f2f1OOp+02PQB~p+02kO1p+02OQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Np+02Lp+02Kp+02Ip+02HQTZO6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[p+02QQCMQ1:Q1:QCNQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QRKQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Kp+02IO2Q1UO2Q1UO2ST^O2ST_O2Q2{O4QS<QS=O4QSsQ2zQ1:QS|QSGQS?O4O4QSwQ2zQ1:Q2zQ1:QSuQS9QS:O4QSDQ2zQ1:QSEQTKQS8O4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QL]Q2{O4QR~QS0O4QSXQ2zQ1:QSYQ2|Q1:Q2SQ19Q1Hp+02Jp+024O2O2ST`O2QR}O4O4QScQ2zQ1:Q2zQ1:QSoQTKQS4O4QS1Q2zQ1:QS2Q2|Q1:Q2SQ19Q1Ip+02Lp+02FO2O2STaO2QRWO4O4O4O4p+02OQB~p+02jO1p+02NQ2lf6Q2mQ1MO1O7Q2yQ2cp+02jp+02ip+02hp+02gp+02fp+02ep+02dp+02cp+02bQTJQSFQT`QTJQTaQT_QL\p+02`p+02_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Uf3f2f1OOp+02OQB~p+02jO1p+02NQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Mp+02Kp+02Jp+02Hp+02GQT^O6O3QCrO2O2pB012WO2pB012XO2pB012YO2pB012Zp+02PQCMQ1:Q1:QCNQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QRPQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Jp+02HO2Q1UO2STbQ1UO2STcO2STdO2Q2{O4QR~QS0O4QSXQ2zQ1:QSYQS5QR}O4O4QScQ2zQ1:Q2zQ1:QSoQS3QS4O4QS1Q2zQ1:QS2QTQQRWO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLhQ2{O4QS9QS:O4QSDQ2zQ1:QSEQ2|Q1:Q2SQ19Q1Hp+02Ip+023O2STeO2STfO2QS8O4O4QSsQ2zQ1:Q2zQ1:QS|QTQQS?O4QS<Q2zQ1:QS=Q2|Q1:Q2SQ19Q1Ip+02Kp+02EO2STgO2SThO2QRKO4O4O4O4p+02NQB~p+02iO1p+02MQ2lf5Q2mQ1MO1O7Q2yQ2cp+02ip+02hp+02gp+02fp+02ep+02dp+02cp+02bp+02aQTPQRzQTfQTPQThQTdQLgp+02_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sf2f1OOp+02NQB~p+02iO1p+02MQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Lp+02Jp+02Ip+02Gp+02FQTcO6O3QCrO2O2pB012WO2pB012XO2pB012Yp+02OQCMQ1:Q1:QCNQ1CQ1CQ1^Q1EQ3ZQ2yQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:QRIQ2|Q1:Q2SQ19Q2bQ1HQ1Hp+02Ip+02GO2Q1UO2STiQ1UO2STjO2STkO2Q2{O4QS9QS:O4QSDQ2zQ1:QSEQ2|Q1:Q2SQ19p+02EO2STlO2QS8O4O4QSsQ2zQ1:Q2zQ1:QS|QS>QS?O4QS<Q2zQ1:QS=QTWQRKO4O4O4Q2lQ2zQ1:Q2zQ1:Q2zQ1:Q2zQ1:Q2{QLrQ2{O4QS3QS4O4QS1Q2zQ1:QS2Q2|Q1:Q2SQ19Q1Hp+02Hp+022O2STmO2STnO2QRWO4O4QSXQ2zQ1:Q2zQ1:QSYQTWQR}O4QR~Q2zQ1:QS0Q2|Q1:Q2SQ19Q1Ip+02Jp+02DO2SToO2STpO2QRPO4O4O4O4p+02MQB~p+02hO1p+02LQ2lf4Q2mQ1MO1O7Q2yQ2cp+02hp+02gp+02fp+02ep+02dp+02cp+02bp+02ap+02`QTVQTlQTnQTVQTpQTkQLqp+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02Rp+02Qf1OOp+02MQB~p+02hO1p+02LQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Kp+02Ip+02Hp+02Fp+02EQTjO6O3QCrO2O2pB012WO2pB012Xp+02NQCMQ1CQ1CQ1^Q1EQ3ZQ2yQS^p+02LQB~p+02gO1p+02KQ2lf3Q2mQ1MO1O7Q2yQ2cp+02gp+02fp+02ep+02dp+02cp+02bp+02ap+02`p+02_QSZQSWQS\QSZQS]QSVQLyp+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02Rp+02Qp+02Pp+02OOOp+02LQB~p+02gO1p+02KQ2lf0Q2mQ1MO1O7O3Q1^Q1EQ1Cf0QCqp+02Jp+02Hp+02Gp+02Ep+02DQSUO6O3QCrO2O2pB012Wf2Q9\Q1EQ3ZQSTQ2yQ2cp+02fp+02ep+02dp+02cp+02bp+02ap+02`p+02_p+02^QSFQSCQSIQSFQSKQSBQL~p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02Rp+02Qp+02Pp+02Op+02NOOp+02KQB~p+02fO1p+02JQ2lf2Q2mQ1MO1O7STqO3Q1^Q1EQ1Cf2QCqp+02Ip+02Gp+02Fp+02Dp+02CQSAO6O3STrQEHO2Q1eQ3ZQTqO2Q9\QTrQEHQ9fQ2HQ<Zp+020Q1\O2STsQ3NQMlQMmf0p+021Q1\Q1eQ1DQ1HQ1Hp+02Gp+02HO2p+02EO2STtO2Q1EQ1Dp+021QTtO3STueQTuQ;\QTiQ1UO2Q1PQ1\QTiO2Q;^Q1PQ1\QT^O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2PQ2<Q2>O4Q2?O7STvQ2CQ25O1QMrO8Q2GQ2JpB2122pB2123pB2124pB0125Q1DQNrQ1EQ1Df1Q1\O3QGVpB1000pB1000pB1125f0p+028fiO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3pB212vO4Q1EQ2HQ3NQTsO3Q5ZQ2HQ3NQ2HQ1EQ1Cf4Q3QQ1CQ1DQ1CQ2HQEIQEJQ1cp+022O2STwQ3UQ1CQ1DQ83Q83Q2HQ1Cf0Q83Q83p+02KQ7oQ1Hp+02IQ1OO2O1STxQ5=Q1BQ8up+02EO1Q8vO3STyO3Q7oQ1Hp+02IQ1RO2O1Q:NQ2dQTjO1O1STzO3ST{Q83QT{Q7oQTmO1ST|QEOO3ST}n0100000020101ST~Q7oQ1Hp+02HQ1cO2SU0O1SU1QEOO3Q7oQ1Hp+02HQ1KO2SU2O1SU3QEQQ2dp+022O1O1SU4O3Q1cO4Q3UQ1CQ1DQT~p+022O4n0100000020101Q83f1Q7oQ1Hp+02KQ1OO2O1Q5=Q1BQ8uQ1IQ2Np+02GQ1ZO2QESO2O1Q8vO3O3n200112G00012112f12gO3pB012>Q9fQ2HQEJQ1cp+021O2SU5Q2IQ1DQ1DQ1^Q1EQ2HQM~Q2IO3Q1Pf2f1O2SU6pB1000Q7RQ1EQ2HQN1Q2IO3pB1000SU7QU6Q1EQ2HQN3Q2IO3pB1000g03U_f1f0O2f0n2001000000120000000pB012IpB012JQ1DQ1DQU7pB112IpB112Jf0Q1cp+022Q1eQ1DQ1HQ1Hp+02Hp+02IO2p+02FO2SU8O2Q1EQ1Dp+022QU8O3SU9eSU:QU9Q;\QTbQ1UO2SU;Q1PQ1\QTbO2Q;^Q1PQ1\QTZO2pB1000pB1000SU<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QTvQ2CQ25O1QTvO8Q2GQ2JpB2122pB2123pB2124pB0125Q1DQNrQ1PQ1cf1O2pB1000pB1125f0p+029fjO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3pB212vO4Q1EQ2HQ2IQU5O3Q5ZQ2HQ2IQ2HQ1EQ1Cf5Q3QQ1CQ1DQ1CQ2HQEIf0Q3UQ1CQ1DQ83Q83Q83Q83Q83p+02LQ7oQ1Hp+02JQ1OO2O1SU=Q5=Q1BQ8up+02FO1Q8vO3O3Q7oQ1Hp+02JQ1RO2O1Q:NQ2dQTcO1O1SU>O3Q7oQTeO1SU?QEOO3SU@Q7oQ1Hp+02IQ1cO2O1QEOO3Q7oQ1Hp+02IQ1KO2O1QEQQ2dp+023O1O1SUAO3SUBQ1cO4Q3UQ1CQ1DQU@p+023O4n0100000020101Q83f1Q7oQ1Hp+02LQ1OO2O1Q5=Q1BQ8uQ1IQ2Np+02HQ1ZO2QESO2O1Q8vO3O3n200112G00012112f12gO3pB012>Q1aQ1CQ83fHQ7oQ1Ip+02IQ7rO2O1SUCQ5=Q1BQ8uQ1IQ2Np+02EQ1ZO2SUDQQrO2O1Q8vO3SUEO3Q1CQ1EQ1Cf0Q83QUBQU=Q5=Q1BQ8uQ1IQ2Np+02FQ1ZO2QQrO2O1Q8vO3SUFO3SUGO3i322m5pB0132Q1aQ1CQ83fVQ7oQ1IQToQOoO2SUHO1SUIQU4O3Q1CQ1EQ1CQ83f0Q7oQ1Ip+02JQ7rO2O1SUJQUFO3QUGO3pB012fQ1aQ1CQ83flQ7oQ1IQToQO3O2SUKO1SULQEOO3Q1CQ1EQ1CQ83Q83f0Q7oQ1IQTgQOoO2O1SUMQUAO3QUJQUFO3QUGO3pB012}Q1aQ1CQ83p+01IQT|QEOO3Q1CQ1EQ1CQ83Q83Q83f0Q7oQ1IQTgQO3O2O1SUNQEOO3QUMQUAO3QUJQUFO3QUGO3pB012iQ1aQ1CQ83p+01]Q7oQ1Ip+02IQ9YO2O1SUOQTzO3Q1CQ1EQ1CQ83Q83Q83Q83f0QU?QEOO3QUNQEOO3QUMQUAO3QUJQUFO3QUGO3pB012jQ1aQ1CQ83p+02KQUCQTyO3SUPQ1CQ1EQ1CQ83Q83Q83Q83Q83f0Q7oQ1Ip+02JQ9YO2O1QU>O3QU?QEOO3QUNQEOO3QUMQUAO3QUJQUFO3QUGO3pB012kQGmQ8@Q1CQ83Q83Q83Q83Q83QUPQUOQTzO3QT|QEOO3SUQQULQEOO3SURQUIQU4O3SUSQUCO2Q83Q83Q83QT}QU1QEOO3SUTQU3QU4O3SUUQTxO2QUEQUEQGmQ1:Q8@Q1CpB1000SUVQ83QUSO1Q83QUUO1QUCQTxQGmQ1CQ1:QUVpB1000SUWQ83Q83QUSQUUQ1eQ1CQUWpB1000Q83O2SUXQGmQ8@Q1CQ83QURQUIO2Q83QUTQU3O2QU4QU4QGmQ1:QUVQ83QURO1Q83QUTO1QUIQU3QGmQ1CQUWQ83Q83QURQUTQUXQGmQ8@Q1CQ83QUQQULO2Q83QT}QU1O2QEOQEOQGmQ1:QUVQ83QUQO1Q83QT}O1SUYQULQU1Q1eQUWQUYO2QGmQ1DQ1:QBxQBxQUKQU0QGoQU:QU9QU;QU<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5JQ1}Q1|O1Q5KQ1DQ5KQ1DQ@xf2Q2OQ1DO1O4f1Q5KQ1DQ2OQ1DO1f3Q76O4O4SUZQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5SQ5OQO1O4Q2?O7SU[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQO5Q5OQ5PQ1DQ5SQ2PO3O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQOjQ1EQ1Df3Q5XO3SU\Q1EQ1DQO9Q1Hf4Q1cO2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+02Pp+02Np+02Op+02Kp+02Qp+02Dp+02HO7SU]pB2126pB212BpB212CpB212DpB212EpB212MpB212=O8Q1EQ1:QULQU1O3eO8Q1eQ8@QEOO2O8O8QGmQ1DQ1:QBxQBxQUHQU2QGoQU:QU9QU;QU<Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ1DQ5JQ1}Q1|O1QUZQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QU[Q2CQ25O1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQPRQ5OQ5PQ1DQ5SQ5UO3O4Q2?O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQOjQU\Q1EQ1DQPSQ1Hf4Q1KO2O3pB1000pB1000pB1125pB112@pB112ApB112FpB112PQU]pB2126pB212BpB212CpB212DpB212EpB212MpB212=O8Q1EQ1:QUIQU3O3eO8Q1eQ8@QU4O2O8O8Q1eQ1:QTxO2O8Q1eQ8@QUEO2O8p+01]p+01\O6p+01Ip+01HO6flfkO6fVfUO6fHfGO6f4f3O6Q1EQ1Cf4Q83QUUQTxQUEO3O3eQTwf0O6pB212vQ<Zp+021Q1\O2f0O6pB212vQ1EQ1Cf2Q3QQ1CQ1DQ1CQ2HQEIQEJQ1cQ1HQ1Hp+02Fp+02GO2p+02DO2SU^O2Q3UQ1CQ1DQ83Q83Q2HQ1CQ<ZQU^Q1\O2Q83Q83p+02IQ7oQ1Hp+02GQ1OO2O1Q5=Q1BQ8up+02CO1Q8vO3O3Q7oQ1Hp+02GQ1RO2O1Q:NQ2dQSAO1O1O3SU_Q83QU_Q7oQ1Hp+02FQU^O2O1QEOO3n0100000020101SU`Q7oQ1Hp+02FQ1cO2O1QEOO3Q7oQ1Hp+02FQ1KO2O1QEQQ2dQU^O1O1O3Q1cO4Q3UQ1CQ1DQU`QU^O4n0100000020101Q83f1QTxQ5=Q1BQ8uQ1IQUDQESO2O1Q8vO3O3n200112G00012112f12gO3eQTref9O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q2`p+02fp+02ep+02dp+02cp+02_p+02^p+02[p+02Zp+02Yp+02Xp+02Wp+02Vp+02Up+02Tp+02Sp+02RQSFp+02Kp+02Jp+02Ip+02Gp+02Fp+02Dp+02CQSAQSTOJeO4OBpB212lOBi334EQm5pB2133pB2132pB212npB212opB212ppB212qpB212rpB212spB212tQ8;Q2dQR5O1O1QEbp,4CE__QR5Q1aQ1Dp+029Q1DQ1^Q1PQ1\Q1If0QQrO2SUaO2Q1VQUaQC:O2O2pB0120Q1eQ1DQ1HQ1Hp+02<p+02=O2p+02:O2SUbO2Q1EQ1Dp+01fQUbO3SUceQUcQ;\QRTQ1UO2Q1PQ1\QRTO2Q;^Q1PQ1\Q2bQRmQ1UO2O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1{Q1|O1Q1}Q1|O1Q20Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2BQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5QQ1DQ2>Q2:Q1DQG<O2O3SUdO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQUdQ2AQEhO4Q2?O7O7O8Q2GQ2JpB2122pB2123pB2124pB0125Q1DQ2LQ1^Q1PQ1\Q1If1QG<O2SUeO2Q1VQUeQC:O2O2pB1000pB1125f0p+02@p+020O2pB2126pB212BpB212CpB212DpB212EpB212MpB212=QR4p+01eO6O3O6OBpB212lpB212upB212vpB212uQ@MQGMQ1cQ1dO2p+025O2QN]p,4CE__Q1cp+025QQwQQvQQxQQyQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQN^QN_f0p+02<p+01lO2SUfpB2126pB212BpB212CpB212DpB212EpB212MpB212=QQwQQvQQxQQyQN\pB212MpB212=O5O6QQ]QEkp+025QQwQQvQQxQQyQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQElQEmQUfpB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6OBpB212lOBpB212lQ2Np+023Q1ZO2p+01_O6QQeQEnp,4CE__p+023Q1eQ1DQ1HQ1Hp+026p+027O2p+024O2SUgO2Q1EQ1Dp+01`QUgO3SUheQUhQ;\QLYQ1UO2Q1PQ1\QLYO2Q;^Q1PQ1\QK|O2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQElQEmf0p+02:p+01jO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212lQQXQEup,4CE__p+022Q1eQ1DQ1HQ1Hp+025p+026O2p+023O2SUiO2Q1EQ1Dp+01_QUiO3SUjeQUjQ;\QLdQ1UO2Q1PQ1\QLdO2Q;^Q1PQ1\QLPO2pB1000pB1000Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQEiQEjf0p+029p+01iO2pB2126pB212BpB212CpB212DpB212EpB212MpB212=O3O6OBpB212lpB212wpB212vpB212wOBi344EQm4pB2134pB212fpB212ni352BKpB2135pB212opB212ppB212qpB212rpB212spB212tOBpB212lpB212upB212vpB212upB212~pB212}pB212npB2135pB212opB212ppB212qpB212rpB212spB212tOBpB212lpB212upB212vpB212upB212{pB212{pB212vpB212{pB212vpB012{n0112>01020101f0O1pB212{pB212>OBpB212mpB212ipB212npB2135pB212opB212ppB212qpB212rpB212spB212tOBpB212lpB212upB212vpB212uOBpB212lQ1If}Q1HQ1\fgO2O2f0O6pB212vOBpB212lQ3fQ1>QF_O2g03V?SUkQF_Q1eQ1DQ1HQ1Hf{f|O2fyO2SUlO2Q1EQ1DfeQUlO3SUmeSUnQUmQ>TQ>WQ1wQ1xQ1yQ1zQ1sQ1tQ1uQ1vQ1DQ1DQ1DQ1DQ1DQ5=Q1|Q<hQNhO3Q1}Q1|O1Q<nQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q<rQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<tQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<uQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q<vQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1Dg03W^Q1DQ<sO2SUoQ2<Q5PQ1DQ2;Q2>O3SUpO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQUpQ2AQ<sO4Q2?O7O7O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FpB012PQ1DQ1DQ1DQ1DQ1DQ<zQ<|Q<}Q=0Q1^Q1Pg03XAQ1[O1SUqQ1HQ1\f4O2SUrO2Q1VQUrQ1[O2O2pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FpB112Pf0p+01Dp+01Bp+01Cp+01Aflf6ftfufwO9SUspB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6QFKQEkfeQUnQUmQ>TQ>WQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ<yQ=3QUspB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6OBpB212lQ1HfzQ=vO2f0O6pB212vQ3fQ1>QF>O2QUkQF>Q>BQ>AQ>CQ>FQ1wQ1xQ1yQ1zQ1sQ1tQ1uQ1vQ1DQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q5NQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5PQ1DQGZQ5RO3Q2AQ<sO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ5SQ5RO3Q2<Q2>O4Q2?O7Q2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQUoQ2<Q5PQ1DQ2>Q5TO3SUtO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQUtQ2AQ<sO4Q2?O7O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ASUuQ1DQ1DQ1DQ1VQ1HQG\f1O2Q1[O2Q1PQ1If3f2O2SUvf1O2Q1^Q1PQUqQ7=O2Q1VQ7=Q1[O2O2pB1000pB1000pB1125pB112@pB112ASUwf0p+01Bf~p+01AfrfsO5pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6QF1QEkQ=UQ>BQ>AQ>CQ>FQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5=Q1|Q5>QAzQ5IO2Q5=Q1|Q5>Q5?Q1DQAyQ5?Q1DQ<cQ<eO3SUxO3Q5IO2Q1{Q1|O1O3O3Q1}Q1|O1QJHQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q2@Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q90Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ5RQ2>O3Q2<Q7cO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q@}Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9HQ2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<QO0O4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQO0Q2AQ9GO4Q2?O7O7O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FSUyQ1DQ1DQ1DQ1DQ2KQ=1Q1PQUvf4O2QA3QB4Q1^Q1PQ1\QO_O2Q1VQO_Q1TO2O2pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FSUzf0p+01@p+01Ap+01Bf~fnfofsfufvO9pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6QF0QEkfyQ>BQ>AQ>CQ>FQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQAyQNtO3Q5IO2Q1{Q1|O1O3Q1}Q1|O1Q5KQ1DQ5KQ1DQJGf4Q2OQ1DO1O4f1Q5KQ1DQ5Lf4Q5MO4O4Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QHjQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ8~Q9DO3SU{Q2<Q2>O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QOZQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QHKQ2CQ25O1Q<wO8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FSU|Q1DQ1DQ1DQ1DQ2MQB2Q1PQHLf2O2QHMQ9LQ1^QHGQ1Vf5Q1TO2O2SU}pB1000pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112FSU~f0p+01Bp+01@f~p+01AfnfofsfufvO9pB2126pB212BpB212CpB212DpB212EpB212MpB212=O2O6OBpB212lpB212OpB212vpB212OpB212OpB212vpB012On0112>01020101f0O1pB212OpB212>OBi364EQm1pB2136pB212jpB212npB2135i373zhSpB2137i383zhLpB2138pB212opB212ppB212qpB212rpB212spB212tOBpB212lpB212upB212vpB212upB2135pB212vpB2135pB2135i394EQm0pB2139pB212kpB212npB212opB212ppB212qpB212rpB212spB212tQ8<QEbp,4CE__fPQ1eQ1DQ1HQ1HfSfTO2fQO2SV0O2Q1EQ1Df=QV0O3SV1eQV1Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQEiQEjf0fVfFO2pB2126pB212BpB212CpB212DpB212EpB212=O3O6OBpB212lpB212upB212vpB212uQ1HfOQ6{O2f0O6pB212vQ3fQ1>Q71O2QUkQ71Q75Q74Q1wQ1xQ1yQ1zQ1sQ1tQ1uQ1vQUuQUwf0fUfRfTfFfGO5pB2126pB212BpB212CpB212DpB212EpB212=O2O6Q6cQEkQ6]Q75Q74Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQUyQUzf0fSfTfUfRfBfCfGfIfJO9pB2126pB212BpB212CpB212DpB212EpB212=O2O6Q6bQEkfNQ75Q74Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQU|QU~f0fUfSfRfTfBfCfGfIfJO9pB2126pB212BpB212CpB212DpB212EpB212=O2O6OBpB212lQ1IQ6IQ5rO2f0O6pB212vQ5{Q5|Q1KO2g03X^Q5|Q1KQ6NQ6MQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1{Q1|O1Q1}Q1|O1Q2OQ1DO1Q21Q1DO1Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q5UO4Q2?O7Q2GQ2JpB2122pB2123pB2124Q1PQ1\Q1KO2f0pB2126pB212BpB212CpB212DpB212EpB212=O3O6Q5~QEkQ5|Q6NQ6MQ1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ6PQ2AQ<sO4Q2?O7SV2Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ5RQ6QO3Q2<Q2>O4Q2?O7SV3Q2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ2;Q2<Q6RO4Q2?O7Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ6RQ2AQ9GO4Q2?O7O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQ1VQ6SQ1[O2SV4Q95Q1^Q1PQ1\Q1IQ7lQ5rO2SV5O2Q1VQV5Q1TO2O2pB1000pB1000pB1125pB112@f0fQfSfCfGO4pB2126pB212BpB212CpB212DpB212EpB212=O2O6OBpB212lOBQ1IQ5gQ4|O2f0O6pB212vQ4>fEO6OBQ3rfDO6OBpB212lQ3fQ1>Q3qO2QUkQ3qQ1eQ1DQ1HQ1HfIfJO2fGO2SV6O2Q1EQ1Df3QV6O3SV7eSV8QV7Q1wQ1xQ1yQ1zQ1sQ1tQ1uQ1vQ1DQ1DQ1{Q1|O1Q1}Q1|O1Q6OQ21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26QV2Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26QV3Q2CQ25O1Q27Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQUoQ2<Q6PO4Q2?O7QV2O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@Q1DQ1DQV4Q95Q1^Q1PQUqQ7lO2Q1VQ7lQ1[O2O2pB1000pB1000pB1125pB112@f0fNfPf@fDO4pB2126pB212BpB212CpB212DpB212EpB212=O2O6Q3hQEnp,4CE__fHQV8QV7Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQAyQ9@O3Q5IO2Q1{Q1|O1O3Q1}Q1|O1QK3Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q2@Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQU{Q2<Q7cO4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q28Q23Q1DO1Q24Q25Q25Q26Q29Q1DQ5QQ1DQ2>Q6QO3Q2<Q8~O4Q2?O7Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9HQ2CQ25O1Q<wO8SV9O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FQ1DQ1DQ1DQ1DQ2MQ2MQ1PQHLf4O2Q1PQOif6O2QB4QU}pB1000SV:pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112Ff0fPfOfMfNf=f>fBfDfEO9pB2126pB212BpB212CpB212DpB212EpB212=O3O6Q3gQEkfJQV8QV7Q1sQ1tQ1uQ1vQ1wQ1xQ1yQ1zQ1DQ1DQ1DQ1DQ5=Q1|Q5>Q5?Q1DQAyQAzO3Q5IO2Q5=Q1|Q5>QUxQ5IO2Q1{Q1|O1O3O3Q1}Q1|O1QK3Q21Q1DO1Q22Q23Q1DO1Q24Q25Q25Q26Q9EQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q90Q2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q9FQ2CQ25O1Q22Q23Q1DO1Q24Q25Q25Q26Q92Q2CQ25O1QV9O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB012@pB012ApB012FQ1DQ1DQ1DQ1DQ2MQ=1Q1PQ5Yf4O2QB3QV:pB1000pB1000pB1000pB1000pB1125pB112@pB112ApB112Ff0fNfOfMfPf=f>fBfDfEO9pB2126pB212BpB212CpB212DpB212EpB212=O2O6OBpB212lOBpB212li3:3K31pB213:pB212hi3;3PWRpB213;i3<2S0pB013<i3=2HKpB013=i3>2N0pB013>i3?2B0pB013?i3@3P16pB013@i3A2PBpB013Ai3B2EPpB013Bi3C3PNEpB013Ci3D3P0PpB013Di3E2BPpB013Ei3F4ETOPpB013FpB012npB012ti3G2HEpB013Gi3H2HNpB013Hi3I3HP0pB013Ii3J6stridepB013Ji3K1kpB013KpB012Ji3L1BpB013Li3M1EpB013Mi3N1PpB013Ni3O2P0pB013OpB012Ii3P2fcpB013Pi3Q1FpB013Qi3R2nwpB013Ri3S3p0wpB013SpB012XpB012YpB012ZpB012[i3T3s11pB013Ti3U3s10pB013Ui3V2s9pB013Vi3W2s8pB013Wi3X2s7pB013Xi3Y2s6pB013Yi3Z2s5pB013Zi3[2s4pB013[i3\2s3pB013\i3]2s2pB013]pB012\i3^2gwpB013^i3_2s1pB013_i3`2s0pB013`pB012cpB012dpB012ei3a2tppB013ai3b2gppB013bi3c2sppB013ci3d2rapB013di3e<CEIL_RANGE__pB213eo").
Qed.


Definition renframe_off_mem (m : word -> option byte) (P0 off : Z) : word -> option byte :=
  if off =? 0 then m
  else write_to_mem (write_to_mem (write_to_mem m (wa (P0 - 3)) [b8 224]) (wa (P0 - 2)) (le2 (wz off)))
                    (wa (P0 + 16 * off - 4)) [b8 0].


Lemma renframe_off_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 gw a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw prev next : word) F fc m
    (P0 B stride n k off avail freed mword : Z),
  bv_unsigned p0w = P0 -> bv_unsigned nw = n ->
  mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at psegs m (P0 - 4) stride ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  B + 16 <= P0 -> 0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 -> P0 + 16 * off - B < 2^31 -> 16 <= P0 -> 0 <= k < 32 ->
  0 <= off -> 16 * off <= stride - 4 - n ->
  evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (P0 + 16 * off)) F fc
               (renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw a3 (Z_to_bv 64 stride) p0w (wz B) (Z_to_bv 64 off) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21dec) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until mword. intros HP HN MI MM WR PTOP SEPG BP B0 N0 NS SS PBS P16 HK OFF0 OFFS.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  
  step. step. if_cases KO; zify_cond KO; rewrite ?(unsigned_lit off) in KO by lia.
  - 
    subst off. unfold renframe_off_mem. rewrite Z.eqb_refl.
    replace (P0 + 16 * 0) with P0 by lia.
    replace p0w with (Z_to_bv 64 P0) by (rewrite <- HP; apply Z_to_bv_bv_unsigned).
    eapply renframe_tail_walk with (P0 := P0) (E := P0 + stride - 4); try eassumption; try lia.
    + apply unsigned_lit. lia.
    + eapply wr_at_sub; [exact WR | lia | lia].
  - 
    step.
    step. rewrite (unsigned_lit off), Z.shiftl_mul_pow2, (swrap32_small (off * 2 ^ 4)) by lia.
    step. rewrite HP.
    pose proof (wr_at_store_ok psegs m _ _ 1 1 WR ltac:(lia) ltac:(lia)) as SO1.
    replace (P0 - 4 + 1) with (bv_unsigned p0w + -3) in SO1 by lia.
    change (wa (bv_unsigned p0w + -3)) with (Z_to_bv 64 (bv_unsigned p0w + -3)) in SO1.
    step. rewrite le1_neg32. sdk.
    lazymatch goal with W : wr_at psegs ?mc (P0 - 4) _ |- _ =>
      pose proof (wr_at_store_ok psegs mc _ _ 2 2 W ltac:(lia) ltac:(lia)) as SO2;
      replace (P0 - 4 + 2) with (bv_unsigned p0w + -2) in SO2 by lia;
      change (wa (bv_unsigned p0w + -2)) with (Z_to_bv 64 (bv_unsigned p0w + -2)) in SO2 end.
    step. change (le2 (Z_to_bv 64 off)) with (le2 (wz off)). sdk.
    lazymatch goal with W : wr_at psegs ?mc (P0 - 4) _ |- _ =>
      pose proof (wr_at_store_ok psegs mc _ _ (16 * off) 1 W ltac:(lia) ltac:(lia)) as SO3;
      replace (P0 - 4 + 16 * off) with (P0 + off * 2 ^ 4 + -4) in SO3 by lia;
      change (wa (P0 + off * 2 ^ 4 + -4)) with (Z_to_bv 64 (P0 + off * 2 ^ 4 + -4)) in SO3 end.
    step. change (le1 (Z_to_bv 64 0)) with [b8 0]. sdk.
    step.
    replace (P0 + off * 2 ^ 4) with (P0 + 16 * off) by lia.
    unfold renframe_off_mem. replace (off =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      replace (write_to_mem (write_to_mem (write_to_mem m (wa (P0 - 3)) [b8 224]) (wa (P0 - 2)) (le2 (wz off))) (wa (P0 + 16 * off - 4)) [b8 0])
        with mc end.
    2:{ repeat match goal with E : ?mx = write_to_mem _ _ _ |- _ => rewrite E end.
        repeat (f_equal; try (unfold wa; f_equal; lia)). }
    eapply renframe_tail_walk with (P0 := P0) (E := P0 + stride - 4); try eassumption; try lia.
    eapply wr_at_sub; [exact WR | lia | lia].
Qed.

Lemma swrap32_add_2p64 d : -2^31 <= d < 2^31 -> bv_swrap 32 (18446744073709551616 + d) = d.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hd. unfold bv_swrap, bv_wrap.
  change (bv_modulus 32) with 4294967296. change (bv_half_modulus 32) with 2147483648.
  replace (18446744073709551616 + d + 2147483648) with ((d + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.


Lemma renframe_fold_walk : forall (ra sp gp tp t2 s0 s1 gw a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw prev next : word) F fc m
    (P0 B stride n k off0 avail freed mword T0 : Z),
  let slack := (stride - 4 - n) / 16 in
  let off := fold_off off0 slack in
  bv_unsigned p0w = P0 -> bv_unsigned nw = n -> T0 = stride - 4 - n ->
  mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at psegs m (P0 - 4) stride ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  B + 16 <= P0 -> 0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 ->
  (forall off', 0 <= off' -> 16 * off' + n + 4 <= stride -> P0 + 16 * off' - B < 2^31) -> 16 <= P0 -> 0 <= k < 32 ->
  0 <= off0 < 256 ->
  evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (P0 + 16 * off)) F fc
               (renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
      (MS (mkR ra sp gp tp (Z_to_bv 64 T0) (Z_to_bv 64 slack) t2 s0 s1
               gw (wz k) nw a3 (Z_to_bv 64 stride) p0w (wz B) (Z_to_bv 64 off0) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21db0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until T0. intros slack off HP HN HT0 MI MM WR PTOP SEPG BP B0 N0 NS SS PBS P16 HK OF.
  assert (SL : 0 <= slack <= stride) by (subst slack; Z.div_mod_to_equations; lia).
  pose proof (fold_off_le_slack off0 slack OF ltac:(lia)) as FO. fold off in FO.
  assert (S16 : 16 * slack <= stride - 4 - n) by (subst slack; Z.div_mod_to_equations; lia).
  
  step. if_cases K1; zify_cond K1; rewrite ?(unsigned_lit slack), ?(unsigned_lit off0) in K1 by lia.
  - 
    assert (EO : off = off0) by (subst off; rewrite fold_off_eq; replace (slack <? off0) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EO. eapply renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
  - 
    step. rewrite (unsigned_lit T0), HT0 by lia.
    replace ((stride - 4 - n) ≫ 5) with (slack ≫ 1) by (subst slack; rewrite <- (Z.shiftr_div_pow2 _ 4), Z.shiftr_shiftr by lia; reflexivity).
    pose proof (Z_shiftr_range slack 1 ltac:(lia) ltac:(lia)) as R1.
    
    step. rewrite (unsigned_lit (slack ≫ 1)), (unsigned_lit slack) by lia.
    set (m1 := Z.lor slack (slack ≫ 1)).
    pose proof (Z_lor_range slack (slack ≫ 1) ltac:(lia) R1) as RM1. fold m1 in RM1.
    
    step. rewrite (unsigned_lit m1) by lia. pose proof (Z_shiftr_range m1 2 RM1 ltac:(lia)) as R2.
    step. rewrite (unsigned_lit m1), (unsigned_lit (m1 ≫ 2)) by lia. rewrite (Z.lor_comm (m1 ≫ 2) m1).
    set (m2 := Z.lor m1 (m1 ≫ 2)). pose proof (Z_lor_range m1 (m1 ≫ 2) RM1 R2) as RM2. fold m2 in RM2.
    
    step. rewrite (unsigned_lit m2) by lia. pose proof (Z_shiftr_range m2 4 RM2 ltac:(lia)) as R3.
    step. rewrite (unsigned_lit m2), (unsigned_lit (m2 ≫ 4)) by lia. rewrite (Z.lor_comm (m2 ≫ 4) m2).
    set (m3 := Z.lor m2 (m2 ≫ 4)). pose proof (Z_lor_range m2 (m2 ≫ 4) RM2 R3) as RM3. fold m3 in RM3.
    assert (SM : m3 = smear slack) by reflexivity.
    
    step. rewrite (unsigned_lit off0), (unsigned_lit m3) by lia.
    set (x := Z.land off0 m3).
    assert (RX : 0 <= x <= off0) by (subst x; split; [apply Z.land_nonneg; lia | apply land_le_l; lia]).
    
    step. rewrite v_sltu_b2z, (unsigned_lit slack), (unsigned_lit x) by lia.
    
    step. rewrite (unsigned_lit slack) by lia.
    destruct (Z.ltb_spec slack x) as [LT|GE]; cbn [Z.b2z].
    + pose proof (fold_assert_ok off0 slack OF ltac:(lia) ltac:(rewrite <- SM; exact LT)) as FA. rewrite <- SM in FA. fold x in FA.
      step. step. rewrite (zb_lxor_ones slack) by lia. rewrite (unsigned_lit (18446744073709551615 - slack)) by lia.
      change 18446744073709551615 with (Z.ones 64) at 1. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
      rewrite (Z.mod_small (18446744073709551615 - slack)) by lia.
      step. rewrite (unsigned_lit (18446744073709551615 - slack)), (unsigned_lit x) by lia.
      replace (18446744073709551615 - slack + x) with (18446744073709551616 + (x - (slack + 1))) by lia.
      rewrite swrap32_add_2p64 by lia.
      
      step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit slack), ?(unsigned_lit (x - (slack + 1))) in K2 by lia; [|exfalso; lia].
      assert (EO : off = x - (slack + 1)).
      { subst off. rewrite fold_off_eq. replace (slack <? off0) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
        rewrite <- SM. fold x. replace (slack <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      rewrite EO. eapply renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
    + step. step. change (Z.land 0 _) with 0.
      step. rewrite (unsigned_lit x), Z.add_0_l, (swrap32_small x) by lia.
      step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit slack), ?(unsigned_lit x) in K2 by lia; [|exfalso; lia].
      assert (EO : off = x).
      { subst off. rewrite fold_off_eq. replace (slack <? off0) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
        rewrite <- SM. fold x. replace (slack <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      rewrite EO. eapply renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
Qed.

Lemma land_m4096 a : 0 <= a < 2^64 -> Z.land a 18446744073709547520 = a - a mod 4096.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha.
  replace (a - a mod 4096) with (Z.shiftl (Z.shiftr a 12) 12) by (rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia; change (2^12) with 4096; Z.div_mod_to_equations; lia).
  change 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, !Z.testbit_ones by lia.
  destruct (Z.lt_ge_cases i 12).
  - rewrite Z.shiftl_spec_low by lia. replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
    replace (i <? 12) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb negb]. rewrite !andb_false_r. reflexivity.
  - rewrite Z.shiftl_spec_high, Z.shiftr_spec by lia. replace (i - 12 + 12) with i by lia.
    replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
    replace (i <? 12) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.lt_ge_cases i 64).
    + replace (i <? 64) with true by (symmetry; apply Z.ltb_lt; lia). cbn. rewrite andb_true_r. reflexivity.
    + replace (Z.testbit a i) with false; [reflexivity|]. symmetry.
      destruct (Z.eq_dec a 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply (Z.lt_le_trans _ 64); [apply Z.log2_lt_pow2; lia|lia].
Qed.


Lemma renframe_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 gw nw prev next : word) F fc m
    (B stride n k ctr avail freed last_idx freeable sc maplen vb3 v16 : Z),
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  let P0 := B + 16 + stride * k in
  let slack := (stride - 4 - n) / 16 in
  let off0 := (if vb3 =? 0 then Z.land ctr 255 else Z.land (v16 + 1) 255) in
  let off := fold_off off0 slack in
  bv_unsigned nw = n ->
  stride = (if (last_idx =? 0) && negb (maplen =? 0) then maplen * 4096 - 16 else 16 * size_class sc) ->
  ((last_idx =? 0) && negb (maplen =? 0) = false -> sc < 48) ->
  mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at psegs m (P0 - 4) stride ->
  ov_read_bytes psegs m (wa (P0 - 3)) 1 = Some [b8 vb3] ->
  ov_read_bytes psegs m (wa (P0 - 2)) 2 = Some (le2 (wz v16)) ->
  ov_read_bytes psegs m (wa (P0 - 4)) 1 = Some [b8 0] ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 ->
  (forall off', 0 <= off' -> 16 * off' + n + 4 <= stride -> P0 + 16 * off' - B < 2^31) -> 0 <= k < 32 ->
  0 <= ctr < 2^32 -> 0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  0 <= vb3 < 256 -> 0 <= v16 < 65536 ->
  evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (P0 + 16 * off)) F fc
               (renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21d34) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until v16. intros mword P0 slack off0 off HN HS SC48 MI MM WR R3 R2 R4 PTOP SEPG B0 N0 NS SS PBS HK CT LI FB SC ML VB V16.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  assert (MWR : 0 <= mword < 2^64) by (subst mword; lia).
  assert (MW1 : Z.land mword 31 = last_idx).
  { change 31 with (Z.ones 5). rewrite Z.land_ones by lia. subst mword. change (2^5) with 32.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with (last_idx + (freeable + 2 * sc + 128 * maplen) * 32) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (MW5 : Z.land (Z.shiftr mword 5) 126 = 2 * sc) by (subst mword; apply mword_sc; lia).
  assert (MW12 : Z.land mword 18446744073709547520 = 4096 * maplen).
  { rewrite land_m4096 by lia. subst mword. Z.div_mod_to_equations. lia. }
  assert (MZ : Z.shiftr mword 12 = maplen).
  { rewrite Z.shiftr_div_pow2 by lia. subst mword. change (2^12) with 4096. Z.div_mod_to_equations. lia. }
  assert (L255 : Z.land (sxv ctr) 255 = Z.land ctr 255).
  { change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
    rewrite <- (mod_mod_pow2 (sxv ctr) 8 32), sxv_mod32, (mod_mod_pow2 ctr 8 32) by lia. reflexivity. }
  assert (OF0 : 0 <= off0 < 256).
  { subst off0. destruct (vb3 =? 0); (split; [apply Z.land_nonneg; lia|]);
      change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia. }
  assert (SK0 : 0 <= stride * k) by (apply Z.mul_nonneg_nonneg; lia).
  assert (ST16 : 16 <= stride /\ B + 16 <= P0).
  { split; [| subst P0; lia]. rewrite HS. destruct ((last_idx =? 0) && negb (maplen =? 0)) eqn:E.
    - apply andb_prop in E. destruct E as [_ E2]. destruct (Z.eqb_spec maplen 0); [discriminate|]. lia.
    - pose proof (size_class_range sc ltac:(specialize (SC48 eq_refl); lia)). lia. }
  destruct ST16 as [ST16 BP0].
  
  
  step. step. rewrite (wz_unsigned mword), MZ by lia.
  
  assert (JOIN : forall a5',
    evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (P0 + 16 * off)) F fc
               (renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) (Z_to_bv 64 stride) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21d74) fc None m (seg_rom psegs))).
  { intros a5'.
    pose proof (sxv_range ctr) as RC.
    assert (Eoff0 : off0 = (if vb3 =? 0 then Z.land ctr 255 else Z.land (v16 + 1) 255)) by reflexivity.
    assert (EP0 : P0 = B + 16 + stride * k) by reflexivity.
    assert (Eoff : off = fold_off off0 slack) by reflexivity.
    assert (Esl : slack = (stride - 4 - n) / 16) by reflexivity.
    clearbody off slack off0 P0 mword. clear MW1 MW5 MW12 MZ HS SC48.
    
    step. step. step. rewrite ?(wz_unsigned k), ?(wz_unsigned B), ?(unsigned_lit stride) by lia.
    
    replace (wa (P0 - 3)) with (Z_to_bv 64 (B + stride * k + 13)) in R3 by (unfold wa; f_equal; lia).
    lazymatch type of R2 with ?T => change T with (frozen T) in R2 end.
    lazymatch type of R4 with ?T => change T with (frozen T) in R4 end.
    step. rewrite ?zxb_b8 by lia. clear R3.
    
    step. rewrite HN. step. step. replace (B + stride * k + 16) with P0 by lia.
    set (p0w := Z_to_bv 64 P0). assert (HP0 : bv_unsigned p0w = P0) by (subst p0w; apply unsigned_lit; lia). clearbody p0w.
    replace (wa (P0 - 2)) with (Z_to_bv 64 (bv_unsigned p0w + -2)) in R2 by (unfold wa; f_equal; lia).
    replace (wa (P0 - 4)) with (Z_to_bv 64 (bv_unsigned p0w + -4)) in R4 by (unfold wa; f_equal; lia).
    
    step. if_cases KB; zify_cond KB; rewrite ?(wz_unsigned vb3), ?(unsigned_lit vb3) in KB by lia.
    - 
      clear R2. unfold frozen in R4. step. rewrite ?zxb_b8 by lia. clear R4.
      step. rewrite (unsigned_lit (stride + - n + -4)), Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
      replace ((stride + - n + -4) / 16) with ((stride - 4 - n) / 16) by (f_equal; lia).
      step. rewrite ?(wz_unsigned (sxv ctr)), ?L255 by lia.
      step. if_cases K4; zify_cond K4. 2:{ exfalso. rewrite ?(wz_unsigned 0), ?(unsigned_lit 0) in K4 by lia. lia. }
      replace (Z.land ctr 255) with off0 by (rewrite Eoff0, KB; reflexivity).
      rewrite Eoff, Esl. eapply renframe_fold_walk.
      all: lazymatch goal with
           | |- rw_cells _ _ _ [_; _; _; _; _; _] => exact MM
           | |- mem_inv _ _ => exact MI
           | |- wr_at _ _ _ _ => exact WR
           | |- _ => idtac end.
      all: first [lia | exact PBS].
    - 
      unfold frozen in R2.
      step. rewrite ?zx16_wz by lia. clear R2. step. rewrite (wz_unsigned v16) by lia.
      unfold frozen in R4. step. rewrite ?zxb_b8 by lia. clear R4.
      step. rewrite (unsigned_lit (stride + - n + -4)), Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
      replace ((stride + - n + -4) / 16) with ((stride - 4 - n) / 16) by (f_equal; lia).
      step. rewrite ?(unsigned_lit (v16 + 1)) by lia.
      step. if_cases K4; zify_cond K4. 2:{ exfalso. rewrite ?(wz_unsigned 0), ?(unsigned_lit 0) in K4 by lia. lia. }
      replace (Z.land (v16 + 1) 255) with off0 by (rewrite Eoff0; replace (vb3 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
      rewrite Eoff, Esl. eapply renframe_fold_walk.
      all: lazymatch goal with
           | |- rw_cells _ _ _ [_; _; _; _; _; _] => exact MM
           | |- mem_inv _ _ => exact MI
           | |- wr_at _ _ _ _ => exact WR
           | |- _ => idtac end.
      all: first [lia | exact PBS]. }
  
  assert (JOIN2 : forall a5', stride = 16 * size_class sc -> sc < 48 ->
    evt psegs (ren3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (P0 + 16 * off)) F fc
               (renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) (wz mword) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21d58) fc None m (seg_rom psegs))).
  { intros a5' HS16 SC'.
    lazymatch type of R2 with ?T => change T with (frozen T) in R2 end.
    lazymatch type of R3 with ?T => change T with (frozen T) in R3 end.
    lazymatch type of R4 with ?T => change T with (frozen T) in R4 end.
    pose proof (Z_shiftr_range mword 5 MWR ltac:(lia)) as R5.
    pose proof (size_class_range sc ltac:(lia)) as SZ.
    
    step. rewrite (wz_unsigned mword) by lia. step. step. rewrite (unsigned_lit (mword ≫ 5)), MW5 by lia.
    step. step. rewrite ?(unsigned_lit (2 * sc)) by lia.
    pose proof (rsize_classes_read m sc MI ltac:(lia)) as RS. unfold RSIZE_CLASSES in RS.
    
    step. rewrite ?zx16_wz by lia.
    step. rewrite (wz_unsigned (size_class sc)), Z.shiftl_mul_pow2 by lia.
    replace (size_class sc * 2 ^ 4) with stride by lia.
    apply JOIN. }
  
  step. if_cases KM; zify_cond KM; rewrite ?(unsigned_lit maplen) in KM by lia.
  - 
    apply JOIN2; [| apply SC48]; rewrite ?HS; replace (maplen =? 0) with true by (symmetry; apply Z.eqb_eq; lia); rewrite ?andb_false_r; cbn [negb andb]; try reflexivity.
    all: destruct (last_idx =? 0); reflexivity.
  - 
    step. rewrite (wz_unsigned mword), MW1 by lia.
    step. if_cases KL; zify_cond KL; rewrite ?(unsigned_lit last_idx) in KL by lia.
    + 
      apply JOIN2; [| apply SC48]; rewrite ?HS; replace (last_idx =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity.
    + 
      step. step. rewrite (wz_unsigned mword) by lia. rewrite MW12.
      step. replace (4096 * maplen + -16) with stride.
      2:{ rewrite HS. replace (last_idx =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
          replace (maplen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn. lia. }
      step. apply JOIN.
Qed.
End WithCeiling1.
End RF_enframe.

Module RMalloc_fp.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A.
Import ListNotations.
Local Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g ref_reserved).


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x28000 <= b) /\ (b + n <= 0x28000 \/ 0x5b000 <= b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.




Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.





Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.mul_nonneg_nonneg; lia. Qed.


Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.


Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H1. unfold wr32.
  rewrite (wr8_comm q (aadd p 3)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 2)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].
  
  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    - 
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.
  
  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }
  
  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.
  
  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    - 
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.




Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.


Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at psegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.


Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= alloc_ceiling
  /\ (G + 40 <= 0x10000 \/ 0x28000 <= G) /\ (G + 40 <= 0x28000 \/ 0x5b000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.


Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x28000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x28000 \/ 0x5b000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.


Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at psegs m1 (P0 - 4) stride
    /\ bytes_at psegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x28000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC |- *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (CB : B = r_base r + snd b) by (apply conc_region'; exact Hr).
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH (fst b) r Hr Hk) as [HWr HB].
  assert (WRs : wr_at psegs m1 (P0 - 4) stride) by (eapply wr_at_sub; [exact HWr| unfold P0; lia| unfold P0; lia]).
  destruct (HB (snd b + 16 + stride * idx - 4) 0 ltac:(lia) HDR0) as [Y4 _].
  assert (WR3 : wr_at psegs m1 (P0 - 3) 3) by (eapply wr_at_sub; [exact WRs|lia|lia]).
  destruct (rwr_at_bytes_exist m1 (P0 - 3) 3 WR3 ltac:(lia) ltac:(unfold P0; lia)) as (bs & Lbs & Ybs).
  destruct bs as [|x3 [|x2 [|x1 [|? ?]]]]; try discriminate. clear Lbs.
  exists x3, x2, x1.
  assert (NG : forall d, 1 <= d <= 3 -> ~ grp_hdr_cov st (fst b) (snd b + 16 + stride * idx - d)).
  { intros d Hd (b' & gh & Hb' & Hf & Hc).
    pose proof MR as (WF' & _). destruct WF' as (_ & _ & _ & _ & WG). destruct (WG b' gh Hb') as (r' & _ & _ & _ & _ & AL').
    clear - Hd Hc AL' B16 SMOD IDX S16.
    destruct (Z.mod_divide stride 16 ltac:(lia)) as [D _]. destruct (D SMOD) as [q Hq].
    assert (E : stride * idx = 16 * (q * idx)) by (rewrite Hq; ring).
    set (w := q * idx) in E. clearbody w. Z.div_mod_to_equations. lia. }
  pose proof Ybs as (_ & _ & YB).
  assert (Y3 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 3)) [x3]).
  { split; [lia|]. split; [change (Z.of_nat (length [x3])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 0%nat ltac:(cbn; lia)) as YB0. cbn [nth_error Z.of_nat] in YB0 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 3) + 0) with (P0 - 3 + 0) by (unfold P0; lia). exact YB0. }
  assert (Y2 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 2)) [x2]).
  { split; [lia|]. split; [change (Z.of_nat (length [x2])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 1%nat ltac:(cbn; lia)) as YB1. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB1 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 2) + 0) with (P0 - 3 + 1) by (unfold P0; lia). exact YB1. }
  assert (Y1 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 1)) [x1]).
  { split; [lia|]. split; [change (Z.of_nat (length [x1])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 2%nat ltac:(cbn; lia)) as YB2. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB2 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 1) + 0) with (P0 - 3 + 2) by (unfold P0; lia). exact YB2. }
  split; [exact WRs|].
  split.
  { rewrite !b8_of_byte. change [b8 0; x3; x2; x1] with ([b8 0] ++ ([x3] ++ ([x2] ++ [x1]))).
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y4); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y3); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y2); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat].
    eapply (bytes_at_at _ _ _ _ _ Y1); unfold P0; lia. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x3 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -3) with (snd b + 16 + stride * idx - 3) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y3| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x2 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2) with (snd b + 16 + stride * idx - 2) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y2| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x1 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2 + 1) with (snd b + 16 + stride * idx - 1) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y1| lia]. }
  split; [exact CB|]. split; [exact R4|]. split; [unfold P0; lia|]. split; [exact RC| apply RI1; unfold P0 in *; lia].
Qed.
End SLOT.


Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.



Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof. ltac2:(KReplay.run1 (kr_t_RF_malloc_small ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001Vp,4CE__O1g03YGg03ZkS10p,2stp,2LBp,2MFO4g03\Pg03^6S11p,2stO1O1f0p,2scp,1gp,3ACTO3g00?^S12Q12g00=kS13g00?@S14p,2scO2S15g00>dS16p,2scg009PS17g0047S18Q18Q18Q18g005mS19g004\S1:O1O1S1;O1S1<O1O1O1S1=O2O2S1>Q12g007RS1?g0074S1@g03_MS1Ag03`jS1Bp,2stp,1gO2S1CO1p,2scO3S1Dg03<IS1EQ1?g03bHS1Fg03c^S1GQ1CO1S1Hg00O5S1Ig03e5S1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg031FS1MQ1JQ1JQ1Mg03fKS1NQ1NQ12g03geS1Op,3st2p,1gf1f0p,1kp,1nO6S1PQ12Q1@Q12Q13g008VS1Qg0093S1RQ1RQ1Rg03iES1Sf1O1g03=CS1Tg03j]S1UQ1@f2O3O2Q17Q18Q18Q18Q18Q1:O1O1S1VO1S1WO1S1XO1S1YO2g03>^S1Zg03k;S1[p,2mrO1p,1kO2S1\O2S1]Q17Q1VO1S1^O2f0O2Q16f0Q1QQ1RQ1]Q1[p,2mrO1O2Q1^O2O2O2g03lWp,2stf1O2S1_pB1000i201apB1120S1`Q12Q16p,1kQ17Q18Q1XO1S1aO1S1bO2S1cQ12Q1?Q1FQ1Gp,2mrO1g00hRS1dQ1Jf1O2S1eO3Q1?g006RS1fQ1NO1g03n<S1gQ1UQ1Ng03nPS1hQ1Ug03ndS1ig03o=S1jQ1NO4S1kg03o[S1lQ1UQ1iQ1jQ1NO4S1mg03=`S1nQ1UQ1@f1O3g0404S1op,2stO1O6Q1dQ1Nf0O2S1pO3S1qO2O2O2O2i211rpB0121O2i221bpB0122O2S1rf0Q1>Q1LQ12Q1DQ1KQ1rf0Q1DQ1KQ1Gp,2mrO1Q1Fg00C6S1sQ1Ff0O2Q1?Q1FQ1Gp,2mrO1f0O3S1tQ1fQ1JQ1tQ1EQ1?Q1Ff1Q1IQ1JO1O3O1Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1Ff4Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2i235MEMnnpB1123i244HmempB1124f1Q1JQ1?Q1FQ1Gp,2mrO1Q1dQ1Jf0O2O3Q1EQ1?Q1FQ1eQ1IQ1JO1O3O1g041OQ10p,2stp,2LBp,2MFO4g0432Q11p,2stO1O1f0p,1gf3f2O3Q1Cg044WS1uQ12g045oS1vp,2stp,1gO2S1wQ12Q12Q13Q14g047OS1xf0O1O2Q16Q1xf0O1g00>GS1yQ17Q18Q1:O1O1S1zQ1bO2S1{O2O2S1|Q12Q12Q13Q14g048hS1}f0O1O2Q16Q1}f0O1Q1{O2O2S1~Q12Q12Q13Q14g04:AS20f0O1O2Q13Q20f0O1Q17Q19Q19Q19Q19Q1:O1O1S21O1S22O1S23O1S24O2O2Q12Q1?Q1@g04;]S25f0O1Q17Q1:O1O3Q12g02AeS26Q12Q12Q13Q14Q1Af0O1O2Q16Q1Af0O1Q1=O2S27O2S28Q12Q13Q14g04=9S29f0O1O2S2:Q16Q29f0O1Q1yQ1zQ17Q19Q19Q1VO1S2;O1S2<O1S2=O2S2>O2O2O2Q12Q1?Q1@Q1Af0O1Q17Q19Q23O1O1S2?O3Q12Q1?Q1@Q20f0O1Q14O3Q16Q14Q29f0O1O2O2O2S2@O2Q12Q2:Q12Q1MQ1@Q1@Q12Q1?Q1fg04>SS2AO1Q1gQ1JQ2AQ1hQ1Jg04?kQ1UQ1iQ1@g04@IS2BO4S2Cg04@bQ1UQ1iQ1jQ1@Q2Bg04ACO6S2DQ2AO4S2EQ1lQ1JQ2CQ2DQ2AO4S2Ff5g04AaS2Gp,2stO1O6Q1dQ2Ag04C;S2HQ1dQ1Jp,1gO2S2If0O2O2S2JO3S2KQ12Q12Q13Q14f0O2S2LQ13f0Q20f1O1O2O2Q1@Q2LQ1?g00QNS2Mg04DSS2NQ1xf3O1f1O2g00QnS2OO3S2PQ13f2f3O2S2QpB1000pB1000i251ipB1125O2O2i262aipB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f5O3Q1op,2stO1O6Q1pO3S2RQ12Q1?g04E4S2Sg04FMS2Tf0O1g04GeS2UO3S2VQ12Q13Q14Q1TQ1UQ1@f5O3S2WO2S2XQ12Q1?Q1@g00B3S2YQ2WQ1YO2Q14O3S2ZQ13g04I>S2[f1Q1RQ20f1O1Q17Q1:O1O2S2\O2g04JbS2]g04L?S2^f0O1O1S2_O2O2O2O2O2pB0121O2Q12Q13g04MVS2`Q1[f0O1O2Q12Q1?Q1@Q2YQ1[f0O1Q2`O2Q14O3Q12Q27Q16Q1[f1O1Q1yQ1zQ24O2S2aO2pB1000Q12Q27Q1@Q2LQ2PQ13Q1ZQ2`g04NlS2bQ1Af4O1O1O2Q1[f4O1O2pB1000pB1000pB1125pB1000Q27Q16Q1ZQ1[f1O1Q2\O2Q1yQ1zQ17Q18Q18Q19Q18Q1:O1O1S2cO1S2dO1S2eO1S2fO2S2gO2pB1000O2O2O2O2O2O2O2O2O2O2O2O2O2i272mrpB2127Q12Q1wQ12Q12Q13Q14Q1xp,2mrO1O2S2hQ16Q1xp,2mrO1Q1{O2O2S2iQ12Q12Q13Q14Q1}p,2mrO1O2Q16Q1}p,2mrO1Q1{O2O2S2jQ12Q12Q13Q14Q20p,2mrO1O2S2kQ13Q20p,2mrO1Q24O2S2lO2S2mQ12Q1?Q1@Q25p,2mrO1Q17Q1:O1O3S2nQ12Q26Q12Q12Q13Q14Q1Ap,2mrO1O2Q16Q1Ap,2mrO1Q1=O2S2oO2S2pQ12Q13Q14Q29p,2mrO1O2S2qQ16Q29p,2mrO1Q2>O2O2S2rO2S2sQ12Q1?Q1@Q1Ap,2mrO1Q2?O3S2tQ12Q1?Q1@Q20p,2mrO1Q14O3Q16Q14Q29p,2mrO1O2O2S2uO2S2vO2S2wQ12Q2qQ12Q1MQ1@Q1@Q12Q2KQ12Q12Q2LQ13f0Q20p,2mrO1O2O2Q1@Q2LQ1?Q2MQ2NQ1xp,2mrO1f1O2Q2OO3S2xQ2QpB1000pB1000pB1125O2S2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q2RQ12Q2VQ12Q2XQ12Q2ZQ13Q2[p,2mrQ1RQ20p,2mrO1Q17Q1:O1O2S2zO2S2{Q2_O2S2|O2O2O2O2pB0121O2Q12Q13Q2`Q1[p,2mrO1O2S2}Q12Q1?Q1@Q2YQ1[p,2mrO1Q2`O2Q14O3S2~Q12Q2oQ16Q1[p,2mrO1Q2aO2S30pB1000S31Q12Q2oQ1@Q2LQ2xQ13Q1ZQ2`Q2bQ1Ap,2mrO1O1S32O2Q1[p,2mrO1O2pB1000pB1000pB1125pB1000S33Q2oQ16Q1ZQ1[p,2mrO1Q2zO2S34Q2gO2S35pB1000S36O2S37O2S38O2S39O2S3:O2O2O2O2O2O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf7O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q1wQ12Q2iQ12Q2jQ12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2Ff8Q2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f8O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f8O3S3;O2Q12Q1?Q1@Q2YQ3;Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2O2O2O2Q12Q2iQ12Q2jQ12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2Ff9Q2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f9O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f9O3S3<O2Q12Q1?Q1@Q2YQ3<Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf;O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2iQ12Q2jQ12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2Ff<Q2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f<O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f<O3S3=O2Q12Q1?Q1@Q2YQ3=Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2O2O2Q12Q2jQ12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2Ff=Q2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f=O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f=O3S3>O2Q12Q1?Q1@Q2YQ3>Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf?O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2jQ12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2Ff@Q2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f@O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f@O3S3?O2Q12Q1?Q1@Q2YQ3?Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2O2Q12Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfAQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fAO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fAO3S3@O2Q12Q1?Q1@Q2YQ3@Q1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfCO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2mQ12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfDQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fDO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fDO3S3AO2Q12Q1?Q1@Q2YQ3AQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2O2Q12Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfEQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fEO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fEO3S3BO2Q12Q1?Q1@Q2YQ3BQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfGO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2nQ12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfHQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fHO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fHO3S3CO2Q12Q1?Q1@Q2YQ3CQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2O2Q12Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfIQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fIO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fIO3S3DO2Q12Q1?Q1@Q2YQ3DQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfKO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2wQ12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfLQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fLO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fLO3S3EO2Q12Q1?Q1@Q2YQ3EQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2O2Q12Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfMQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fMO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fMO3S3FO2Q12Q1?Q1@Q2YQ3FQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfOO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2qQ12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfPQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fPO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fPO3S3GO2Q12Q1?Q1@Q2YQ3GQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2O2Q12Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfQQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fQO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fQO3S3HO2Q12Q1?Q1@Q2YQ3HQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfSO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfSQ2Gp,2stO1O6Q2JO3Q2yO2pB0126O2Q1MQ1@Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfTQ2Gp,2stO1O6Q2JO3Q2yO2pB0126Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fUO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fUO3S3IO2Q12Q1?Q1@Q2YQ3IQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfWO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1@Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfVQ2Gp,2stO1O6Q2JO3Q2yO2Q12Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfWQ2Gp,2stO1O6Q1dQ2AQ2HQ2If1O2O2O3Q12Q12Q13Q14f1O2S3JQ13f1Q20p,2mrO1O2O2Q1@Q2LQ2xQ13f2f4O2pB1000pB1000pB1125O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fYO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fYO3S3KO2Q12Q1?Q1@Q2YQ3KQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf[O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1?Q1fQ2AO1Q1gQ1JQ2AQ2EQ2FfYQ2Gp,2stO1O6Q1dQ2AQ2HQ2If3O2O2O3Q12Q12Q13Q14f4O2S3LQ13f4Q20p,2mrO1O2O2Q1@Q2LQ2xQ13f2f7O2pB1000pB1000pB1125O2Q12Q12Q13Q14f5O2S3MQ13f5Q20p,2mrO1O2O2Q1@Q2LQ2xQ13f2f8O2pB1000pB1000pB1125Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f]O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f]O3S3NO2Q12Q1?Q1@Q2YQ3NQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf_O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q12Q13Q14f7O2S3OQ13f7Q20p,2mrO1O2O2Q1@Q2LQ2xQ13f2f;O2pB1000pB1000pB1125Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@f`O3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@f`O3S3PO2Q12Q1?Q1@Q2YQ3PQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:O2Q12Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@faO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@faO3S3QO2Q12Q1?Q1@Q2YQ3QQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfcO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fcO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fcO3S3RO2Q12Q1?Q1@Q2YQ3RQ1YO2Q14O3Q2|O2O2O2O2pB0121O2Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fdO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@fdO3S3SO2Q12Q1?Q1@Q2YQ3SQ1YO2Q14O3Q2|O2O2O2O2pB0121Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfgO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@ffO3Q1op,2stO1O6Q1pO3Q12Q2VQ12Q13Q14Q1TQ1UQ1@ffO3S3TO2Q12Q1?Q1@Q2YQ3TQ1YO2Q14O3Q2|O2O2O2O2Q12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fgO3Q1op,2stO1O6Q1dQ1Nf1O2S3UO3Q12Q1?Q2SQ2Tf1O1Q2UO3S3VQ12Q13Q14Q1TQ1UQ1@fgO3S3WO2Q12Q1?Q1@Q2YQ3WQ1YO2Q14O3Q13Q2{Q2]Q2^f1O1O1S3XO2O2O2O2Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfkO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@fiO3Q1op,2stO1O6Q1dQ1Nf3O2O3Q12Q1?Q2SQ2Tf4O1Q2UO3Q12Q13Q14Q1TQ1UQ1@fjO3S3YO2Q12Q1?Q1@Q2YQ3YQ1YO2Q14O3Q13Q2{Q2]Q2^f4O1O1O2O2O2O2Q12Q1?Q2SQ2Tf5O1Q2UO3Q12Q13Q14Q1TQ1UQ1@fkO3S3ZO2Q12Q1?Q1@Q2YQ3ZQ1YO2Q14O3Q13Q2{Q2]Q2^f5O1O1O2O2O2Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfoO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1?Q2SQ2Tf7O1Q2UO3Q12Q13Q14Q1TQ1UQ1@fnO3S3[O2Q12Q1?Q1@Q2YQ3[Q1YO2Q14O3Q13Q2{Q2]Q2^f8O1O1O2O2O2Q12Q13Q14Q1TQ1UQ1@foO3S3\O2Q12Q1?Q1@Q2YQ3\Q1YO2Q14O3Q13Q2{Q2]Q2^f9O1O1O2O2Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfsO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q13Q14Q1TQ1UQ1@fqO3O2Q12Q1?Q1@Q2YQ1TQ1UQ1@frO3Q1YO2Q14O3Q13Q2{Q2]Q2^f<O1O1O2O2Q12Q1?Q1@Q2YQ1TQ1UQ1@fsO3Q1YO2Q14O3Q13Q2{Q2]Q2^f=O1O1O2Q3:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1JfwO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2pB1000f0Q1?Q1@Q2YQ1TQ1UQ1@fuO3Q1YO2Q14O3Q13Q2{Q2]Q2^f@O1O1O2Q3:Q12Q2}Q39Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jf{O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2}Q39Q12Q2~Q38Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01@O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q2~Q38Q12Q31Q37Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01DO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q31Q37Q12Q33Q36Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01HO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q33Q36g04PHp,4CE__Q1xp,2mrO1p,1kp,2K0p,3LBKO5Q1?Q2MQ2NQ1xp,2mrO1p,1kO2Q2OO3S3]fZp,1kp,2K0f0O3Q13p,1kfcO2g04QmS3^Q1TQ1UQ1@p+01KO3Q1YfHO3Q13Q14Q1YO2S3_Q13Q14Q2YQ1TQ1UQ1@p+01LO3S3`Q1YO2O2pB1000g00CPS3aQ1zQ1bO2S3bQ16Q14Q1zO2S3cQ13Q14Q1bO2Q16Q14Q1{O2pB1000S3dpB1000S3eQ13Q14Q1zO2S3fg00D8S3gg00DTS3hQ1zQ1bf1O3pB0000i282HapB0128S3iQ3fQ3gQ13Q14Q1{O2S3jpB1000pB1128S3kQ3^Q1[p,2mrO1Q1YO2S3lQ13Q14Q1[p,2mrO1O2Q3_Q13Q14Q2YQ1[p,2mrO1Q1YO2S3mO2S3npB1000pB1000S3oQ3aQ1zp,1kO2S3pQ3cQ13Q14p,1kO2S3qQ16Q14Q1yQ1zp,1kO2S3rO2S3spB1000S3tpB1000S3uQ3fQ3gQ3hQ1zp,1kf1O3pB0000pB0128S3vQ3fQ3gQ13Q14Q3rO2S3wpB1000pB1128S3xf1Q1sg03?bS3yg04R^Q14Q1zO2O2Q3ceS3zO1S3{Q3tf5Q3zO1S3|Q3dp-0p-0Q1@Q1@Q1@Q1@g01>JS3}g00EXS3~g01>jS40g01?VS41Q1@g01AIS42Q1@g01B2S43Q43Q43Q43g01BQS44O1O1S45O1S46O1S47O2S48Q41Q1@Q42Q1@Q45O2S49Q41Q1@Q42Q1@Q43Q44O1O2S4:Q42Q1@Q44O2S4;O3O3O3g01C0S4<O2g00E8S4=Q3~O1O3g00FDS4>Q3~O1g01C\S4?Q1@Q4?Q1@g00U8S4@Q1@O1f4Q4?Q1@Q4?Q1@g00FdS4AQ1@f4O2S4Bf2Q4@Q1@O1O4S4Cf4Q4@Q1@O1O4O4f1Q4?Q1@Q4?Q1@Q4@Q1@O1f4Q4AQ1@f3O2S4DO4f4Q4@Q1@O1O4S4EO4g00GBS4FQ1@O1g00G`S4Gg00HDS4HQ1@O1g00HoS4Ig00INS4JQ4Jg00InS4Kg00K2S4LQ4HQ1@O1Q4IQ4JQ4JQ4Kg00KVS4MQ1@g00MKS4NQ1@Q1:O2S4Og00LdS4PQ4NQ1@Q19Q1;O1O2S4QO4g00MnS4RO7S4SQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@g00LAS4TQ1@Q1YO2S4UQ4PQ4NQ1@Q18Q2;O1O2O4Q4RO7S4VQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4Kg00JNS4WQ4HQ1@O1Q4IQ4JQ4JQ4Kg02SeS4XQ4HQ1@O1Q4IQ4JQ4JQ4Kf6O6S4YQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4QQ4PQ4NQ1@Q2dO2S4ZO4Q4RO7O7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4XQ4HQ1@O1Q4IQ4JQ4JQ4Kf7O6S4[Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4ZQ4PQ4TQ1@Q24O2S4\O4Q4RO7O7Q1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4Og00NNS4]Q4TQ1@Q1bO2O4Q4RO7S4^O8O8O8O8g00P:Q4HQ1@O1Q4KO2S4_g00P\f0f2Q1sQ2MQ2OO2Q1?Q2Mg00RNf0f2O2Q2OO3dg00S:Q1@Q14f1O3O4S4`i294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<i2=4__x2pB012=i2>4__x3pB012>i2?4__x4pB012?i2@4__p1pB012@i2A4__p2pB012Ap-0p-0Q1@Q1@Q1@Q1@Q13f0f2O2S4aQ13Q1Yf4O2S4bQ12f6Q13f4f3O2O2S4cQ12f8Q13f4Q24O2O2Q16f4Q1bO2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112Af0Q2kQ13Q14fmO2Q1[p,2mrO1fmQ20p,2mrO1p,1kf9fHfep+01AO:i2B7__arithpB212Bi2C7__sat53pB212Ci2D7__sat50pB212Di2E7__sat49pB212EpB212Di2F7__sat51pB212Fi2G7__sat52pB212GpB212Ci2H7__sat54pB212HQ1cg01lhS4dQ3sQ13Q3rQ1xp,2mrO1O2S4eQ3aQ1zp,1kQ3^Q3`Q1YfIO3S4fQ3_Q13Q14Q2YQ1TQ1UQ1@p+01MO3S4gQ1YO2O2pB1000S4hQ3bQ3eQ3iQ3kQ3lQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3dQ4=Q3~O1Q4>Q3~O1Q4@Q1@O1Q4FQ1@O1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4TQ1@Q14O2S4iQ4]Q4TQ1@Q1zO2S4jO4Q4RO7Q4_Q4`pB2129pB212:pB212;Q3cf0pB212BpB212CpB212DpB212EpB212DpB212FpB212GpB212CpB212HQ4fQ4hQ3bQ3eQ3iQ3kQ3lQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3dQ1@Q4=Q3~O1Q4>Q3~O1Q4AQ1@f1O2S4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ4OO4Q4RO7S4lQ1IQ4JO1Q4lO8Q4_Q4`pB2129pB212:pB212;pB012<S4mQ1@Q2LQ3JpB1000pB112<S4nf0p,1kp,2K0O2pB212BS4opB212CpB212DpB212EpB212DpB212FpB212GpB212CpB212HO4g04S?p,4CE__Q1xp,2mrO1p,2AVO3Q1MQ1@Q1@Q12Q2LQ12Q1?Q1@g00SYQ1xp,2mrO1g03XAQ1xp,2mrO1O1O2S4pQ1yQ1zf0O2S4qO3Q13Q4qQ1xp,2mrO1O2O2O2S4ri2I1kpB012IS4sO2Q1MQ1@Q4sQ4ef0Q1@Q4rQ12Q3JQ12Q1?Q1@Q4pQ1yQ1zf1O2S4tO3Q13Q4tQ1xp,2mrO1O2O2Q4ef0Q13Q14f3O2S4uQ12Q1?Q1@Q4pQ1yQ1zf4O2S4vO3Q13Q4vQ1xp,2mrO1O2O2Q12Q1?Q1@Q4pQ1yQ1zf5O2S4wO3Q13Q4wQ1xp,2mrO1O2Q4ef0Q1?Q1@Q4pQ1yQ1zf7O2O3Q13Q1yQ1zf8O2Q1xp,2mrO1O2g01EgS4xQ1@Q4pQ1@Q1?Q1@f0Q1yQ1zf:O2S4yO3i2J1zpB012Jf1Q3rp,3LBKO6Q1?Q1@Q3rQ1yQ1zf9O2O3g00AUS4zQ1@Q4yQ1@Q13f0Q1xp,2mrO1O2pB012Jf1Q3rf0O6i2K2E'pB212Ki2L3LE'pB012LpB012Kf1f0O2n2001000000121000000i2M1HpB012Mi2N2_HpB012Nf1f0O2n2001000000121000000pB012Mi2O2k'pB012Of1f0O2i2P1xn200100000012112P000i2Q1epB212QO4Q12Q3sQ4eO2Q3^Q4gQ1YfJO3Q3_Q13Q14Q2YQ1TQ1UQ1@p+01NO3Q1YO2O2pB1000Q3bQ3eQ3iQ3kQ3pQ3uQ3vQ3xQ3lQ3of2Q3zO1S4{Q3tQ3|Q3dp-0Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q42Q1@Q46O2S4|Q41Q1@Q49Q4;O3S4}O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4?Q1@Q4Df4Q4@Q1@O1O4f4Q4?Q1@Q4?Q1@Q4Bf4Q4@Q1@O1O4S4~f4Q4@Q1@O1O4S50O4f1Q4AQ1@f2O2S51O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4VQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4Og01D:S52Q4NQ1@Q1WO2S53O4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4YQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q53Q4]Q4TQ1@Q1=O2S54O4Q4RO7S55O7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ4NQ1@Q19Q1:O1O2S56O4Q4RO7S57Q1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4]Q54O4Q4RO7S58O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q13Q1Yf3O2S59Q1?Q1@f1f3O3Q12f6Q16f4Q1=O2S5:O2Q3LQ5:pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q15Q1[p,2mrO1p,2scp,1kQ1Ap,2mrO1fJp+01[p+01_p,2K0O9pB212BpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HQ2of:f0O1Q30Q26Q2sQ2vQ1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01RO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2fsQ2sQ12Q2pQ2rQ1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01TO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2S5;f0Q2pQ2rg04TeQ10p,2stp,2LBp,2MFp,1gp+01Up,1kp+01Tp,2K0g04VMS5<Q3]Q1?Q2MQ2NQ1}Q1BQ11p,2stO1p,1gO2S5=O1p,1kO2Q2OO3f;O3O:Q5=Q1uQ1QQ2[f0p,1kO2g04VgS5>O2Q1@Q1QQ1RQ2[f1p,1kO2Q1[f1O1O2Q5>O2Q1@Q12g00kVS5?Q1UQ1@O2S5@Q2AQ1?Q1fQ2AO1Q1gQ5@Q2AQ2EQ2Ff1Q2GQ11p,2stO1O1O6Q1dQ2Af0O2S5AO3S5BQ1?Q1UQ1nQ1UQ1@f2O3S5CQ1nQ1UQ1@p+01[O3S5DO3S5EQ26Q13Q1RQ1TQ1UQ1@f3O3S5FQ17Q2;O1O2S5Gf5O2Q13f4Q5FO2O2pB1000pB1000i2R2ghpB112Ri2S2b'pB112Sg04X;S5Hg04YZQ5Hf0p,2LBO3S5IQ1?Q1UQ1nQ1UQ1@g04Z1f1O1O3S5JQ1nQ1UQ1@p+01ZO3S5KO3Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@p+01\O3S5LQ1oQ11p,2stO1O1S5MO6Q1pO3Q26Q13Q1Rg04[SS5Nf3O1g04]5f3O1O2S5OQ1RQ1Sf0O1f5O2O2Q13Q1RQ1Sf0O1f4O2Q5Nf3O1O2O2O2pB0121O2pB1000pB1000i2T3blkpB112TO2i2U2hipB212Ui2V2lopB212VpB2127Q12Q5@Q2AQ5BQ1?Q1UQ5CQ1nQ1UQ1@p+01YO3O3Q26Q13Q5GQ1QQ2[Q5=p,1kO2S5PQ5>O2S5QO2Q13Q1QQ1RQ5PQ1[Q5=O1O2Q5>O2S5RQ5FO2O2S5SpB1000pB1000pB112RpB112SQ5HQ5IQ1?Q1UQ5JQ1nQ1UQ1@p+01XO3O3Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ5KQ5MO6Q1pO3Q26Q13Q5OQ1RQ1Sf0O1Q5QO2O2Q13Q1RQ1Sf0O1Q5RO2Q5Nf3O1O2O2S5TO2pB0121O2pB1000pB1000pB112TQ1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01YO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f0Q5@Q2AQ5BQ5EQ5SpB1000pB1000pB112RpB112SQ5HQ5IQ1?Q1UQ5JQ5DO3Q1MQ1NQ1NQ12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@p+01]O3S5UQ5MO6Q1pO3Q5TO2pB0121O2pB1000pB1000pB112TQ4xQ1FQ1Gp,2mrO1Q1FQ5@Q2AQ1?Q1fQ2AO1Q1gQ5@Q2AQ2EQ2Ff1Q2Gp,2stO1O6Q5AO3S5VQ1?Q1UQ5CQ1nQ1UQ1@p+01^O3O3Q26Q13Q5GQ1QQ1RQ1RQ1TQ1UQ1@g04^WS5WQ5@Q5@g04_2Q5@O1S5Xg00lbS5YQ1UQ1@g01Y9Q14O4S5Zf4O5O3Q2`O2Q1\O2S5[Q5>O2O2Q13Q1QQ1RQ5[Q1[p,2mrO1O2Q5>O2Q5FO2O2pB1000pB1000pB112RpB112Si2W1opB012Wf1Q1dQ1Jp+01ZO2p+01YO6Q5@Q2AQ5VQ1?Q1UQ5CQ5UO3Q26Q13Q5GQ1QQ1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5ZQ1dQ1Jp+01^O2O5O3Q2`O2Q1\O2S5\Q5>O2O2Q13Q1QQ1RQ5\Q1[p,2mrO1O2Q5>O2Q5FO2O2pB1000pB1000pB112RpB112Sg04_NQ10p,2stp,2LBp,2MFp,1gp+01[p,1kp+01ZQ3^Q1TQ1UQ1@p+01[O3Q1YfXO3Q3_Q13Q14Q2YQ1TQ1UQ1@p+01\O3Q1YO2O2pB1000Q3bQ3eQ3iQ3kQ3aQ1zQ24O2S5]Q3cQ13Q14Q24O2Q16Q14Q2aO2pB1000S5^pB1000S5_Q3fQ3gQ3hQ1zQ24f1O3pB0000pB0128S5`Q3fQ3gQ13Q14Q2aO2S5apB1000pB1128S5bQ3aQ1zQ2=O2S5cQ3cQ13Q14Q2=O2Q16Q14Q2>O2pB1000S5dpB1000S5eQ3fQ3gQ3hQ1zQ2=f1O3pB0000pB0128S5fQ3fQ3gQ13Q14Q2>O2S5gpB1000pB1128S5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5df8Q3zO1S5iQ5^f;Q3zO1S5jQ3dp-0Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q48Q4}O3S5kQ4<O2Q4=Q3~O1O3S5lQ4>Q3~O1Q4?Q1@Q4?Q1@Q4@Q1@O1f2Q50O4f1Q4EO4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4SQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4VQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4YQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4QQ4PQ4NQ1@Q18Q1:O1O2S5mO4Q4RO7O7S5nQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4Pg01EDS5oQ1@Q5mQ4TQ1@Q17Q1:O1O2S5pO3S5qO4Q4RO7O7O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q4aQ4bQ4cQ4uQ12Q3LQ13f4Q1Rf5Q17Q1:O1O2S5rO2O2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q13Q14p+01DO2Q1[p,2mrO1p+01DQ20p,2mrO1p,1kfOf^f{p,2K0O9pB212Bi2X7__sat57pB212Xi2Y7__sat55pB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212Yi2Z7__sat56pB212ZpB212Xi2[7__sat58pB212[O9Q1?g04a0S5sg04bKS5tg04cfS5up,2stQ5DO2Q1QQ2[Q1Cp,1kO2S5vQ5>O2O2g04eBS5wQ14O1O3Q4xQ1FQ1Gp,2mrO1Q1FQ1?Q5sQ5tQ5up,2stQ5UO2Q1QQ1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5Zf0O5O3Q2`O2S5xQ1ZQ1[Q1CO1S5yp,1kO2S5zO2S5{Q5>O2O2Q5wQ14O1O3pB012Wf0Q1dQ1Jp+01\O2S5|p+01[O6Q1?Q5sQ5tQ5up,2stQ5LO2Q1QQ1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5ZQ5|O5O3Q2`O2Q5zO2Q5>O2O2Q5wQ14O1O3Q4xQ1FQ1Gp,2mrO1Q1FQ13Q1RQ5xQ34O2Q2]Q2^fgO1O1O2pB012WfUQ1dQ1Jp+01]O2S5}p+01\O6Q13Q1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5ZQ5}O5O3Q2`O2Q34O2Q2]Q2^ffO1O1O2g030lS5~Q1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01`O2Q1eO3Q1qO2O2O2O2pB0121O2pB0122p+01^Q5~Q1NQ1NQ12Q1Op,3st2p,1gp+01_f0p,1kp,1nO6Q12Q1@Q12Q13Q1QQ1RQ1RQ1RQ1Sf1O1Q1TQ1UQ1@p+01`O3S60O2Q1YO2Q1\O2S61Q1^O2f0O2Q16f0Q1QQ1RQ61Q1[p,2mrO1O2Q1^O2O2O2Q1_pB1000pB1120Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01_O2S62Q62O3S63Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@p+01_O3Q1op,2stO1O6S64Q1pO3O2O2O2O2pB0121fgg04f]Q1?Q1uQ1Bp,3st2p,1gO2S65g04hnQ1QQ1xp,2mrO1Q3rO2p,2mrO2S66O3Q4dQ1Op,3st2p,1gp+01_fhp,1kp,1nO6Q12Q1@Q12Q13Q1QQ1RQ1RQ1RQ1SfiO1Q60O2Q1YO2Q1\O2S67Q1^O2f0O2Q16f0Q1QQ1RQ67Q1[p,2mrO1O2Q1^O2O2O2S68Q1_pB1000pB1120S69Q12Q1cQ12Q63Q1?Q1fQ1NO1Q64Q1dQ1NfhO2O3S6:O2S6;O2S6<O2fGfAp,1kp,2K0fEO4Q13Q1ZQ1YQ32O2Q1[p,2mrO1O2Q4xQ1@Q1Ap,2mrO1Q1@Q13Q1ZQ1YQ2bf0O1O2S6=Q1[p,2mrO1O2pB012Jf0p,2scp+01eO6Q13Q1ZQ1YQ2bp,2scO1O2S6>Q1[p,2mrO1O2fHfCO1Q35g04jKp,3st2p,1gp+01bfkp,1kp,1nQ4zQ1uQ66Q1uQ1?Q1FQ1Gf0O1Q1dQ1Jp+01cO2S6?O3i2\1mpB012\p+01aQ1?Q1FQ1GQ66O1Q1dQ1Jp+01bO2S6@O3eQ65f3O6fgQ1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@p+01bO3S6AQ1op,3st2O1O6Q1dQ1NfkO2S6BO3efcQ1?Q2SQ2TfkO1Q2UO3S6CeQ3^Q1TQ1UQ1@p+01bO3S6DQ1Yf_O3S6EQ3_Q13Q14Q2YQ1TQ1UQ1@p+01cO3S6FQ1YO2O2pB1000S6GQ3bQ3eQ3iQ3kQ3aQ1zQ2fO2S6HQ3cQ13Q14Q2fO2Q16Q14Q2gO2pB1000S6IpB1000S6JQ3fQ3gQ3hQ1zQ2ff1O3pB0000pB0128S6KQ3fQ3gQ13Q14Q2gO2S6LpB1000pB1128S6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6If>Q3zO1S6NQ3dQ4mQ4nf0Q1TQ1UQ1@p+024O3S6OfqO2pB212Bi2]7__sat59pB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]i2^7__sat60pB212^Q13Q14Q6DO2eQ6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ4UO4Q4RO7Q1IQ4JO1Q4lO8Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ52Q4iO4Q4RO7S6PQ1IQ4JO1Q6PO8O8Q4_Q4`pB2129pB212:pB212;pB012<Q1@Q3_Q3JpB1000Q1?Q1@f1Q14O3Q1?Q1@f2Q14O3pB1000pB1000pB112<f0Q2YQ6OQ1YO2S6QfAfmO3pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q1?Q1@Q2YQ6DQ1YO2Q14O3eQ4zQ1uQ66Q1uQ12Q3qQ13p,1kQ20f0O1O2O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0Q1@Q1@Q1@Q1@Q5lQ4>Q3~O1Q4?Q1@Q4?Q1@Q50f2Q4@Q1@O1O4S6Rf1Q4EO4S6SQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4SQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4UQ4PQ4NQ1@Q1XO2S6TO4Q4RO7S6UQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ5nQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4PQ5mO4Q4RO7S6VO7O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q4aQ4bQ4cQ4uQ12Q3LQ13f4f5O2S6WO2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q13Q14p+01NO2Q1[p,2mrO1p+01NQ20p,2mrO1p,1kfYfhp+01Fp,2K0O9pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^S6XQ12Q3qQ13p,1kQ20Q66O1S6YO2O2eQ65f3O6Q4zQ1uQ66Q1uQ16Q20f0O1Q1bO2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0Q1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4XQ4HQ1@O1Q4IQ4JQ4JQ4Kf3O6Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4PQ4\O4Q4RO7O7Q1IQ4JO1Q4^O8Q4_Q4`pB2129pB212:pB212;pB012<pB012@p-0Q1@Q12f1Q13f0Q24O2O2Q16f1Q1bO2pB1000pB112<pB112@f0Q2kQ20p,2mrO1p+01aO3pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q16Q6YQ1bO2eQ65f3O6Q4zQ1uQ66Q1uQ13Q1RQ1RQ6FQ1YO2S6ZQ1ZQ1[f0O1Q1RQ20f0O1Q17Q1:O1O2O2O2Q2]Q2^flO1O1O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q1@Q1@Q1@Q4=Q3~O1Q4>Q3~O1Q4?Q1@Q4Cf1Q4DO4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q5oQ1@Q4OQ4UO3g03KeS6[Q1@Q5mQ5oQ1@Q56Q5pO3O3O3Q4PQ4NQ1@Q1VO2S6\O4Q4RO7S6]Q1IQ4JO1Q6]O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?Q1@Q1@Q1@Q1@Q13Q1RQ1Rf0Q1YO2Q1Zf1Q1Rf2Q17Q1:O1O2O2O2f3O2Q13Q1RQ1Rf1Q1YO2Q1Zf2Q1Rf3Q17Q1:O1O2S6^O2O2f4O2pB1000pB112<pB112=pB112>pB112?f0Q2]Q2^f}O1O1Q20p,2mrO1Q1[p,2mrO1Q6OfFO5pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q13Q1RQ1RQ6DQ1YO2S6_Q1ZQ1[Q66O1S6`Q1RQ6YQ17Q1:O1O2O2O2Q2]Q2^fkO1O1S6aO2eQ65f3O6Q4zQ1uQ66Q1uQ13Q1YQ1[f0O1O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4UQ4PQ4OO4Q4RO7S6bQ1IQ4JO1Q6bO8Q4_Q4`pB2129pB212:pB212;pB012<Q1@Q13Q1Yf0O2S6cQ13Q1Yf1O2S6dpB1000pB112<f0Q1[p,2mrO1fhO2pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q13Q1YQ6`O2eQ65f3O6Q4zQ1uQ66Q1uQ1?Q1@Q2YQ1[f0O1Q1YO2Q14O3pB012\fRQ1?Q1@Q2YQ6`Q1YO2Q14O3eQ65f3O6Q4zQ1uQ66Q1uQ16Q1QQ1QQ1[f0O1Q1^O2p,1nO2Q2aO2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@g03IgS6eQ1@Q48Q4|O3Q41Q1@Q42Q1@Q43Q47O1S6fO2S6gQ41Q1@Q6eQ1@g03JPQ1@Q1YO2Q4|O3Q4}O3O3O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4Df2Q4@Q1@O1O4S6hf1Q4?Q1@Q4@Q1@O1f4Q4~O4O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6[Q1@Q4OQ5oQ1@Q4NQ1@Q19Q2cO1O2S6iQ5pO3O3Q4]g00OWS6jQ1@Q4jg003YS6kQ2eO1O3S6lO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6bQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ6iO4Q4RO7Q4YO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ5mO4Q4RO7S6mQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ6\O4Q4RO7S6nQ1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@g01DaS6oQ1@Q6oQ1@Q4OQ4TQ1@Q1^O2S6pO3Q5mO3Q4]Q6jQ1@Q4jQ6kQ23O1O3O4Q4RO7O8O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q16Q1Zf0Q6^O2Q2gO2Q6dQ12Q3Mf6O2Q3LQ13Q14f6O2S6qQ16Q1QQ1Qf5Q1^O2f6O2Q2aO2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q2lQ20p,2mrO1p,1kp,1nQ1[p,2mrO1fBfhp+01ap,2N0p,2K0O:pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q16Q1QQ1QQ6`Q1^O2p,1nO2Q2aO2eQ65f3O6p,2N0Q13Q14p,1nO2eQ4zQ1uQ66Q1uQ13Q1Rp,1nQ1^O2S6rQ1[f0O1O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q1@Q1@Q1@Q5lQ4>Q3~O1Q4?Q1@Q6hf1Q4?Q1@Q4@Q1@O1f4Q4BO4O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6[Q1@Q4UQ4NQ1@Q21O2S6sO3S6tQ4PQ5mO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4UQ4PQ5mO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q4OQ6pO3S6uQ4PQ6tO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6nQ1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6uQ4PQ5mO4Q4RO7O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?Q1@Q1@Q1@Q1@Q13Q1ZQ1Yf3O2S6vf1O2Q13Q1Yf2O2S6wQ13Q1Rf2Q1^O2Q1ZQ1Yf5O2O2Q3MQ13Q1Rf4Q1^O2f5O2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?f0Q2bp,2scO1p,1kQ1[p,2mrO1p,1nfCfhp,4NFITp,2K0O8pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q13Q6rQ6`O2eQ65f3O6Q4zQ1uQ66Q1uQ5@Q2AQ1?Q1fQ2AO1Q1gQ5@Q2AQ2EQ2Ff1Q2Gp,3st2O1O6Q5AO3S6xQ1?Q1UQ5CQ1nQ1UQ1@p+01fO3S6yO3Q26Q13Q5GQ1QQ1RQ1RQ1TQ1UQ1@p+01gO3S6zQ1YO2Q1ZQ1[f4O1p,1kO2O2S6{Q1^O2O2Q13Q1QQ1RQ6{Q1[f4O1O2Q1^O2Q5FO2O2pB1000pB1000pB112RpB112SpB012\f7Q5@Q2AQ6xQ1?Q1UQ5CQ1nQ1UQ1@p+01eO3S6|O3Q26Q13Q5GQ1QQ1RQ1RQ1TQ1UQ1@p+01fO3S6}Q1YO2Q1ZQ6`p,1kO2S6~O2S70Q1^O2O2Q13Q1QQ1RQ70Q6`O2Q1^O2Q5FO2O2pB1000pB1000pB112RpB112SeQ65f3O6Q4zQ1uQ66Q1uQ1?Q5sQ5tQ5up,3st2Q1nQ1UQ1@p+01cO3S71O2Q1QQ1RQ6ZQ1ZQ1[f0O1p,1kO2O2S72Q1^O2O2Q5wQ14O1O3pB012\f5Q1?Q5sQ5tQ5up,3st2Q6AO2Q1QQ1RQ6_Q6~O2S73Q1^O2O2Q5wQ14O1O3eQ65f3O6Q4zQ1uQ66Q1uQ1@Q2LQ13Q1RQ1RQ1ZQ1Yf1O2S74p,1nO2Q1^O2S75Q1[f2O1O2Q16g00_=S76Q1RQ1ZQ1[f3O1p,1kO2Q1ZQ1Yf2O2S77O2Q1YO2Q17Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1aO1O1O1O1O1O1O1O1O1O1O1O1S78O2pB1000pB1000i2_3offpB112_pB012\Q1@Q2LQ13Q75Q1[p,2mrO1O2Q3^Q1TQ1UQ1@p+01eO3S79Q1YfbO3Q3_Q13Q14Q2YQ6}Q1YO2O2pB1000Q3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q1@Q1@Q1@Q5lQ4>Q3~O1Q4?Q1@Q51f1Q4?Q1@Q4@Q1@O1f3Q4BO4S7:O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q5oQ1@Q6[Q1@Q4UQ56O3S7;Q6sO3Q6pO3Q4PQ4OO4Q4RO7S7<Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6bQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ6sO4Q4RO7S7=Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6mQ1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q6[Q1@Q4OQ5mO3Q7;O3S7>Q4]Q6[Q1@Q4OQ5qO3S7?O4Q4RO7O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?Q1@Q1@Q1@Q1@Q13Q1RQ1RQ77f3O2Q1^O2f0O2Q6dQ3MQ3LQ16Q1RQ1Zf4f5O2S7@Q1ZQ1Yf6O2O2Q1Zf4Q5rO2O2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?f0p,1nfDp,1kQ1[p,2mrO1fBfkp,2N0p,2K0O8pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q16Q1RQ1\Q77O2Q1ZQ1[p,2mrO1Q1Rp,1kQ17Q1:O1O2S7AO2S7BO2g04kkS7CQ7AQ2zQ1[p,2mrO1Q3^Q6}Q1YfcO3S7DQ3_Q13Q14Q2YQ6zQ1YO2O2pB1000S7EQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6bQ1IQ4JO1Q4lO8Q4_Q4`pB2129pB212:pB212;pB012<S7FQ1@Q6cQ3JpB1000pB112<S7Gf0Q1[p,2mrO1flO2pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q7DQ7EQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0Q1@Q1@Q1@Q1@Q5lQ4>Q3~O1Q6SQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4SQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6UQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ5nQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q4OQ5pO3Q4PQ5qO4Q4RO7O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q4aQ4bQ4cQ4uQ13Q1Rf4Q17Q1:O1O2S7HQ5rO2pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q13Q14p+01RO2Q1[p,2mrO1p+01RQ20p,2mrO1p,1kf]flp+01Jp,2K0O9pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^O5Q13Q7BQ34O2g04lYQ1RQ1\Q1ZQ1Yf4O2O2Q1YQ78Q3^Q6zQ1YfdO3S7IQ3_Q13Q14Q2YQ1TQ1UQ1@p+01hO3Q1YO2O2pB1000S7JQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ4=Q3~O1Q4>Q3~O1Q4@Q1@O1Q4FQ1@O1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4]Q4UO4Q4RO7Q4_Q4`pB2129pB212:pB212;Q16Q14Q1YO2S7Kf0pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q7IQ7JQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q42Q1@Q43Q6fO1S7LO2S7MQ41Q1@Q6gQ5kO3O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4?Q1@Q4@Q1@O1f5Q4AQ1@f5O2S7NO4f2Q4@Q1@O1O4f1Q7:O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q7?Q4PQ6[Q1@Q4OQ5oQ1@Q4NQ1@Q1<O2Q5pO3O3S7OO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ7<Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q7OQ4]Q6lO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6bQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ7=Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6mQ1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q7>Q4]Q6[Q1@Q4UQ4TQ1@Q78O2O3O4Q4RO7O8O8O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?i2`4__x5pB012`Q1@Q1@Q1@Q1@Q1@Q13Q1Zf0Q1Rf1Q17Q1:O1O2O2Q1Zf0Q7HO2O2Q13Q1RQ1RQ6vf4O2Q1^O2f1O2Q16Q1Zf2Q1Rf6Q17Q1:O1O2O2Q2gO2Q59Q3OQ6qQ16Q1RQ1Zf6f7O2S7PQ1ZQ1Yf8O2O2Q1ZQ1YQ78O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112`f0Q20p,2mrO1p,1nfFp,1kQ1[p,2mrO1fBfDfGfmp,2N0p,2K0O;pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^O5i2a2H0pB212apB212Mi2b2OFpB012bi2c2O0pB012cpB012_Q1@Q2LQ13Q75Q6`O2Q16Q76Q1RQ6~Q77O2Q1YO2Q78O2pB1000pB1000pB112_eQ65f3O6Q4zQ1uQ66Q1uQ1?Q1fQ5?Q1JQ1@O2S7QO1S7RQ1gQ5@Q7QQ1hQ1JQ2CQ2DQ7QO4S7SQ1lQ1JQ2CQ2DQ7QO4S7TQ5YQ1UQ1@Q71Q72O4g04mES7Up,3st2O1O6Q1dQ7QQ5YQ1JQ1@p,1gp,1kO4O2S7VO3pB012\g04n^Q10p,2stp,2LBp,2MFp,1gp+01bp,1kp+01aQ6XO9Q1?Q7RQ1gQ5@Q7QQ7SQ7TQ5YQ1UQ1@Q6AQ5PO4Q7UQ11p,2stO1O1S7WO6Q7VO3Q4xQ1FQ1Gp,2mrO1Q1FQ1?Q7RQ1gQ5@Q7QQ7SQ7TQ5YQ1UQ1@Q1nQ1UQ1@p+01dO3Q1RQ5xQ1\O2O4Q7WO6Q7VO3pB012Wf0Q6?p+01bO6Q1?Q7RQ1gQ5@Q7QQ7SQ7TQ5YQ1UQ1@Q71Q1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5ZQ6?O5O3Q2`O2Q1\O2O4Q7WO6Q7VO3f0i2d2SCpB212dpB212dQ1?Q7RQ1gQ5@Q7QQ7SQ7TQ5YQ1UQ1@Q6AQ73O4Q7Up,3st2O1O6Q7VO3eQ65f3O6p+01[Q1vp,3st2p,1gO2eQ4zQ1uQ66Q1uQ1|pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0p-0Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q6gQ4}O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q6Rf1Q4DO4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ57Q1IQ4JO1Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4]Q5mO4Q4RO7O8Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4YQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5mQ4PQ4OO4Q4RO7O7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6UQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4[Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4]Q6jQ1@Q4jQ6kQ1aO1O3S7XO4Q4RO7S7YO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ57Q1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ6oQ1@Q4OQ5mO3S7ZO4Q4RO7Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q7ZQ4]Q7XO4Q4RO7O7O8O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012Ap-0p-0Q1@Q1@Q1@Q1@Q13Q14f2O2S7[Q16Q14f2O2pB1000Q12f5Q13f2f1O2S7\O2Q13Q1Yf5O2Q12f8Q16f3Q1{O2O2Q6qQ12Q13Q14Q1Qf5f6O2S7]O2Q16Q7]Q1{O2O2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112Af0Q2hQ3sQ1[p,2mrO1p,1kQ3rQ1xp,2mrO1f5fWfhp+01ip,2K0O;pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q12Q13Q14Q1xQ66O1S7^O2Q16Q7^Q1{O2O2eQ65f3O6Q4zQ1uQ66Q1uQ1~pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ7YO7S7_Q1IQ4JO1Q7_O8Q4_Q4`pB2129pB212:pB212;pB012<Q1@Q12Q2LQ16f0Q1{O2O2Q12Q3JQ16f1Q1{O2O2pB1000pB112<f0Q1}p,2mrO1p+01eO2pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q12Q13Q14Q1}Q66O1S7`O2Q16Q7`Q1{O2O2eQ65f3O6Q4zQ1uQ66Q1uQ12Q13Q14Q25f0O1O2Q16Q25f0O1Q1zO2O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dQ1@Q1@Q1@Q3}Q3~Q40Q41Q1@g01@?S7aQ1@g01@hQ1@g01:MQ1:O1O2S7bQ49O3Q4;O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4?Q1@Q4?Q1@Q4Df3Q4@Q1@O1O4f3Q4@Q1@O1O4S7cf3Q4@Q1@O1O4f1Q51O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6UQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ52Q5pO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ57Q1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4]Q4jO4Q4RO7O7O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>Q1@Q1@Q1@Q6wQ1?Q1@f1Q17Q1:O1O3Q4uQ12Q4uQ16f3Q1zO2O2pB1000pB1000pB1000pB112<pB112=pB112>f0Q1[p,2mrO1p,1kQ25p,2mrO1fhp+01]p,2K0O6pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q12Q13Q14Q25Q66O1S7dO2Q16Q7dQ1zO2O2eQ65f3O6Q4zQ1uQ66Q1uQ12Q2:Q16Q29f0O1Q1yQ1zQ17Q18Q2eO1S7eO1S7fO2S7gO2O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ3aQ1zQ7fO2Q3cQ13Q14Q7fO2Q16Q14Q7gO2pB1000S7hpB1000Q3fQ3gQ3hQ1zQ7ff1O3pB0000pB0128Q3fQ3gQ13Q14Q7gO2pB1000pB1128Q6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ7hfAQ3zO1Q3dQ1@Q4=Q3~O1Q4>Q3~O1Q4kQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4]Q6jQ1@Q4jQ6kQ2<O1O3O4Q4RO7O7Q1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4OQ4]Q6jQ1@Q4jQ6kQ7eO1O3O4Q4RO7O7O8Q4_Q4`pB2129pB212:pB212;pB012<Q1@Q12Q2LQ16f0Q2>O2O2Q12Q3JQ16f1Q7gO2O2pB1000pB112<f0Q29p,2mrO1fRO2pB212Bi2e7__sat61pB212epB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^pB212ei2f7__sat62pB212fQ12Q13Q14Q29Q66O1S7iO2Q16Q7iQ7gO2O2eQ65f3O6Q4zQ1uQ66Q1uQ26Q28Q2@O2pB012\Q6EQ6GQ3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ6IQ6NQ3dp-0p-0Q1@Q1@Q4=Q3~O1Q4>Q3~O1Q4?Q1@Q51f1Q4@Q1@O1O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ58O7S7jQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ6mQ4XQ4HQ1@O1Q4IQ4JQ4JQ4Kf4O6O7Q1IQ4JO1g02AAS7kQ4HQ1@O1Q4IQ4JQ4JQ4KQ7jQ4XQ4HQ1@O1Q4IQ4JQ4JQ4Kf5O6S7lO7O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012@pB012Ap-0p-0Q1@Q1@Q12Q2LQ16f0Q1=O2O2Q12Q7[f3O2Q26Q12Q7[Q16f2Q1=O2O2f5O2pB1000pB1000pB112<pB112=pB112@pB112Af0Q2vQ2lQ20p,2mrO1Q1Ap,2mrO1fPp+01aO6pB212BpB212]pB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^Q26Q12Q13Q14Q1AQ66O1S7mO2Q16Q7mQ1=O2O2Q12Q1?Q1@Q7mQ2?O3Q12Q1?Q1@Q6YQ14O3Q16Q14Q7iO2O2O2O2eQ65f3O6Q4zQ1uQ66Q1ug050JS7nf0O1Q1@Q12Q13Q1RQ1RQ79Q1YO2Q1ZQ1[f2O1p,1kO2O2S7of0O2Q16f0Q1QQ1RQ7oQ1[f2O1O2Q1^O2O2O2Q1?Q5sQ5tQ5up,3st2Q6yO2f1O2Q5wQ14O1O3pB1000pB112WpB1000pB012\Q7nQ66O1S7pg051hS7qQ1@Q12Q13Q1RQ1RQ1TQ1UQ1@p+01dO3S7rQ1YO2S7sQ1\O2S7tf0O2Q16f0Q1QQ1RQ7tQ1[p,2mrO1O2Q1^O2O2O2Q1?Q5sQ5tQ5up,3st2Q6|O2f1O2Q5wQ14O1O3S7upB1000pB112WQ4xQ1@Q1Ap,2mrO1Q1@Q26Q13Q1=f0O2Q16Q1[p,2mrO1Q6=O2O2pB012Jf0p,2scp+01hO6Q26Q13Q1=p,2scO2Q16Q1[p,2mrO1Q6>O2O2Q3^Q7rQ1YfaO3Q3_Q13Q14Q2YQ79Q1YO2O2pB1000Q3bQ3eQ3iQ3kQ6HQ6JQ6KQ6MQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3og03>=S7vQ1[p,2mrO1Q1YO2Q1EQ1?Q1@Q1YQ14O3O1S7wQ1?Q1@Q1[p,2mrO1Q1RQ1ZQ1YQ76Q1[p,2mrO1Q1YO2O2Q3mO2O3pB1000g03?;S7xQ1[p,2mrO1Q1YQ1sQ3yg03@HO2Q7KeS7yO3Q12Q3nQ16Q3mQ1YO2O2g01n_S7zg03@nS7{Q1[p,2mrO1Q1YO2S7|eQ7|Q7vQ1TQ1UQ1@p+023O3Q1YO2Q7wQ1?Q1@Q6OQ1RQ1ZQ1YQ76Q6OQ1YO2O2Q6QO2O3pB1000Q7xQ6OQ1YQ7yO3Q12Q13Q14Q6QO2Q16Q6QQ1YO2O2Q7zQ7{Q1TQ1UQ1@p+025O3Q1YO2S7}eQ7}f0Q3gQ3ff9f0f1O2pB0120Q3fQ3wpB1120f:Q3zO1Q3tf3Q3gQ3ff>f0f1O2pB0120Q3fQ5gpB1120f?Q3zO1Q5df6Q3gQ3ffCf0f1O2pB0120Q3fQ5apB1120fDQ3zO1Q5^f9Q3gQ3ffHf0f1O2pB0120Q3fQ6LpB1120fIQ3zO1Q6If<Q3gQ3ffMf0f1O2pB0120Q3fQ3jpB1120fNQ3zO1Q3dp-0p-0Q1@Q1@Q1@Q4=Q3~O1Q4>Q3~O1Q4?Q1@Q4?Q1@Q7cf3Q4kO4f3Q4?Q1@Q4@Q1@O1f3Q51O4O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ7kQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q54Q4PQ6sO4Q4RO7Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6TQ4]Q6[Q1@Q4UQ4NQ1@Q1;O2S7~O3S80O4Q4RO7O7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q80Q4PQ6TO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ7lQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6sQ4]Q54O4Q4RO7O7Q1IQ4JO1Q4YO8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012@pB012Ap-0p-0Q1@Q1@Q1@Q26Q13Q1=f1O2Q16f2Q1ZQ1Yf0O2O2O2Q13Q74f3O2Q12f5Q16f3Q1=O2O2f7pB1000pB1000pB1000pB112<pB112=pB112>pB112@pB112Af0g03BoS81Q15Q1[p,2mrO1p,2scQ2bp,2scO1fRfUp+02OO8pB212BpB212]pB212[i2g2zhpB212gpB212XpB212ZpB212gpB212YpB212HpB212gpB212CpB212GpB212gpB212FpB212DpB212gQ81ei2h2H4pB212hi2i2H3pB212ii2j2H2pB212ji2k2H1pB212kpB212apB212MpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212]pB212^i2l4AZ__pB212lO2pB012lQ7pQ1@Q12Q13Q1RQ7sQ6~O2S82f0O2Q16f0Q1QQ1RQ82Q6`O2Q1^O2O2O2Q7upB1000pB112WpB1000eQ65f3O6ONi2m3S20pB212mi2n1UpB212npB212nQ4dQ69Q6<Q1@Q68Q5~Q1JQ1JQ1MQ1JQ1JQ1MQ1NQ1NQ1MQ1@Q1@Q12Q1?Q1FQ1GQ1Bp,2stf3O2S83O1Q1dQ1Jf2O2S84O3Q12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ5CQ1op,2stO1O6Q3UO3S85Q12Q3VQ12Q2LQ12Q26Q1?Q2MQ2NQ1xQ83O1f0O2Q2OO3Q1?Q2MQ2NQ1}Q83O1f0O2Q2OO3O2Q12Q12Q13Q1Sf1O1f5O2Q16f5Q1RQ1Sf1O1Q3XO2S86O2O2Q12Q13Q1QQ1RQ1Sf1O1Q2[Q83f0O2O2S87Q5>O2f5O2Q16f5Q1QQ1RQ87Q1[Q83O1O2Q5>O2O2O2O2O2O2O2O2O2pB0125O2pB0121O2pB0122O2i2o1gpB012op,1gQ5~Q1JQ1JQ1MQ1NQ1NQ1MQ1@Q1@Q12Q1?Q1FQ1HQ84O3Q12Q85Q12Q3VQ12Q2LQ12Q26Q1?Q2MQ2NQ1xQ1CO1S88f0O2Q2OO3Q1?Q2MQ2NQ1}Q1CO1S89f0O2Q2OO3O2S8:Q12Q12Q13Q1Sf1O1f4O2Q16f4Q86O2O2Q12Q13Q1QQ1RQ1Sf1O1Q2[Q1Cf0O2S8;O2S8<Q5>O2S8=f4O2Q16f4Q1QQ1RQ8<Q5yO2Q5>O2S8>O2O2O2O2O2O2O2O2pB0125O2pB0121O2pB0122p+01aQ5~Q1NQ1NQ1MQ1@Q1@Q12Q1?Q1FQ1HQ6?O3Q12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ71Q1op,2stO1O6Q3UO3Q12Q3VQ12Q2LQ12Q8:Q12Q12Q13Q1Sf1O1f3O2Q16f3Q86O2O2Q12Q13Q8=f3O2Q16f3Q8>O2O2O2O2O2O2O2O2pB0125O2pB0121fjQ5~Q1@Q1@Q12Q1?Q1FQ1HQ6@O3Q12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ6AQ1op,2stO1O6Q6BO3Q12Q6CQ12Q2LQ12Q8:Q12Q12Q13Q1SfkO1f2O2Q16f2Q1RQ1SfkO1Q6aO2O2O2S8?Q12Q13Q1QQ1RQ1SfkO1Q8;O2S8@Q5>O2f2O2Q16f2Q1QQ1RQ8@Q5yO2Q5>O2O2O2O2O2O2O2O2O2pB0125p,1kQ4dQ1?Q1FQ1HQ1dQ1Jp+01aO2S8AO3Q12Q1?Q1fQ1NO1Q1gQ1UQ1NQ1kQ1mQ1nQ1UQ1@p+01aO3Q1op,2stO1O6Q1dQ1NfjO2O3S8BQ12Q1?Q2SQ2TfjO1Q2UO3S8CQ12Q3qQ12Q26Q1?Q2MQ2NQ88p,1kO2Q2OO3S8DQ1?Q2MQ2NQ89p,1kO2Q2OO3S8EO2S8FQ12Q12Q13Q1SfjO1f1O2Q16f1Q1RQ1SfjO1Q2]Q2^fjO1O1O2O2O2S8GQ12Q13Q1QQ1RQ1SfjO1Q5vO2S8HQ5>O2f1O2Q16f1Q1QQ1RQ8HQ5yO2Q5>O2O2O2O2S8IO2S8JO2S8KO2S8LO2p+01`Q4dQ8BQ8LffQ4dQ8CQ8KfbQ4dQ3qQ8Jp,2K0Q4dQ8FQ8IQ5<Q8DQ8EfGO3Q4zQ1FQ8AQ1FQ12Q8?Q12Q13Q1QQ1RQ1SfkO1Q5{O2S8MQ5>O2f2O2Q16f2Q1QQ1RQ8MQ5yO2Q5>O2O2O2O2pB012WQ1@Q1@Q1@Q12Q7\Q13Q1Rf3f1O2Q1Rf2f1O2O2pB1000S8NQ13Q1Rf2f0O2Q1Rf1f0O2O2Q13f3f2O2S8OpB1000Q8OQ13Q1Rf4f2O2Q1Rf3f2O2O2pB1000g052Gf2f1f0O3f1n2001000000120000000i2p1ppB012ppB012\i2q1npB012qQ1@Q1@Q1@Q8NpB112ppB112\pB112qf0Q1\Q1ZQ1[p,2mrO1Q20p,2mrO1O2S8PQ1[p,2mrO1Q7Cp,1kQ20p,2mrO1Q1[p,2mrO1Q6EQ6GQ3bQ3eQ3iQ3kQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ3dQ7FQ7Gf0Q1[p,2mrO1feO2pB212BpB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[S8QQ6EQ6GQ3bQ3eQ3iQ3kQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ3dp-0Q1@Q1@Q1@Q1@Q5lQ4>Q3~O1Q6SQ4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4SQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6UQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ5nQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4lQ1IQ4JO1Q6VO8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@p-0Q1@Q1@Q1@Q1@Q4aQ4bQ4cQ4uQ6WpB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q13Q14p+01KO2Q1[p,2mrO1p+01KQ20p,2mrO1p,1kfVfep+01Cp,2K0O9pB212BpB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[O5O4pB212MQ13Q1RQ1\Q1[p,2mrO1O2Q1RQ8PQ1[p,2mrO1O2O2g052nQ1[p,2mrO1p,1kQ8QQ6EQ6GQ3bQ3eQ3iQ3kQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ3dQ4opB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[O4Q13Q14Q1\O2Q3^Q6FQ1Yf`O3Q3_Q13Q14Q2YQ7rQ1YO2O2pB1000Q3bQ3eQ3iQ3kQ5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5dQ5iQ5^Q5jQ3dQ1@Q1@Q1@Q1@Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q42Q1@Q43Q43Q7LO1S8RO1O2Q41Q1@Q7MQ4}O3O3Q4<O2Q3}Q3~Q40Q41Q1@Q42Q1@Q8RO2Q41Q1@Q6gQ41Q1@Q4|Q4;O3O3O3Q4<O2Q4=Q3~O1O3O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4Bf2Q4AQ1@f6O2O4f1Q4?Q1@Q7Nf3Q4?Q1@Q4@Q1@O1f7Q4AQ1@f7O2O4O4O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ6[Q1@Q4NQ1@Q2cO2S8SQ7~O3S8TO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q8TQ8SO3Q4PQ5oQ1@Q6[Q1@Q8SQ4NQ1@Q22O2S8UO3Q8SO3O4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6oQ1@Q5oQ1@Q5oQ1@Q5oQ1@Q4OQ6\O3Q4UO3Q8TO3S8VQ6pO3Q4PQ5mO4Q4RO7Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5mQ4]Q6oQ1@Q5oQ1@Q8VQ8SO3Q6pO3O4Q4RO7O7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4UQ4PQ8SO4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5oQ1@Q5oQ1@Q6\Q4UO3S8WQ6[Q1@Q8SQ5oQ1@Q8UQ5pO3O3O3Q4PQ56O4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6nQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q4iQ4PQ7~O4Q4RO7Q1IQ4JO1Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ6VQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5mQ4]Q5oQ1@Q4OQ56O3O4Q4RO7O7Q4WQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q6oQ1@Q5oQ1@Q4OQ5oQ1@Q8WQ8TO3O3S8XQ6pO3Q4PQ5mO4Q4RO7Q4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q5mQ4]Q6oQ1@Q5oQ1@Q8XQ8SO3Q6pO3O4Q4RO7O7O7O8O8O8O8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012`i2r4__x6pB012ri2s4__x7pB012sQ1@Q1@Q1@Q1@Q1@Q1@Q1@Q13Q14Q7@O2Q13Q1RQ1Zf5f6O2f5O2Q1RQ1Zf5f7O2f5O2O2Q12Q13Q1QQ1RQ1RQ1Rf2f5O2Q1YO2Q7PO2S8YQ1^O2f3O2Q16f3Q1QQ1RQ8Yf6O2Q1^O2O2O2Q13Q1Yf7O2Q13Q1RQ1Rf7Q1YO2Q1Zf8Q1Rf:Q17Q1:O1O2O2O2f6O2Q13Q14f8O2Q13Q14f;O2Q12Q12Q13f7f8O2Q16f8Q1Rf7f9O2O2O2Q12Q13Q1QQ1Rf7Q1RQ1Rf:Q1YO2Q1Zf;f<O2O2O2S8ZQ1^O2f8O2Q16f8Q1QQ1RQ8Zf;O2Q1^O2O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112`pB112rpB112sf0Q20p,2mrO1p,1kQ1[p,2mrO1Q1TQ1UQ1@p+022O3Q2]Q2^f{O1O1fBQ1Sf{O1f?f@fAfffDfop,2K0O>pB212BpB212XpB212YpB212CpB212FpB212EpB212DpB212FpB212GpB212CpB212HpB212YpB212ZpB212XpB212[pB212apB212MQ12Q8GQ12Q13Q1QQ1RQ1SfjO1Q1RQ1RQ1TQ1UQ1@p+01aO3S8[Q1YO2Q5zO2O2S8\Q1^O2f1O2Q16f1Q1QQ1RQ8\Q5yO2Q1^O2O2O2O2eQ12Q8GQ12Q13Q1QQ1RQ1SfjO1Q1RQ1RQ8[Q2`O2Q5zO2O2S8]Q5>O2f1O2Q16f1Q1QQ1RQ8]Q5yO2Q5>O2O2O2O2eQ12Q8GQ12Q13Q1QQ1RQ1SfjO1Q1RQ1RQ1TQ1UQ1@Q5WQ5@Q5@Q5XQ5ZQ8AO5O3Q2`O2Q5zO2O2S8^Q5>O2f1O2Q16f1Q1QQ1RQ8^Q5yO2Q5>O2O2O2O2eQ1Gp,2mrO1p+01`O6Q8IeO4O4O4O4O4O4O4O4O4pB0128pB0120Q4dQ1cQ6;fCQ4dQ63Q6:Q1sQ1FQ62O2fdO4O4O4O4i2t2E2pB212tO4O4i2u4SPANpB212ui2v2K4pB212vpB212vi2w5NOGRPpB212wpB012NpB012wf1f0O2n2111000010121000000i2x2FCpB212xi2y3MPLpB012yi2z3GS0pB012zf1f0O2n2001000010121000000pB012Mf0O1Q2vQ12Q2tQ2uQ5;f0Q2tQ2uQ3^Q1TQ1UQ1@p+01UO3Q1YfRO3Q3_Q13Q14Q2YQ1TQ1UQ1@p+01VO3Q1YO2O2pB1000Q3bQ3eQ3iQ3kQ5]Q5_Q5`Q5bQ3pQ3uQ3vQ3xQ3lQ3oQ4{Q3tQ3|Q5^Q5iQ3dp-0Q1@Q1@Q1@Q3}Q3~Q40Q41Q1@Q4|Q7aQ1@Q7bQ4:O3O3Q4<O2Q4=Q3~O1O3Q4>Q3~O1Q4?Q1@Q4?Q1@Q4?Q1@Q51f3Q4@Q1@O1O4f1Q7cO4f3Q4@Q1@O1O4Q4FQ1@O1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ55Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4VQ1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ4LQ4HQ1@O1Q4IQ4JQ4JQ4KQ4MQ1@Q53Q52Q4TQ1@Q2?O2O4Q4RO7Q1IQ4JO1Q4GQ4HQ1@O1Q4IQ4JQ4JQ4KQ6mQ1IQ4JO1Q7lO8O8O8O8Q4_Q4`pB2129pB212:pB212;pB012<pB012=pB012>pB012@p-0Q1@Q1@Q1@Q16f1Q1=O2Q59Q1?Q1@f3Q2?O3Q4uf7pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112@f0Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ6?Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2Q1[p,2mrO1Q1Ap,2mrO1p,1kfCfUf=p,2K0O8pB212Bi2{7__sat70pB212{i2|7__sat68pB212|i2}7__sat66pB212}i2~7__sat64pB212~i307__sat65pB2130pB212}i317__sat67pB2131pB212|i327__sat69pB2132pB212{i337__sat71pB2133pB012Ni343E63pB0134f1f0O2n2001000010121000000pB012Mf0O1n200100001021100011000i353S31pB2135i365GSC48pB2136i373P2kpB2137i383K32pB2138i393KAIpB2139i3:3TBkpB213:Q1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1dQ1Jp+01KO2Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2epB012mi3;3UNDpB013;f1f0O2n2001000010121000000pB012MpB0135f1f0O2n2011000010121000000pB012Mi3<4SMODpB013<f1f0O2n2011000010121000000pB012Mi3=3S16pB013=f1f0O2n2011000010121000000pB012MpB012ui3>3B16pB013>f1f0O2n2001000010121000000pB012Mi3?2B0pB013?f1f0O2n2001000010121000000pB012Mi3@2HkpB013@f1f0O2n2001000010121000000pB012Mi3A2HrpB013Af1f0O2n2001000010121000000pB012MpB0121f1f0O2n201100001012112P000pB012Mf1f0O2n2111000010121000000pB012Mi3B4AVAIpB013Bi3C2AIpB013Cf1f0O2n2001000010121000000pB012Mi3D3HghpB013Df1f0O2n2001000010121000000pB012MpB0126f1f0O2n201100001012112P000pB012Mf1f0O2n2111000010121000000pB012Mi3E3ML0pB013Ef1f0O2n2011000010121000000pB012Mi3F3SCrpB013Ff1f0O2n2111000010121000000pB012Mi3G2FBpB013Gf1f0O2n2011000010121000000pB012Mi3H2LIpB013Hf1f0O2n2011000010121000000pB012Mi3I3FRrpB013If1f0O2n2011000010121000000pB012Mi3J3AVrpB013Jf1f0O2n2011000010121000000pB012Mi3K3MSLpB013Kf1f0O2n2011000010121000000i3L2FGpB213LpB213LpB0123pB0124pB0122f0O1Q1?Q1FQ1Gp,2mrO1Q1IQ1JO1O3Q1EQ1?Q1FQ1IQ1JO1Q1IQ1JO1O3O1Q1sQ1fQ1JO1Q1IQ1JO1O2Q1?Q1fQ1JO1Q1IQ1JO1Q1IQ1JO1O3Q7qQ1MQ1JQ1JQ1MQ1NQ1NQ12Q1PQ12Q1`Q12Q1cQ12Q1?Q1FQ1IQ1JO1Q1eO3Q1qO2O2O2O2pB0121O2pB0122O2f1f0O1O2i3M3HeqpB213MpB0123pB0124n10112W01021112001f0f2O2pB2124pB212WpB0123i3N3GSCpB013Nf1f0O2n2001000010121000000pB012Mi3O4SC48pB013Of1f0O2n2001000010121000000pB2120i3P2FApB213Pi3Q<CEIL_RANGE__pB213Qo").
Qed.
End FASTFACTS.
End WithCeiling0.
End RMalloc_fp.


Module RF_malloc_enf.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_join.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AzKit.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join.F_malloc_enf OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AzKit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_get_meta OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma renf_glue_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw iw rav s0v s1v s2v s3v s4v : word)
    F fc (m : mem) (st : mstate),
  rw_cells psegs m RCTX (rctx_head_cells st) ->
  rw_cells psegs m RMLOCK [C4 (wz 0)] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  48 <= bv_unsigned sp ->
  0 <= c_mmap_counter (ctx st) < 2^32 ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v gw iw nw (wz (sxv (c_mmap_counter (ctx st)))) a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 renframe_entry) fc None m (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7 gw iw s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21444) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until st. intros CH LK FR SP48 CTR.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold RCTX, RMLOCK in *. unfold rctx_head_cells in CH.
  
  step. rewrite sx32_wz_sxv by lia.
  
  step. step.
  eapply evt_cut.
  { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 0x21450)) with (Z_to_bv 64 0x21450) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  
  do 12 step.
  apply evt_done. unfold renframe_entry. reflexivity.
Qed.


Definition ruser_zero (st' : mstate) (m' : mem) (p : aptr) (n : Z) : Prop :=
  forall r o, (s_regions st') !! (fst p) = Some r -> snd p <= o < snd p + n -> bytes_at psegs m' (r_base r + o) [b8 0].


Definition renf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (o m0 : mem) (C : Z -> Prop) (st1 : mstate) (g b : aptr) (idx n : Z)
    (r : mstate * optr) (ms' : machine_state) : Prop :=
  exists st' p t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    r = (st', Some p)
    /\ ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (conc st' p)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m' /\ ticks_ok st' /\ rpres_except C m0 m'
    /\ enf_leaf o st1 g b idx n st' p
    /\ (az_meta (get_meta_rec st1 g) -> ruser_zero st' m' p n).


Lemma renf_implT :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' ra s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32)
         (o m0 m1 : mem) (s : PState) (st1 : mstate) (g b : aptr) (r : region) (idx n lo : Z) (C : Z -> Prop),
  let mr := get_meta_rec st1 g in
  let stride := get_stride mr in
  let ctr := c_mmap_counter (ctx st1) in
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 ->
  mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -48) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 48 ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rpres_except C m0 m1 -> (forall a, lo <= a < bv_unsigned sp -> C a) ->
  (forall a, r_base r + snd b + 16 + stride * idx - 4 <= a < r_base r + snd b + 16 + stride * idx + stride - 4 -> C a) ->
  0 <= ctr < 2^32 ->
  slot_ok st1 g b r idx n ->
  rimplT o (enframe_full st1 g idx n ctr (fun st2 p => ret (havoc p n st2, Some p))) s
        (fun res s' ms' => s' = s /\ renf_post ra sp gp tp s0v s1v s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 F fc lo o m0 C st1 g b idx n res ms')
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                 a0 a1 a2 a3 a4 a5 a6 a7 (pw st1 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x21444) fc None m1 (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until C. intros mr stride ctr MR TK UA MI ST CLO LO FR PE CST CSL CTR SO.
  destruct SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0 NS NOGRP HDR0 Q16 SSL MSL AVr FRr FBr MPL SCr AZr].
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16, AVr, FRr, FBr, MPL, SCr.
  fold stride in SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16.
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  clear SPAN. rename SPAN1 into SPAN.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in CLO; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  destruct (rslot_facts st1 m1 o g b r idx MR UA Hr Hk B0 ltac:(lia) SPAN S16 B16 SMOD HDR0)
    as (x3 & x2 & x1 & WRs & Y & E3 & E2 & E1 & CB & R4 & PEND & RC & RI1).
  fold mr in WRs, Y, E3, E2, E1, PEND. fold stride in WRs, Y, E3, E2, E1, PEND.
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & GRG).
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC, GC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  set (G := conc st1 g) in *.
  pose proof (GDJ (fst b) r Hr Hk) as GR.
  change (get_meta_rec st1 g) with mr in MM. unfold meta_cells in MM. rewrite Hmem in MM.
  unfold pw at 3 in MM. cbn [oconc] in MM. unfold meta_word in MM.
  set (B := conc st1 b) in *.
  pose proof (byte_range x3) as X3. pose proof (byte_range x2) as X2. pose proof (byte_range x1) as X1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  
  pose proof (bytes_at_read psegs m1 _ _ 0 1 Y ltac:(lia) ltac:(cbn; lia)) as RD4. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD4.
  pose proof (bytes_at_read psegs m1 _ _ 1 1 Y ltac:(lia) ltac:(cbn; lia)) as RD3. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD3.
  pose proof (bytes_at_read psegs m1 _ _ 2 2 Y ltac:(lia) ltac:(cbn; lia)) as RD2. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD2.
  rewrite Z.add_0_r in RD4.
  replace (B + 16 + stride * idx - 4 + 1) with (B + 16 + stride * idx - 3) in RD3 by lia.
  replace (B + 16 + stride * idx - 4 + 2) with (B + 16 + stride * idx - 2) in RD2 by lia.
  rewrite <- (le2_lohi (bv_unsigned x2) (bv_unsigned x1)) in RD2 by lia.
  
  unfold enframe_full, enframe_read_off. change (get_meta_rec st1 g) with mr. fold stride. cbv zeta.
  assert (Hp0 : slot_start' mr idx = (fst b, snd b + (16 + stride * idx))).
  { unfold slot_start'. rewrite Hmem. cbn [default from_option id]. unfold aadd, UNIT. cbn [fst snd]. fold stride. reflexivity. }
  rewrite Hp0. unfold aadd. cbn [fst snd].
  apply rimplT_rd8. rewrite E3.
  change ((stride - IB - n) / UNIT) with ((stride - 4 - n) / 16). set (slack := (stride - 4 - n) / 16).
  set (K := fun off : Z => let '(st2, p) := enframe_at st1 g idx n off in @ret (mstate * optr) (havoc p n st2, Some p)).
  set (off0 := if bv_unsigned x3 =? 0 then Z.land ctr 255 else Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255).
  set (off := fold_off off0 slack).
  assert (OFF0 : 0 <= off0 < 256).
  { subst off0. destruct (bv_unsigned x3 =? 0).
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (SL0 : 0 <= slack) by (subst slack; apply Z.div_pos; lia).
  pose proof (fold_off_le_slack off0 slack OFF0 SL0) as OFF. fold off in OFF.
  assert (FIT : 16 * off + n + 4 <= stride) by (subst slack; Z.div_mod_to_equations; lia).
  match goal with |- rimplT _ _ _ ?Q ?ms => 
  assert (GOAL : rimplT o (K off) s Q ms) end.
  2:{ assert (OFFa : bv_unsigned x3 = 0 -> fold_off (Z.land ctr 255) slack = off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_eq _ _) E0). reflexivity. }
      assert (OFFb : bv_unsigned x3 <> 0 -> fold_off (Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255) slack = off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      clearbody off.
      destruct (Z.eqb_spec (bv_unsigned x3) 0) as [E0|NE0]; cbn [negb].
      - rewrite (OFFa E0). exact GOAL.
      - apply rimplT_rd16. unfold aadd; cbn [fst snd]. rewrite E2, E1. rewrite (OFFb NE0). exact GOAL. }
  subst K. cbv beta. rewrite surj_pair_let. apply rimplT_ret.
  
  pose proof MR as (WF' & CX & GL & _). destruct GL as (LK & _). destruct CX as (CH & _).
  eapply evt_cut.
  { eapply (renf_glue_walk sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' (Z_to_bv 64 n) (pw st1 (Some g)) (wz idx) ra s0v s1v s2v s3v s4v F fc m1 st1);
      [exact CH| exact LK| exact FR| lia| exact CTR]. }
  intros ms' ->.
  unfold renframe_entry.
  eapply evt_mono.
  { eapply (renframe_walk ra sp gp tp t0 t1 t2 s0v s1v a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (pw st1 (Some g)) (Z_to_bv 64 n)
              (pw st1 (m_prev mr)) (pw st1 (m_next mr)) F fc m1 B stride n idx ctr (m_avail mr) (m_freed mr)
              (m_last_idx mr) (m_freeable mr) (m_sizeclass mr) (m_maplen mr) (bv_unsigned x3) (bv_unsigned x2 + 256 * bv_unsigned x1)).
    all: lazymatch goal with
         | |- rw_cells _ _ (bv_unsigned (pw _ _)) _ => unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia; exact MM
         | |- mem_inv _ _ => exact MI
         | |- wr_at _ _ _ _ => exact WRs
         | |- ov_read_bytes _ _ _ 2 = _ => exact RD2
         | |- ov_read_bytes _ _ _ _ = Some [b8 0] => exact RD4
         | |- ov_read_bytes _ _ _ _ = _ => exact RD3
         | |- bv_unsigned (Z_to_bv 64 _) = _ => apply unsigned_lit; lia
         | |- _ => idtac end.
    all: try (unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia).
    all: try lia.
    - subst stride. unfold get_stride, UNIT. reflexivity.
    - intros off' O1 O2. pose proof (Q16 off' O1 O2). lia. }
  
  intros ms' PO. cbv beta in PO. unfold ren3_post in PO.
  destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & m' & -> & EM & MI').
  split; [reflexivity|].
  fold slack in EM. fold off0 in EM. fold off in EM. fold slack off0 off.
  set (res := enframe_at st1 g idx n off) in *.
  
  assert (S31n : stride - 4 - n < 2^31) by lia.
  destruct (renframe_mrep st1 m1 g b r idx n off MR TK Hmem Hr Hk B0 ltac:(clear -IDX LI32; lia) ltac:(unfold stride, mr in SPAN; clear -SPAN S16; lia) S16 S31n NOGRP (proj1 OFF) N0 FIT (Q16 off (proj1 OFF) FIT))
    as (MRr & TKr & CONCr & FSTr & SNDr).
  fold stride B res in MRr, TKr, CONCr, FSTr, SNDr.
  change (conc st1 b) with B in MRr, CONCr. change (get_stride (get_meta_rec st1 g)) with stride in MRr, CONCr, SNDr.
  fold res in MRr, TKr, CONCr, FSTr, SNDr.
  set (P0 := B + 16 + stride * idx) in *.
  rewrite <- EM in MRr.
  destruct (rmrep_havoc (fst res) m' (snd res) n MRr TKr) as [MR' TK'].
  
  assert (PE0 : rpres_except (fun a => P0 - 4 <= a < P0 + stride - 4) m1 m').
  { rewrite EM. apply (rpres_enframe _ m1 m1 P0 stride off n idx B (rpres_except_refl _ _) (proj1 OFF) N0 FIT); [unfold P0; lia| unfold P0; lia|].
    intros x Hx. exact Hx. }
  assert (ST' : stk psegs m' lo (bv_unsigned sp + -48)).
  { eapply rpres_except_stk; [exact PE0| exact ST|]. intros a Ha. cbv beta. unfold P0. lia. }
  assert (FR' : rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra]).
  { eapply rpres_except_rw_cells; [exact PE0| exact FR|]. cbn [cells_size csize Nat.add Z.of_nat]. intros a Ha. cbv beta. unfold P0. lia. }
  release_frame FR' ST' (bv_unsigned sp).
  unfold renf_post. exists (havoc (snd res) n (fst res)), (snd res). do 14 eexists. exists m'.
  split; [reflexivity|].
  split. { unfold wz. rewrite conc_havoc. rewrite <- CONCr. unfold res. rewrite conc_enframe_at. reflexivity. }
  split; [exact MI'|]. split; [exact ST'|]. split; [exact MR'|]. split; [exact TK'|].
  split.
  { rewrite EM. apply (rpres_enframe C m0 m1 _ stride off n idx B PE (proj1 OFF) N0 FIT); [unfold B; lia| unfold B; lia|].
    intros x Hx. apply CSL. unfold B in Hx. lia. }
  split.
  { exists off. split; [exact (proj1 OFF)|]. split; [exact FIT|].
    split. { clear - FSTr SNDr. destruct (snd res) as [p1 p2]. cbn [fst snd] in FSTr, SNDr. subst. reflexivity. }
    split; [reflexivity|]. split; [reflexivity|].
    unfold off, off0, slack, enf_off0. fold mr. fold stride. rewrite E3, E2, E1. reflexivity. }
  
  intros AZ r' oz Hr' Hoz.
  assert (ERG : s_regions (fst res) = s_regions st1).
  { change (s_regions (strip (fst res)) = s_regions (strip st1)). unfold res. rewrite strip_enframe_at. reflexivity. }
  assert (ERH : s_regions (havoc (snd res) n (fst res)) = s_regions st1).
  { change (s_regions (strip (havoc (snd res) n (fst res))) = s_regions (strip st1)). rewrite strip_havoc. unfold res. rewrite strip_enframe_at. reflexivity. }
  rewrite ERH, FSTr, Hr in Hr'. inversion Hr'; subst r'. clear Hr'. rewrite SNDr in Hoz.
  pose proof MRr as (_ & _ & _ & _ & _ & SHr).
  destruct (SHr (fst b) r ltac:(rewrite ERG; exact Hr) Hk) as [_ HBz].
  refine (proj1 (HBz oz 0 _ _)).
  - clear - SPAN B0 SK Hoz FIT N0 OFF. lia.
  - unfold res. unfold stride, mr in Hoz, FIT.
    rewrite (enframe_at_read_user st1 g idx n off b oz Hmem (proj1 OFF) N0 FIT Hoz).
    apply AZr; [exact AZ|]. clear - Hoz FIT OFF N0. lia.
Qed.
End WithCeiling0.
End RF_malloc_enf.


Module RAllocSlot_iface.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp.
Import ListNotations.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RAS_STACK (sc : Z) : Z := 288 + 144 * Z.max 0 (27 - sc).

Lemma RAS_STACK_ge sc : 288 <= RAS_STACK sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold RAS_STACK. lia. Qed.
Lemma RAS_STACK_le sc : 0 <= sc -> RAS_STACK sc <= 4176.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold RAS_STACK. lia. Qed.
Lemma RAS_STACK_mono a b : a <= b -> RAS_STACK b <= RAS_STACK a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold RAS_STACK. lia. Qed.
Lemma RAS_STACK_nest sc j : sc < j -> j <= 26 -> RAS_STACK j + 144 <= RAS_STACK sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold RAS_STACK. lia. Qed.



Definition ras_post (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (o m : mem) (st0 st : mstate) (s : PState) (lo sc req : Z)
    (st1 : mstate) (idx : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv'] /\ rauxv_ok m' (bv_unsigned sp)
    /\ rmrep st1 m' /\ ticks_ok st1 /\ unk_agree st1 o m'
    /\ rpres_except (rmalloc_fp st0 st1 lo (bv_unsigned sp)) m m'
    /\ mrel st st1 /\ brk_link_ps st1 s'
    /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ as_inv st0 st st1 sc idx
    /\ 0 <= c_mmap_counter (ctx st1) < 2^32
    /\ (idx = -1
        \/ (0 <= idx /\ exists g b r, active st1 sc = Some g /\ slot_ok st1 g b r idx req
              /\ (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx - 4 <= a
                           < r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx + get_stride (get_meta_rec st1 g) - 4 ->
                    rmalloc_fp st0 st1 lo (bv_unsigned sp) a)
              
              /\ (s_regions st0 = ∅ -> rdv pans_mem o st1 (fst b, snd b + (16 + get_stride (get_meta_rec st1 g) * idx) + -3) = 0))).

Definition ralloc_slot_stmt (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop)
                           (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop) : Prop :=
  forall (fuel : nat) (R : Type) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st0 st : mstate) (lo sc req : Z) (errv : word),
  as_pre st0 st sc req fuel ->
  rmrep st m -> ticks_ok st -> unk_agree st o m -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RAS_STACK sc ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  tp = Z_to_bv 64 RATP ->
  a0 = Z_to_bv 64 sc -> a1 = Z_to_bv 64 req ->
  (forall st1 idx s' ms',
     ras_post as_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc o m st0 st s lo sc req st1 idx s' ms' ->
     rimplT o (k st1 idx) s' Q ms') ->
  rimplT o (alloc_slot full_lay fuel st sc req k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).
End WithCeiling0.
End RAllocSlot_iface.


Module RF_malloc_entry.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition rDB32 : Z := 125613361.   
Definition rdbi (k : Z) : Z := ((2 ^ k * rDB32) mod 2^32) / 2^27.

Lemma rdbi_range k : 0 <= rdbi k < 32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold rdbi. pose proof (Z.mod_pos_bound (2^k * rDB32) (2^32) ltac:(lia)). Z.div_mod_to_equations. nia. Qed.

Definition rdebruijn_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RDEBRUIJN 32 with Some bs => bs | None => [] end).

Lemma rdebruijn_ro : forall m, mem_inv psegs m -> ro_cells psegs m RDEBRUIJN [CB 32 rdebruijn_bytes].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute; reflexivity | unfold RDEBRUIJN; lia | unfold RDEBRUIJN; cbn; lia]. Qed.

Lemma rdebruijn_read : forall m k, mem_inv psegs m -> 0 <= k < 32 ->
  ov_read_bytes psegs m (wa (RDEBRUIJN + rdbi k)) 1 = Some [b8 k].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m k MI Hk.
  destruct (rdebruijn_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (rdbi_range k) as R.
  rewrite (bytes_at_read psegs m RDEBRUIJN rdebruijn_bytes (rdbi k) 1 B) by (cbn; lia).
  assert (Hn : exists n, k = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat k); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  Ltac solve_db := vm_compute; reflexivity.
  do 32 (destruct n as [|n]; [solve_db |]). lia.
Qed.


Lemma mul_srliw27 k : 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (2 ^ k * rDB32)))) 27) = rdbi k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hk. unfold rdbi.
  assert (P : 0 < 2 ^ k <= 2 ^ 31) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  rewrite unsigned_lit by (unfold rDB32; nia).
  change (bv_wrap 32 (2 ^ k * rDB32)) with ((2 ^ k * rDB32) mod 2^32).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (2 ^ k * rDB32) (2^32) ltac:(lia)).
  apply swrap32_small. Z.div_mod_to_equations. nia.
Qed.

Definition rclz_v4 (x : Z) : Z :=
  let v1 := Z.lor (Z.shiftr x 2) x in
  let v2 := Z.lor v1 (Z.shiftr x 1) in
  let w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1) in
  let w3 := Z.lor (Z.shiftr w2 4) w2 in
  Z.lor (Z.shiftr w3 8) w3.
Definition rclz_pow (x : Z) : Z := Z.land (rclz_v4 x + 1) (Z.lxor (rclz_v4 x) 18446744073709551615).
Definition rclz_fn (x : Z) : bool := (rclz_pow x =? 2 ^ Z.log2 x) && (rclz_v4 x <? 2 ^ 13).
Lemma rclz_check_true : forallb rclz_fn (zseq 11 8181) = true.
Proof. ltac2:(KReplay.run1 (kr_t_RF_malloc_small ()) [] "p%1p'2g0000p,4CE__O1g001Vp,4CE__O1g00C6g00QNS10g00QnS11O2g007RQ10g053Yg0074g0545g0567g009PS12g005mS13Q13g0047S14g004\S15O1O1O1O1Q12Q13Q14Q13Q14Q13Q13Q13Q13Q13Q13Q13Q13Q15O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3Q11O3di20<CEIL_RANGE__pB2120o").
Qed.
Lemma rclz_pow_eq x : 11 <= x < 8192 -> rclz_pow x = 2 ^ Z.log2 x /\ 0 <= rclz_v4 x < 2 ^ 13.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx. pose proof (forallb_zseq rclz_fn 11 8181 x rclz_check_true ltac:(lia) ltac:(lia)) as X. unfold rclz_fn in X.
  apply andb_prop in X. destruct X as [X1 X2].
  apply Z.eqb_eq in X1. apply Z.ltb_lt in X2. split; [exact X1| split; [|exact X2]].
  unfold rclz_v4. repeat first [apply Z.lor_nonneg; split | apply Z.shiftr_nonneg]; lia.
Qed.

Lemma lxor_4k_124 k : 3 <= k <= 12 -> Z.lxor (k * 4) 124 = 124 - 4 * k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Hk. assert (H : k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12) by lia.
  destruct H as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; reflexivity. Qed.

Lemma lor_even_1 a : 0 <= a -> Z.even a = true -> Z.lor a 1 = a + 1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ha He.
  assert (D : Z.land a 1 = 0). { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2. rewrite Zeven_mod in He. apply Z.eqb_eq in He. exact He. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D. reflexivity. Qed.

Definition rentry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 (size_to_class n)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x2132c) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma rmalloc_entry_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> 0 <= n < MMAP_THRESHOLD ->
  stk psegs m lo (bv_unsigned sp) -> 0x5b000 <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  rw_cells psegs m RNEED_LOCKS [C1 (b8 0)] ->
  evt psegs (rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rmalloc_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until n. intros HA N ST ILO LO MI NL. subst a0.
  pose proof (size_to_class_props n N) as (SCR & SFIT & LG). unfold MMAP_THRESHOLD in N.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold rmalloc_entry, RNEED_LOCKS in *.
  step. carve_frame 48%nat ST. step. step. step. step. step. step.
  
  step. step. step.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  clear K0.
  
  step. step. step. step. step.
  step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. }
  clear K1.
  
  step. step. step. step. step.
  rewrite (unsigned_lit (n + 3)), Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
  set (q := (n + 3) / 16) in *. assert (QR : 0 <= q < 8191) by (subst q; Z.div_mod_to_equations; lia).
  assert (STC : size_to_class n = stc_q q) by (apply size_to_class_q; lia).
  
  assert (LOCKJ : forall (a0' a1' a2' a3' : word) (sc : Z) (mj : mem),
    sc = size_to_class n ->
    mem_inv psegs mj -> rw_cells psegs mj (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk psegs mj lo (bv_unsigned sp + -48) ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m mj -> wmono psegs m mj -> rw_cells psegs mj 370459 [C1 (b8 0)] ->
    evt psegs (rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m n)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568) a0' a1' a2' a3' a4 a5 a6 a7
               s2 (Z_to_bv 64 77658) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x21314) fc None mj (seg_rom psegs))).
  { intros a0' a1' a2' a3' sc mj -> MIj FRj STj MUj WMj NLj.
    step. step. rewrite ?zxb_b8 by lia. step. if_cases KL; zify_cond KL. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in KL by lia. lia. }
    apply evt_done. unfold rentry_post, RMLOCK, RDEBRUIJN. do 5 eexists. split; [reflexivity|].
    split; [exact FRj|]. split; [exact STj|]. split; [exact MUj|]. split; [exact WMj| exact MIj]. }
  step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit n) in K2 by lia.
  - 
    apply LOCKJ; try assumption.
    rewrite STC. unfold stc_q. replace (q <? 10) with true by (symmetry; apply Z.ltb_lt; subst q; Z.div_mod_to_equations; lia). reflexivity.
  - 
    assert (Q10 : 10 <= q) by (subst q; Z.div_mod_to_equations; lia).
    step. rewrite ?(unsigned_lit q) by lia. set (x := q + 1) in *. assert (XR : 11 <= x < 8192) by lia.
    destruct (rclz_pow_eq x XR) as [PW RV4].
    
    step.
    step. rewrite (unsigned_lit x), srliw_small by lia.
    pose proof (shiftr_small 13 x 1 ltac:(lia) ltac:(lia)) as R1. pose proof (shiftr_small 13 x 2 ltac:(lia) ltac:(lia)) as R2.
    step. rewrite (unsigned_lit (Z.shiftr x 2)), (unsigned_lit x) by lia.
    set (v1 := Z.lor (Z.shiftr x 2) x). assert (RX : 0 <= x < 2 ^ 13) by lia. pose proof (lor_small 13 _ _ ltac:(lia) R2 RX) as RV1. fold v1 in RV1.
    step. rewrite (unsigned_lit x), srliw_small by lia.
    step.
    step. rewrite (unsigned_lit v1), (unsigned_lit (Z.shiftr x 1)) by lia.
    set (v2 := Z.lor v1 (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(lia) RV1 R1) as RV2. fold v2 in RV2.
    
    step. rewrite (unsigned_lit v2), srliw_small by lia. pose proof (shiftr_small 13 v2 2 RV2 ltac:(lia)) as R3.
    step. rewrite (unsigned_lit (Z.shiftr v2 2)), (unsigned_lit (Z.shiftr x 1)) by lia.
    set (w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(lia) R3 R1) as RW2. fold w2 in RW2.
    
    step. rewrite (unsigned_lit w2) by lia. pose proof (shiftr_small 13 w2 4 RW2 ltac:(lia)) as R4.
    step. rewrite (unsigned_lit (Z.shiftr w2 4)), (unsigned_lit w2) by lia.
    set (w3 := Z.lor (Z.shiftr w2 4) w2). pose proof (lor_small 13 _ _ ltac:(lia) R4 RW2) as RW3. fold w3 in RW3.
    
    step. rewrite (unsigned_lit w3) by lia. pose proof (shiftr_small 13 w3 8 RW3 ltac:(lia)) as R5.
    step. rewrite (unsigned_lit (Z.shiftr w3 8)), (unsigned_lit w3) by lia.
    set (w4 := Z.lor (Z.shiftr w3 8) w3). pose proof (lor_small 13 _ _ ltac:(lia) R5 RW3) as RW4. fold w4 in RW4.
    assert (EW4 : w4 = rclz_v4 x) by reflexivity.
    
    step. step. step.
    rewrite (unsigned_lit w4), Z.shiftl_mul_pow2 by lia. rewrite (unsigned_lit (w4 * 2 ^ 33)) by lia.
    replace ((w4 * 2 ^ 33) ≫ 49) with 0 by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
    rewrite (unsigned_lit 0), Z.lor_0_l by lia.
    
    step. step. rewrite (unsigned_lit w4) by lia.
    step. rewrite (unsigned_lit (w4 + 1)) by lia. rewrite (unsigned_lit (Z.lxor w4 18446744073709551615)) by (rewrite zb_lxor_ones by lia; lia).
    change (Z.land (w4 + 1) (Z.lxor w4 18446744073709551615)) with (rclz_pow x). rewrite PW.
    set (k := Z.log2 x) in *.
    assert (P2 : 0 < 2 ^ k < 2 ^ 13) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
    assert (EK : k = Z.log2 x) by reflexivity. clearbody k. clear PW RV4 EW4 RW4 R5 RW3 R4 RW2 R3 RV2 RV1 R1 R2. subst w4 w3 w2 v2 v1.
    assert (EX : x = q + 1) by reflexivity. clearbody x.
    assert (K13 : 3 <= k <= 12) by (apply LG; lia).
    
    step. rewrite (unsigned_lit (2 ^ k)) by lia. change 125613361 with rDB32.
    step. rewrite (mul_srliw27 k) by lia.
    pose proof (rdbi_range k) as DR.
    step. rewrite ?(unsigned_lit (rdbi k)) by lia.
    lazymatch goal with HI : mem_inv psegs ?mc |- _ => pose proof (rdebruijn_read mc k HI ltac:(lia)) as DBR; unfold RDEBRUIJN in DBR end.
    step. rewrite ?zxb_b8 by lia. clear DBR.
    
    step. step. step. rewrite (wz_unsigned k), Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    step.
    rewrite (unsigned_lit (k * 4)), lxor_4k_124 by lia.
    set (i := 4 * k - 4). assert (IR : 8 <= i <= 44) by lia.
    replace (124 - 4 * k) with (120 - i) by lia.
    assert (STQ : stc_q q = (let i1 := if size_class (i + 1) <? x then i + 2 else i in if size_class i1 <? x then i1 + 1 else i1)).
    { unfold stc_q. replace (q <? 10) with false by (symmetry; apply Z.ltb_ge; lia). rewrite <- EX, <- EK. reflexivity. }
    assert (IEV : Z.even i = true) by (subst i; rewrite Z.even_sub, Z.even_mul; reflexivity).
    clearbody i. clear EK.
    pose proof (size_class_range (i + 1) ltac:(lia)) as SR1.
    
    step. rewrite (unsigned_lit (120 - i)) by lia. replace (121 - (120 - i)) with (i + 1) by lia.
    step. rewrite (unsigned_lit (i + 1)), Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    step. step. replace (77690 + (i + 1) * 2) with (77690 + 2 * (i + 1)) by lia.
    lazymatch goal with HI : mem_inv psegs ?mc |- _ => pose proof (rsize_classes_read mc (i + 1) HI ltac:(lia)) as RS1; unfold RSIZE_CLASSES in RS1 end.
    
    step. rewrite ?zx16_wz by lia. clear RS1.
    
    assert (J1 : forall (i1 c : Z) (mj : mem),
      i1 = (if size_class (i + 1) <? x then i + 2 else i) -> c = i1 - i + 120 ->
      mem_inv psegs mj -> rw_cells psegs mj (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk psegs mj lo (bv_unsigned sp + -48) ->
      munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m mj -> wmono psegs m mj -> rw_cells psegs mj 370459 [C1 (b8 0)] ->
      evt psegs (rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m n)
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568)
                 (Z_to_bv 64 (120 - i)) (Z_to_bv 64 77690) (Z_to_bv 64 c) (Z_to_bv 64 (77690 + 2 * (i + 1))) a4 a5 a6 a7
                 s2 (Z_to_bv 64 77658) (Z_to_bv 64 q) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x212f8) fc None mj (seg_rom psegs))).
    { intros i1 c mj Hi1 Hc MIj FRj STj MUj WMj NLj.
      assert (I1R : 8 <= i1 <= 46 /\ Z.even i1 = true).
      { subst i1. destruct (size_class (i + 1) <? x); (split; [lia|]); rewrite ?Z.even_add, ?IEV; reflexivity. }
      destruct I1R as [I1R I1E].
      pose proof (size_class_range i1 ltac:(lia)) as SR2.
      
      step. rewrite (unsigned_lit c), (unsigned_lit (120 - i)) by lia. replace (c - (120 - i)) with i1 by lia.
      step. rewrite (unsigned_lit i1), Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
      step. replace (77690 + i1 * 2) with (77690 + 2 * i1) by lia.
      pose proof (rsize_classes_read mj i1 MIj ltac:(lia)) as RS2. unfold RSIZE_CLASSES in RS2.
      step. rewrite ?zx16_wz by lia. clear RS2.
      
      step. rewrite v_sltu_b2z, (unsigned_lit q), (wz_unsigned (size_class i1)) by lia.
      step. step.
      destruct (Z.ltb_spec q (size_class i1)) as [LT|GE]; cbn [Z.b2z].
      * rewrite (unsigned_lit 1), (unsigned_lit i1) by lia. change (Z.lxor 1 1) with 0. rewrite (unsigned_lit 0), Z.lor_0_r by lia.
        apply LOCKJ; try assumption. rewrite STC, STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      * rewrite (unsigned_lit 0), (unsigned_lit i1) by lia. change (Z.lxor 0 1) with 1. rewrite (unsigned_lit 1), (lor_even_1 i1 ltac:(lia) I1E) by lia.
        apply LOCKJ; try assumption. rewrite STC, STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    step. if_cases K3; zify_cond K3; rewrite ?(unsigned_lit q), ?(wz_unsigned (size_class (i + 1))) in K3 by lia.
    + 
      step. eapply J1; try eassumption; [reflexivity|]. replace (size_class (i + 1) <? x) with false by (symmetry; apply Z.ltb_ge; lia). lia.
    + 
      step. step. eapply J1; try eassumption; [reflexivity|]. replace (size_class (i + 1) <? x) with true by (symmetry; apply Z.ltb_lt; lia). lia.
Qed.


Definition rentry_big_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a1 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 131052) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x21194) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma rentry_big_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> MMAP_THRESHOLD <= n < 2^32 ->
  stk psegs m lo (bv_unsigned sp) -> 0x5b000 <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  evt psegs (rentry_big_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rmalloc_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until n. intros HA N ST ILO LO MI. subst a0. unfold MMAP_THRESHOLD in N.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold rmalloc_entry.
  step. carve_frame 48%nat ST. step. step. step. step. step. step.
  step. step. step.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  clear K0.
  step. step. step. step. step.
  step. if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. lia. }
  clear K1.
  apply evt_done. unfold rentry_big_post, RMLOCK. do 2 eexists. split; [reflexivity|].
  lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -48) _ |- _ => split; [exact H|] end.
  repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
Qed.
End WithCeiling0.
End RF_malloc_entry.


Module RF_malloc_join.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_join.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_join.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join.F_malloc_enf OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_enf OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RAllocSlot_iface.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.





From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition renf_hyp {R} (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (s : PState)
    (Q : R -> PState -> machine_state -> Prop)
    (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) : Prop :=
  forall (st2 : mstate) (g b : aptr) (r : region) (idx : Z) (m1 : mem) (s' : PState) (errv : word)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' : word),
    rmrep st2 m1 -> ticks_ok st2 -> unk_agree st2 o m1 -> mem_inv psegs m1 ->
    stk psegs m1 lo (bv_unsigned sp + -48) ->
    rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
    rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
    rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1 ->
    (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx - 4 <= a
                 < r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx + get_stride (get_meta_rec st2 g) - 4 ->
       rmalloc_fp st st2 lo (bv_unsigned sp) a) ->
    0 <= c_mmap_counter (ctx st2) < 2^32 ->
    slot_ok st2 g b r idx n ->
    (expo_cond st n -> rdv pans_mem o st2 (fst b, snd b + (16 + get_stride (get_meta_rec st2 g) * idx) + -3) = 0) ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    rimplT o (K st2 (Some (g, idx))) s' Q
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                   a0 a1 a2 a3 a4 a5 a6 a7 (pw st2 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21444) fc None m1 (seg_rom psegs)).


Definition rfail_hyp {R} (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (s : PState)
    (Q : R -> PState -> machine_state -> Prop)
    (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z) : Prop :=
  forall (st2 : mstate) (m1 : mem) (s' : PState) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    rmrep st2 m1 -> ticks_ok st2 -> mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp) ->
    rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
    rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1 ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    rimplT o (K st2 None) s' Q
          (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc ra) fc None m1 (seg_rom psegs)).




Lemma rmalloc_fp_cases st st2 lo sp m0 m2 a :
  rmrep st m0 -> rmrep st2 m2 -> rmalloc_fp st st2 lo sp a ->
  lo <= a < sp \/ a < alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (WF & _) (WF2 & _) H. pose proof WF as (_ & WR & _). pose proof WF2 as (_ & WR2 & _).
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC _]]]]].
  - left; exact H.
  - right. rewrite unsigned_lit in H by lia. lia.
  - right. unfold RCTX in H. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - right. destruct (WR (fst b) r Hr) as (_ & _ & _ & RC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - right. destruct (WR (fst b) r Hr) as (_ & _ & _ & RC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - right. unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in FC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
Qed.

Lemma rframe_after_call st st2 lo sp' m0 m m' m2 A cs :
  rmrep st m0 -> rmrep st2 m2 ->
  rpres_except (rmalloc_fp st st2 lo sp') m m' -> rw_cells psegs m A cs ->
  sp' <= A -> alloc_ceiling <= A -> rw_cells psegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MR0 MR2 PE H HA HC. eapply rpres_except_rw_cells; [exact PE| exact H|].
  intros a Ha Hfp. destruct (rmalloc_fp_cases st st2 lo sp' m0 m2 a MR0 MR2 Hfp); lia.
Qed.

Lemma rmalloc_fp_sp_mono st st2 lo sp1 sp2 a : sp1 <= sp2 -> rmalloc_fp st st2 lo sp1 a -> rmalloc_fp st st2 lo sp2 a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H [[X|X]|X]; [left; left; lia| left; right; exact X| right; exact X].
Qed.

Lemma rmalloc_fp_st_mono st sta stb lo sp a : mrel sta stb -> rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [HR _ _] H. eapply rmalloc_fp_mono; [exact HR| exact H]. Qed.

Lemma rmalloc_fp_image st st2 lo sp m0 m2 a :
  rmrep st m0 -> rmrep st2 m2 -> rmalloc_fp st st2 lo sp a -> alloc_ceiling <= lo ->
  0x28000 <= a < 0x5b000 -> RCTX <= a < RCTX + 928 \/ 0x3a3ec <= a < 0x3a3f0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (WF & _) (WF2 & _) H CLO HA. pose proof WF as (_ & WR & _). pose proof WF2 as (_ & WR2 & _).
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (IMG : forall P : Prop, (forall rid r, (s_regions st) !! rid = Some r -> r_base r <= a < r_base r + round_up_pg (r_len r) -> P)
                 /\ (forall rid r, (s_regions st2) !! rid = Some r -> r_base r <= a < r_base r + round_up_pg (r_len r) -> P)).
  { intros P. split; intros rid r Hr Ha.
    - destruct (WR rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint2 _ _ RF ltac:(lia)) as [D1 D2]. exfalso. lia.
    - destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint2 _ _ RF ltac:(lia)) as [D1 D2]. exfalso. lia. }
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC FR]]]]].
  - exfalso. lia.
  - right. rewrite unsigned_lit in H by lia. lia.
  - left. exact H.
  - pose proof (lr_lo_ge r). apply (proj2 (IMG _) rid r Hr ltac:(lia)).
  - pose proof (lr_lo_ge r). apply (proj2 (IMG _) rid r Hr ltac:(lia)).
  - apply (proj1 (IMG _) (fst b) r Hr Ha).
  - apply (proj1 (IMG _) (fst b) r Hr Ha).
  - 
    exfalso. pose proof WF as (RS & _). pose proof (rfresh_image st a (conj FC FR) RS). lia.
Qed.

Lemma rauxv_ok_malloc_fp st st2 lo sp m0 m2 m m' B :
  rmrep st m0 -> rmrep st2 m2 -> rauxv_ok m B -> rpres_except (rmalloc_fp st st2 lo sp) m m' ->
  alloc_ceiling <= lo -> sp <= B -> rauxv_ok m' B.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MR0 MR2 AUX PE CLO SB. eapply rauxv_ok_pres; [exact AUX| exact PE| |].
  - intros a Ha Hfp. destruct (rmalloc_fp_cases st st2 lo sp m0 m2 a MR0 MR2 Hfp); [lia|].
    destruct AUX as (av & vs & r & rnd & _ & _ & _ & HH). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - intros a Ha Hfp. unfold RAUXV_CELL, RLIBC in Ha.
    destruct (rmalloc_fp_image st st2 lo sp m0 m2 a MR0 MR2 Hfp CLO ltac:(lia)) as [X|X]; unfold RCTX in X; lia.
Qed.
End WithCeiling0.
End RF_malloc_join.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_get_meta OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_enf OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RAllocSlot_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_join.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.




From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition rcoarse_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) (st : mstate) (n sc' : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                  (pw st (active st sc')) (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213e8) fc None m (seg_rom psegs)
    /\ a0 = wz (sxv (match active st sc' with Some g => m_avail (get_meta_rec st g) | None => 0 end)).

Section COARSE.
Variables (st : mstate) (LB : list block) (m1 : mem) (t : N).
Let st1 := set_tick t st.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR : rmrep st1 m1.
Hypothesis MI : mem_inv psegs m1.

Lemma ractive_ptr_facts sc g : active st sc = Some g -> 0 < conc st1 g /\ conc st1 g + 40 <= alloc_ceiling /\ meta_slot st1 g
  /\ (exists b, m_mem (get_meta_rec st g) = Some b)
  /\ 0 <= m_avail (get_meta_rec st g) < 2^32 /\ 0 <= m_freed (get_meta_rec st g) < 2^32
  /\ 0 <= m_last_idx (get_meta_rec st g) + 32 * m_freeable (get_meta_rec st g) + 64 * m_sizeclass (get_meta_rec st g) + 4096 * m_maplen (get_meta_rec st g) < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros ACT.
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  destruct (FA sc g ACT) as (SC48 & GSC & NN).
  destruct (m_mem (get_meta_rec st g)) as [b|] eqn:Hm; [|congruence].
  pose proof (mf_gmeta _ _ MF) as FG. change (fact_gmeta (strip st)) with (fact_gmeta st) in FG.
  specialize (FG g b Hm). cbv zeta in FG. destruct FG as (MSL & AV & FR & LI & FB & SC & ML & _).
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (_ & G0 & GC & _).
  split; [exact G0|]. split; [exact GC|]. split; [exact MSL|]. split; [exists b; reflexivity|]. split; [exact AV|]. split; [exact FR|].
  pose proof (mf_maplen _ _ MF g b Hm) as MP. change (get_meta_rec (strip st) g) with (get_meta_rec st g) in MP. lia.
Qed.

Ltac fin_coarse := apply evt_done; unfold rcoarse_post; do 4 eexists; split; [reflexivity|].

Lemma rcoarse_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word) F fc (n sc : Z),
  0 <= sc < 48 -> (sc < 32 -> 0 <= Z.lor sc 1 < 48) ->
  evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n (coarse_sc st sc))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2132c) fc None m1 (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until sc. intros SC48 SC1.
  pose proof MR as (WF & (CXH & CXA & CXU & _) & (ML & NL & _) & _).
  pose proof (mf_usage _ _ MF) as FU. change (fact_usage (strip st)) with (fact_usage st) in FU.
  unfold RNEED_LOCKS, RCTX, RMLOCK, RDEBRUIJN in *. unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  step. rewrite sextw_small by lia. step. rewrite (unsigned_lit sc), Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. step.
  pose proof (actives_nth st1 sc ltac:(lia)) as NTH. change (active st1 sc) with (active st sc) in NTH.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (u64arr_read psegs mc _ (actives st1) sc _ (wa (370576 + 80 + 8 * sc)) CXA NTH ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
  step.
  
  assert (J40 : forall (a0' a1' a2' a3' : word) (sc' : Z), 0 <= sc' < 48 ->
    evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568) a0' a1' a2' a3' a4 a5 a6 a7
               (pw st1 (active st sc')) (Z_to_bv 64 77658) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213d8) fc None m1 (seg_rom psegs))).
  { intros a0' a1' a2' a3' sc' SC'.
    destruct (active st sc') as [g|] eqn:ACT'.
    - destruct (ractive_ptr_facts sc' g ACT') as (G0 & GC & MSL & _ & AV & FR & MW). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in GC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
      pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & _).
      change (get_meta_rec st1 g) with (get_meta_rec st g) in MM. unfold meta_cells, meta_word in MM.
      unfold pw. cbn [oconc]. set (gw := wz (conc st1 g)) in *.
      assert (HG : bv_unsigned gw = conc st1 g) by (subst gw; apply wz_unsigned; lia).
      rewrite <- HG in MM.
      step. if_cases K; zify_cond K. { exfalso. rewrite HG in K. lia. }
      step. rewrite (sx32_wz_sxv (m_avail (get_meta_rec st g))) by lia. step.
      apply evt_done. unfold rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists. split; [subst gw; reflexivity| reflexivity].
    - unfold pw. cbn [oconc].
      step. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K by lia. lia. }
      step.
      apply evt_done. unfold rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists. split; [reflexivity| reflexivity]. }
  
  assert (J4c : forall (a0' a1' a2' a3' : word) (sc' : Z), active st sc' = None ->
    evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568) a0' a1' a2' a3' a4 a5 a6 a7
               (Z_to_bv 64 0) (Z_to_bv 64 77658) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213e4) fc None m1 (seg_rom psegs))).
  { intros a0' a1' a2' a3' sc' ACT'. step.
    apply evt_done. unfold rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists. split; [reflexivity| reflexivity]. }
  
  assert (J2c : forall (a1' a2' a3' s4' : word) (sc' : Z), 0 <= sc' < 48 ->
    evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568) (Z_to_bv 64 sc') a1' a2' a3' a4 a5 a6 a7
               (Z_to_bv 64 0) (Z_to_bv 64 77658) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213c4) fc None m1 (seg_rom psegs))).
  { intros a1' a2' a3' s4' sc' SC'.
    step. rewrite sextw_small by lia. step. rewrite (unsigned_lit sc'), Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. step.
    pose proof (actives_nth st1 sc' ltac:(lia)) as NTH'. change (active st1 sc') with (active st sc') in NTH'.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (u64arr_read psegs mc _ (actives st1) sc' _ (wa (370576 + 80 + 8 * sc')) CXA NTH' ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD' end.
    step. step. apply J40. exact SC'. }
  
  step.
  destruct (active st sc) as [g|] eqn:ACT.
  - 
    destruct (ractive_ptr_facts sc g ACT) as (G0 & GC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in GC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    unfold pw. cbn [oconc].
    if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. }
    clear K1.
    replace (coarse_sc st sc) with sc by (unfold coarse_sc; rewrite ACT; reflexivity).
    change (wz (conc st1 g)) with (pw st1 (Some g)). rewrite <- ACT. apply J40. exact SC48.
  - 
    unfold pw. cbn [oconc].
    if_cases K1; zify_cond K1. { exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. }
    clear K1.
    assert (CS : forall b : bool, (4 <=? sc) && (sc <? 32) && negb (sc =? 6) && Z.even sc && (usage st sc =? 0) = b ->
              coarse_sc st sc = if b then
                (let usage1 := usage st (Z.lor sc 1) in
                 let usage1 := match active st (Z.lor sc 1) with
                    | None => usage1 + 3
                    | Some _ => let ar := get_meta_rec st (default (0%N,-1) (active st (Z.lor sc 1))) in
                                if (m_avail ar =? 0) && (m_freed ar =? 0) then usage1 + 3 else usage1
                    end in
                 if usage1 <=? 12 then Z.lor sc 1 else sc) else sc).
    { intros b Hb. unfold coarse_sc. rewrite ACT, Hb. reflexivity. }
    
    step. step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit sc) in K2 by lia.
    + 
      rewrite (CS false) by (subst sc; reflexivity).
      change (wz 0) with (pw st1 None). rewrite <- ACT. apply J40. exact SC48.
    + 
      step. step. step. if_cases K3; zify_cond K3; rewrite (swrap32_small (sc + -4)), land_ones64 in K3 by lia.
      * 
        rewrite (CS false). 2:{ destruct (Z.lt_ge_cases sc 4); [replace (4 <=? sc) with false by (symmetry; apply Z.leb_gt; lia); reflexivity|].
             replace (sc <? 32) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia). destruct (4 <=? sc); reflexivity. }
        change (wz 0) with (pw st1 None). rewrite <- ACT. apply J40. exact SC48.
      * assert (SC432 : 4 <= sc < 32) by (Z.div_mod_to_equations; lia). clear K3. rename K2 into NE6.
        
        step. step. if_cases K4; zify_cond K4; rewrite ?(unsigned_lit sc) in K4 by lia.
        -- 
           rewrite (CS false).
           2:{ replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia). replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
               replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia).
               destruct (Z.even sc) eqn:EV; [|reflexivity]. exfalso. apply K4. apply (proj2 (land_1_even sc)). exact EV. }
           step. step. apply J4c. exact ACT.
        -- pose proof (proj1 (land_1_even sc) K4) as EV.
           
           pose proof (usages_nth st1 sc ltac:(lia)) as NTHU. change (usage st1 sc) with (usage st sc) in NTHU.
           lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
             pose proof (u64arr_read psegs mc _ (usages st1) sc _ (wa (370576 + 464 + 8 * sc)) CXU NTHU ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU end.
           step. pose proof (FU sc) as FUsc.
           step. if_cases K6; zify_cond K6; rewrite ?wz_unsigned in K6 by lia.
           ** 
              assert (COND : (4 <=? sc) && (sc <? 32) && negb (sc =? 6) && Z.even sc && (usage st sc =? 0) = true).
              { replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia).
                replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
                replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia).
                rewrite EV. replace (usage st sc =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
              specialize (SC1 ltac:(lia)). set (sc1 := Z.lor sc 1) in *.
              
              step. rewrite (unsigned_lit sc) by lia. fold sc1.
              step. rewrite sextw_small by lia. step. rewrite (unsigned_lit sc1), Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. step.
              pose proof (actives_nth st1 sc1 ltac:(lia)) as NTH1. change (active st1 sc1) with (active st sc1) in NTH1.
              lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
                pose proof (u64arr_read psegs mc _ (actives st1) sc1 _ (wa (370576 + 80 + 8 * sc1)) CXA NTH1 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD1 end.
              step.
              pose proof (usages_nth st1 sc1 ltac:(lia)) as NTHU1. change (usage st1 sc1) with (usage st sc1) in NTHU1.
              lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
                pose proof (u64arr_read psegs mc _ (usages st1) sc1 _ (wa (370576 + 464 + 8 * sc1)) CXU NTHU1 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU1 end.
              step. pose proof (FU sc1) as FU1.
              
              set (u1 := match active st sc1 with
                         | None => usage st sc1 + 3
                         | Some _ => let ar := get_meta_rec st (default (0%N,-1) (active st sc1)) in
                                     if (m_avail ar =? 0) && (m_freed ar =? 0) then usage st sc1 + 3 else usage st sc1 end).
              assert (U1 : 0 <= u1 < 2^61).
              { unfold u1. destruct (active st sc1); [match goal with |- context [if ?c then _ else _] => destruct c end|]; lia. }
              assert (CS1 : coarse_sc st sc = if u1 <=? 12 then sc1 else sc).
              { rewrite (CS true COND). reflexivity. }
              clear CS.
              assert (J20 : forall (a2' a3' : word),
                evt psegs (rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n (coarse_sc st sc))
                  (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 370568) (Z_to_bv 64 sc1) (wz u1) a2' a3' a4 a5 a6 a7
                           (Z_to_bv 64 0) (Z_to_bv 64 77658) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213b8) fc None m1 (seg_rom psegs))).
              { intros a2' a3'. step. step. if_cases K9; zify_cond K9; rewrite ?wz_unsigned, ?unsigned_lit in K9 by lia.
                - 
                  rewrite CS1. replace (u1 <=? 12) with true by (symmetry; apply Z.leb_le; lia). apply J2c. exact SC1.
                - 
                  step. rewrite CS1. replace (u1 <=? 12) with false by (symmetry; apply Z.leb_gt; lia). apply J2c. exact SC48. }
              change (Z_to_bv 64 0) with (wz 0).
              destruct (active st sc1) as [g1|] eqn:ACT1.
              +++ 
                  destruct (ractive_ptr_facts sc1 g1 ACT1) as (G10 & G1C & MSL1 & _ & AV1 & FR1 & MW1). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in G1C; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
                  pose proof (rmeta_chunk_facts st1 m1 g1 MR MSL1) as (MM1 & _).
                  change (get_meta_rec st1 g1) with (get_meta_rec st g1) in MM1. unfold meta_cells, meta_word in MM1.
                  unfold pw. cbn [oconc]. set (gw := wz (conc st1 g1)) in *.
                  assert (HG : bv_unsigned gw = conc st1 g1) by (subst gw; apply wz_unsigned; lia).
                  rewrite <- HG in MM1.
                  step. if_cases K7; zify_cond K7. { exfalso. rewrite HG in K7. lia. } clear K7.
                  cbn [default from_option id] in u1.
                  
                  step. rewrite (sx32_wz_sxv (m_avail (get_meta_rec st g1))) by lia.
                  pose proof (sxv_range (m_avail (get_meta_rec st g1))) as RA1.
                  step. if_cases K8; zify_cond K8; rewrite ?wz_unsigned in K8 by lia.
                  *** 
                      assert (NA : m_avail (get_meta_rec st g1) <> 0) by (intros E; rewrite E in K8; apply K8; reflexivity).
                      replace (wz (usage st sc1)) with (wz u1).
                      2:{ unfold u1. replace (m_avail (get_meta_rec st g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact NA). reflexivity. }
                      apply J20.
                  *** apply (proj1 (sxv_zero (m_avail (get_meta_rec st g1)) ltac:(lia))) in K8.
                      
                      step. rewrite (sx32_wz_sxv (m_freed (get_meta_rec st g1))) by lia.
                      pose proof (sxv_range (m_freed (get_meta_rec st g1))) as RF1.
                      step. if_cases K9; zify_cond K9; rewrite ?wz_unsigned in K9 by lia.
                      ---- assert (NF : m_freed (get_meta_rec st g1) <> 0) by (intros E; rewrite E in K9; apply K9; reflexivity).
                           replace (wz (usage st sc1)) with (wz u1).
                           2:{ unfold u1. rewrite K8. replace (m_freed (get_meta_rec st g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact NF). reflexivity. }
                           apply J20.
                      ---- apply (proj1 (sxv_zero (m_freed (get_meta_rec st g1)) ltac:(lia))) in K9.
                           
                           step. rewrite (wz_unsigned (usage st sc1)) by lia.
                           replace (Z_to_bv 64 (usage st sc1 + 3)) with (wz u1).
                           2:{ unfold u1. rewrite K8, K9. reflexivity. }
                           apply J20.
              +++ 
                  unfold pw. cbn [oconc].
                  step. if_cases K7; zify_cond K7. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K7 by lia. lia. } clear K7.
                  step. rewrite (wz_unsigned (usage st sc1)) by lia.
                  replace (Z_to_bv 64 (usage st sc1 + 3)) with (wz u1) by reflexivity.
                  apply J20.
           ** 
              rewrite (CS false).
              2:{ replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia). replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
                  replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia). rewrite EV.
                  replace (usage st sc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
              step. step. apply J4c. exact ACT.
Qed.
End COARSE.





End WithCeiling0.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          let E := fresh "EQ" m' in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:E;
          clear HB; try rename H' into H
        end
    end
  end.


Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma mul_srliw27_sxv k : 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (bv_unsigned (wz (sxv (2 ^ k))) * rDB32)))) 27) = rdbi k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hk. unfold rdbi. rewrite (wz_unsigned (sxv (2 ^ k))) by apply sxv_range.
  rewrite unsigned_lit_wrap. change (bv_wrap 32 ((sxv (2 ^ k) * rDB32) mod 2 ^ 64)) with (((sxv (2 ^ k) * rDB32) mod 2^64) mod 2^32).
  rewrite (mod_mod_pow2 _ 32 64) by lia. rewrite <- Z.mul_mod_idemp_l, sxv_mod32, Z.mul_mod_idemp_l by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (2 ^ k * rDB32) (2^32) ltac:(lia)).
  apply swrap32_small. Z.div_mod_to_equations. nia.
Qed.

Definition rfc_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v : word) (F : bvmap 5 word) (fc : bv 32)
   (m : word -> option byte) (G avail k : Z) (prev next memw : word) (freed mword : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                  gw (wz k) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x21444) fc None m3 (seg_rom psegs)
    /\ m3 = write_to_mem m (wa (G + 24)) (le4 (wz (avail - 2 ^ k)))
    /\ munch [(G + 24, G + 28)]%Z m m3 /\ wmono psegs m m3 /\ mem_inv psegs m3
    /\ rw_cells psegs m3 (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz (avail - 2 ^ k)); C4 (wz freed); C8 (wz mword)].


Lemma rfast_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw prev next memw : word) F fc m
    (G avail k freed mword : Z),
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  mem_inv psegs m -> (G + 40 <= 0x10000 \/ 0x5b000 <= G) ->
  0 < avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= mword < 2^64 ->
  0 <= k < 32 -> lowbit avail = 2 ^ k ->
  evt psegs (rfc_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v F fc m G avail k prev next memw freed mword)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz (sxv avail)) a1 a2 a3 a4 a5 a6 a7
               gw (Z_to_bv 64 RDEBRUIJN) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213e8) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until mword. intros HG MM MI GRES AV FRr MW HK LB.
  pose proof (munch_refl [(G + 24, G + 28)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  unfold RMLOCK, RDEBRUIJN in *.
  assert (P2 : 0 < 2 ^ k <= avail).
  { destruct (lowbit_nonzero avail ltac:(lia)) as (k' & Hk' & E & L). rewrite LB in E.
    apply Z.pow_inj_r in E; [|lia|lia|lia]. subst k'. split; [apply Z.pow_pos_nonneg; lia| exact L]. }
  assert (P32 : 2 ^ k < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  pose proof (sxv_range avail) as RA. pose proof (sxv_range (2 ^ k)) as RK.
  
  step. step. rewrite (Z.land_comm (bv_unsigned (wz (sxv avail)))). rewrite (negw_and_lowbit avail) by lia. rewrite LB.
  
  step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?wz_unsigned in K0 by assumption. pose proof (proj1 (sxv_zero (2 ^ k) ltac:(lia)) K0). lia. }
  clear K0.
  
  step. step. step. rewrite (Z.land_comm (bv_unsigned (wz (sxv avail)))). rewrite (negw_and_lowbit avail) by lia. rewrite LB.
  step. step. change 125613361 with rDB32.
  step. rewrite (mul_srliw27_sxv k) by lia.
  pose proof (rdbi_range k) as DR.
  
  step. rewrite ?(unsigned_lit (rdbi k)) by lia.
  lazymatch goal with HI : mem_inv psegs ?mc |- _ => pose proof (rdebruijn_read mc k HI ltac:(lia)) as DBR; unfold RDEBRUIJN in DBR end.
  step. rewrite ?zxb_b8 by lia. clear DBR.
  
  step. rewrite (wz_unsigned (sxv avail)), (wz_unsigned (sxv (2 ^ k))) by assumption.
  rewrite (swrap_word (sxv avail - sxv (2 ^ k))).
  
  step.
  lazymatch goal with H : rw_cells psegs ?mc (bv_unsigned gw) ?cs |- evt _ _ (MS _ _ _ _ _ ?mc' _) =>
    apply (rw_cells_congr psegs mc (bv_unsigned gw) cs
             [C8 prev; C8 next; C8 memw; C4 (wz (avail - 2 ^ k)); C4 (wz freed); C8 (wz mword)]) in H;
    [| cbn [cells_bytes cbytes]; rewrite (le4_avail_sub avail (2 ^ k)) by lia; reflexivity | reflexivity | cbn; tauto ]
  end.
  
  step.
  apply evt_done. unfold rfc_post.
  do 4 eexists.
  lazymatch goal with E : ?mx = write_to_mem m _ _ |- _ => exists mx end.
  split; [reflexivity|].
  split. { lazymatch goal with E : ?mx = write_to_mem m _ _ |- _ => rewrite E end.
           f_equal; [unfold wa; f_equal; lia | cbn [cbytes]; apply le4_avail_sub; lia]. }
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.


End WithCeiling1.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.


Section WithCeiling2. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rcore0_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw : word) F fc (m : mem),
  evt psegs (fun ms' => exists a1', ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz (sxv 0)) a1' a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21420) fc None m (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz (sxv 0)) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213e8) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros.
  step. step. rewrite (Z.land_comm (bv_unsigned (wz (sxv 0)))). rewrite (negw_and_lowbit 0) by lia. rewrite lowbit_0.
  step. if_cases KZ; zify_cond KZ. 2:{ exfalso. apply KZ. reflexivity. }
  apply evt_done. eexists. reflexivity.
Qed.




Section FASTCORE.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (o m0 : mem) (st : mstate) (LB : list block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t : N).
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48.
Hypothesis N0 : 0 <= n.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.

Let st1 := set_tick t st.

Lemma rfast_core_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' : word) (sc : Z) (g : aptr),
  let mr := get_meta_rec st g in
  let mask := m_avail mr in
  let first := lowbit mask in
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  active st sc = Some g -> 0 < mask -> n + 4 <= 16 * size_class sc ->
  rimplT o (K (upd_meta g (m_set_avail (mask - first)) st1) (Some (g, ctz32 first))) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) (wz (sxv mask)) a1 a2 a3 a4 a5 a6 a7
                 (pw st1 (Some g)) (Z_to_bv 64 RDEBRUIJN) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213e8) fc None m1 (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until g. intros mr mask first MR TK UA MI ST FR ERR AUX PE ACT AV NFIT.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in CLO; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  destruct (FA sc g ACT) as (SC48 & GSC & _). change (get_meta_rec st g) with mr in GSC.
  pose proof (mf_gmeta _ _ MF) as FG0.
  assert (AVr : 0 <= mask < 2^32 /\ 0 <= m_freed mr < 2^32 /\ 0 <= m_last_idx mr < 32 /\ 0 <= m_freeable mr < 2 /\ 0 <= m_sizeclass mr < 64 /\ 0 <= m_maplen mr < 2^19).
  { change (fact_gmeta (strip st)) with (fact_gmeta st) in FG0.
    destruct (m_mem mr) as [b|] eqn:Hm.
    - specialize (FG0 g b Hm). change (get_meta_rec st g) with mr in FG0. cbv zeta in FG0.
      destruct FG0 as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _). subst mask. clear - A1 A2 A3 A4 A5 A6 GSC SC48. lia.
    - exfalso. destruct (FA sc g ACT) as (_ & _ & NN). apply NN. exact Hm. }
  destruct AVr as (AVr & FRr & LIr & FBr & SCr & MPr).
  destruct (lowbit_facts mask ltac:(lia)) as (k & K32 & LBK). fold first in LBK.
  assert (P2k : 0 < 2 ^ k <= mask).
  { split; [apply Z.pow_pos_nonneg; lia|]. destruct (lowbit_pow2 mask AV) as (k' & _ & E' & LE'). unfold first, lowbit in LBK.
    rewrite LBK in E'. rewrite E'. exact LE'. }
  destruct (rfast_slot_ok st LB sc n g k t MF ACT AV ltac:(lia) LBK N0 NFIT) as (b & r & SO & SPANFP & _ & Hmem & Hr).
  fold mr st1 in SO. change (get_meta_rec st g) with mr in Hmem.
  pose proof (mf_ctx _ _ MF) as FC. change (fact_ctx (strip st)) with (fact_ctx st) in FC. destruct FC as (CTR & SEC & INI & _).
  
  assert (MSL : meta_slot st1 g) by (exact (so_mslot _ _ _ _ _ _ SO)).
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & (rid0 & r0 & Hr0 & Hk0 & GR0 & GR1)). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in GC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  set (G := conc st1 g) in *.
  change (get_meta_rec st1 g) with mr in MM. unfold meta_cells in MM. fold mask in MM. unfold meta_word in MM.
  
  riprefixT.
  eapply evt_mono.
  { eapply (rfast_walk sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' (Z_to_bv 64 n) (pw st1 (Some g))
              (pw st1 (m_prev mr)) (pw st1 (m_next mr)) (pw st1 (m_mem mr)) F fc m1 G mask k (m_freed mr)
              (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)).
    all: lazymatch goal with
         | |- rw_cells _ _ (bv_unsigned (pw _ _)) _ => unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia; exact MM
         | |- mem_inv _ _ => exact MI
         | |- bv_unsigned (pw _ _) = _ => unfold pw; cbn [oconc]; fold G; apply wz_unsigned; lia
         | |- _ => idtac end.
    all: try lia. all: try assumption. }
  intros ms' PO. cbv beta in PO. unfold rfc_post in PO.
  destruct PO as (v0 & v1 & v2 & v3 & m3 & -> & E3 & MU & WM & MI' & MM').
  
  pose proof (ctz32_pow2 k ltac:(lia)) as CTZ.
  replace (ctz32 first) with k by (rewrite LBK; symmetry; exact CTZ).
  replace (mask - first) with (mask - 2 ^ k) by (rewrite LBK; reflexivity).
  set (st2 := upd_meta g (m_set_avail (mask - 2 ^ k)) st1) in *.
  change (pw st1 (Some g)) with (pw st2 (Some g)).
  assert (RB0 : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1) <= alloc_ceiling).
  { intros rid r1 H1. pose proof (rregion_facts st1 m1 rid r1 MR H1) as (X1 & _ & X2 & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in X2; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia. }
  assert (RB : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1) <= 2^64).
  { intros rid r1 H1. pose proof (RB0 rid r1 H1). lia. }
  eapply (HENF st2 g b r k m3 s errv).
  -  rewrite E3. unfold st2. apply rmrep_meta_set_avail; [exact MR| exact MSL| lia].
  - apply ticks_ok_upd_meta. exact TK.
  - eapply unk_agree_munch; [| exact MU | |].
    + eapply unk_agree_ext; [exact UA| reflexivity| intros; reflexivity| reflexivity].
    + intros rid r1 H1 K1. change (s_regions st2) with (s_regions st1) in H1.
      pose proof (GDJ rid r1 H1 K1). pose proof (RB0 rid r1 H1). cbn. lia.
    + intros rid r1 H1. exact (RB rid r1 H1).
  - exact MI'.
  - eapply stk_transport; [exact ST| exact MU| exact WM|]. cbn. lia.
  - eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn. lia.
  - eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. subst tp. unfold RATP. rewrite unsigned_lit by lia. cbn. lia.
  - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor.
  - eapply rpres_except_munch_frame; [| exact MU| exact WM|].
    + eapply rpres_except_mono; [exact PE|]. intros a Ha. eapply rmalloc_fp_mono; [|exact Ha].
      intros rid r1 H1. exists r1. repeat split; auto. lia.
    + intros x Hx NC. cbn. split; [|exact I].
      intros HX. apply NC. left. right. right. right. exists rid0, r0. split; [exact Hr0|]. split; [exact Hk0|]. lia.
  - intros a Ha. right. right. left. apply SPANFP.
    replace (get_stride (get_meta_rec st2 g)) with (get_stride mr) in Ha; [exact Ha|].
    unfold st2. rewrite get_meta_rec_upd_same. reflexivity.
  - exact CTR.
  - exact SO.
  - intros [X|X]; [exfalso; lia|]. exfalso. change (s_regions st1) with (s_regions st) in Hr. rewrite X in Hr. rewrite lookup_empty in Hr. discriminate.
  - apply mrel_same; reflexivity.
  - exact BL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
End FASTCORE.




Section ASCALL.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (bail : Malloc.M R) (o m0 : mem) (st : mstate) (LB : list block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t : N).
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
Hypothesis RAS : ralloc_slot_stmt as_pre as_inv.
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis HFAIL : rfail_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR0 : rmrep st m0.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48 - RAS_STACK 0.
Hypothesis N0 : 0 <= n < 2^32.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.

Let st1 := set_tick t st.

Lemma ras_call_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2r t3 t4 t5 t6 ra' : word) (sc : Z),
  as_pre st st1 sc n FUEL ->
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  0 <= sc < 48 ->
  rimplT o (alloc_slot full_lay FUEL st1 sc n
             (fun st2 idx => if idx <? 0 then K st2 None
                             else match active st2 sc with
                                  | Some gp => K st2 (Some (gp, idx))
                                  | None => SVis (EUndef UBadPtr) (fun _ => bail)
                                  end) bail) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                 s2r (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21420) fc None m1 (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until sc. intros PRE MR TK UA MI ST FR ERR AUX PE SC48.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in CLO; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. pose proof (RAS_STACK_ge sc) as ASG. pose proof (RAS_STACK_mono 0 sc ltac:(lia)) as ASM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m1) as MU. pose proof (wmono_refl psegs m1) as WM.
  assert (RB0 : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1) <= alloc_ceiling).
  { intros rid r1 H1. pose proof (rregion_facts st1 m1 rid r1 MR H1) as (X1 & _ & X2 & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in X2; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia. }
  subst tp. unfold RATP in *. rewrite unsigned_lit in ERR by lia.
  unfold RMLOCK, RDEBRUIJN in *.
  riprefixT.
  
  step. rewrite sextw_small by lia. step. step.
  
  step. apply evt_done.
  eapply (RAS FUEL) with (st0 := st) (lo := lo).
  all: lazymatch goal with
       | |- as_pre _ _ _ _ _ => try exact PRE
       | |- rmrep _ _ => try exact MR
       | |- ticks_ok _ => try exact TK
       | |- unk_agree _ _ _ => try exact UA
       | |- brk_link_ps _ _ => try exact BL
       | |- rauxv_ok _ _ => try (rewrite unsigned_lit by lia; eapply rauxv_ok_weaken; [exact AUX| unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia])
       | |- stk _ _ _ _ => try (rewrite unsigned_lit by lia; exact ST)
       | |- mem_inv _ _ => try assumption
       | |- rw_cells _ _ _ [C4 _] => try (rewrite unsigned_lit by lia; exact ERR)
       | |- _ => idtac
       end.
  all: try (rewrite ?unsigned_lit by lia; unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia).
  all: try reflexivity.
  
  intros st2 idx s' ms' PO.
  destruct PO as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & MR' & TK' & UA' & PE' & MREL & BL' & PSM & PSF & PSO & INV' & CTR' & RES).
  replace (ret_pc (Z_to_bv 64 0x21430)) with (Z_to_bv 64 0x21430) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  rewrite ?unsigned_lit in ST', AUX', PE', RES by lia.
  
  pose proof (rframe_after_call st st2 lo _ m0 m1 m' m' _ _ MR0 MR' PE' FR ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia)) as FR'.
  assert (AUX2' : rauxv_ok m' (bv_unsigned sp)) by (eapply (rauxv_ok_malloc_fp st st2 lo _ m0 m' m1 m'); [exact MR0| exact MR'| exact AUX| exact PE'| unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia| lia]).
  assert (PE2 : rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m').
  { eapply rpres_except_trans; [| eapply rpres_except_mono; [exact PE'|]; intros a Ha; eapply rmalloc_fp_sp_mono; [|exact Ha]; lia].
    eapply rpres_except_mono; [exact PE|]. intros a Ha. eapply rmalloc_fp_st_mono; [exact MREL|].
    eapply rmalloc_fp_mono; [|exact Ha]. intros rid r1 H1. exists r1. repeat split; auto. lia. }
  assert (MREL2 : mrel st st2) by (eapply mrel_trans; [|exact MREL]; apply mrel_same; reflexivity).
  pose proof MR' as (_ & (CXH' & CXA' & _) & (ML' & _) & _). unfold RCTX in CXA'. unfold RMLOCK in ML'.
  clear MU WM PE AUX.
  destruct RES as [-> | (IDX0 & g & b & r & ACT2 & SO & SPANFP & EXPO)].
  - 
    change (-1 <? 0) with true. cbv iota.
    riprefixT.
    step. if_cases KB; zify_cond KB. 2:{ exfalso. lia. }
    clear KB.
    step. step.
    
    step.
    eapply evt_cut.
    { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact ML']. }
    intros ms'' ->.
    replace (ret_pc (Z_to_bv 64 0x2148c)) with (Z_to_bv 64 0x2148c) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
    
    step. step. step. step. step. step. step. step. step. step.
    release_frame FR' ST' (bv_unsigned sp).
    apply evt_done. eapply (HFAIL st2 m' s' errv').
    all: try assumption.
  - 
    replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite ACT2.
    pose proof SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0' NS NOGRP HDR0 Q16 SSL MSL AVr FRr FBr MPL SCr].
    riprefixT.
    step. if_cases KB; zify_cond KB. { exfalso. rewrite ?unsigned_lit in KB by lia. lia. }
    clear KB.
    step. step. rewrite (unsigned_lit sc), Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. step.
    pose proof (actives_nth st2 sc ltac:(lia)) as NTH. rewrite ACT2 in NTH.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (u64arr_read psegs mc _ (actives st2) sc (pw st2 (Some g)) (wa (370576 + 80 + 8 * sc)) CXA' NTH ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
    step.
    apply evt_done.
    change (Z_to_bv 64 idx) with (wz idx).
    eapply (HENF st2 g b r idx m' s' errv').
    all: try assumption.
    + intros a Ha. eapply rmalloc_fp_sp_mono; [|apply SPANFP; exact Ha]. lia.
    + intros [X|X]; [exfalso; unfold MMAP_THRESHOLD in *; lia|]. apply EXPO. exact X.
Qed.
End ASCALL.




Section SMALL.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (bail : Malloc.M R) (o m0 : mem) (st : mstate) (LB : list block) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t : N).
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
Hypothesis RAS : ralloc_slot_stmt as_pre as_inv.
Hypothesis HENF : renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Hypothesis HFAIL : rfail_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR0 : rmrep st m0.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48 - RAS_STACK 0.
Hypothesis N0 : 0 <= n < 2^32.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.

Let st1 := set_tick t st.

Lemma rmalloc_small_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2r t3 t4 t5 t6 ra' : word) (sc : Z),
  sc = size_to_class n -> 0 <= sc < 48 -> n + 4 <= 16 * size_class sc ->
  (forall sc', 0 <= sc' < 48 -> n + 4 <= 16 * size_class sc' -> as_pre st st1 sc' n FUEL) ->
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  rimplT o (malloc_small_ctrl full_lay st1 n K bail) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7
                 s2r (Z_to_bv 64 RDEBRUIJN) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2132c) fc None m1 (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until sc. intros SCE SC48 NFIT ASP MR TK UA MI ST FR ERR AUX PE.
  pose proof (RAS_STACK_ge 0) as ASG. unfold st1 in *.
  rewrite malloc_small_ctrl_eq. rewrite <- SCE. change (coarse_sc (set_tick t st) sc) with (coarse_sc st sc). cbv zeta.
  pose proof (coarse_sc_cases st sc SC48) as CC.
  assert (SC48' : 0 <= coarse_sc st sc < 48) by (destruct CC as [-> | (-> & H4 & EV)]; [lia| apply lor1_range; lia]).
  assert (NFIT' : n + 4 <= 16 * size_class (coarse_sc st sc)).
  { destruct CC as [-> | (E & H4 & EV)]; [lia|]. rewrite E. pose proof (size_class_lor1 sc H4 EV). lia. }
  set (sc' := coarse_sc st sc) in *.
  change (active (set_tick t st) sc') with (active st sc').
  riprefixT. eapply evt_cut.
  { eapply (rcoarse_walk st LB m1 t MF MR); [exact SC48| intros; apply lor1_range; lia]. }
  fold sc'. intros ms' (a0' & a1' & a2' & a3' & -> & HA0).
  change (active (set_tick t st) sc') with (active st sc') in HA0 |- *.
  destruct (active st sc') as [g|] eqn:ACT'.
  - cbn iota. change (get_meta_rec (set_tick t st) g) with (get_meta_rec st g) in HA0 |- *. subst a0'.
    destruct (Z.eq_dec (m_avail (get_meta_rec st g)) 0) as [AZ|ANZ].
    + 
      rewrite AZ, lowbit_0. cbn.
      eapply evt_cut. { apply rcore0_walk. }
      intros ms'' (a1'' & ->). apply evt_done.
      eapply ras_call_implT; try eassumption; try lia. apply ASP; [exact SC48'| exact NFIT'].
    + 
      apply evt_done.
      destruct (ractive_ptr_facts st LB m1 t MF MR sc' g ACT') as (_ & _ & _ & _ & AVr & _).
      destruct (lowbit_facts (m_avail (get_meta_rec st g)) ltac:(lia)) as (k & K32 & LBK).
      assert (P2 : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
      replace (lowbit (m_avail (get_meta_rec st g)) =? 0) with false by (rewrite LBK; symmetry; apply Z.eqb_neq; lia).
      cbn [negb]. cbv iota.
      change (pw (set_tick t st) (Some g)) with (pw (set_tick t st) (Some g)).
      eapply rfast_core_implT; try eassumption; try lia.
  - cbn iota. subst a0'.
    eapply evt_cut. { change (pw (set_tick t st) None) with (pw (set_tick t st) (@None aptr)). apply rcore0_walk. }
    intros ms'' (a1'' & ->). apply evt_done.
    eapply ras_call_implT; try eassumption; try lia. apply ASP; [exact SC48'| exact NFIT'].
Qed.
End SMALL.
End WithCeiling2.
