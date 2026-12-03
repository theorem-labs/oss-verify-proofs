                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_small R_cache_defs R_prim_defs R_prim_kit R_depot_defs R_depot_hash R_depot_lock R_depot_store.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzA1.
Ltac2 kr_t_R_depot_put () := "C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr05K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z7div_mulC56Stdlib6ZArith6BinInt1Z?mul_mod_distr_rC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs3bktK46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic4True00C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7bv_wrapI45stdpp9bitvector;definitions2bv00K47Corelib4Init9Datatypes3nat02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAZ_to_le_bytes_modC56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemDle_bytes_to_word_le4C4ELinuxProcessSemantics5Riscv3Sem5low32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec>low32_unsignedC45stdpp9bitvector;definitions6bv_addC45stdpp9bitvector;definitions?bv_add_unsignedC4ELinuxProcessSemantics5Riscv3Sem7amo_valC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula05I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums1N01K47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZK4ELinuxProcessSemantics5Riscv5Instr5amoop02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs8walk_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs:walk_rangeC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs9walk_zeroC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs=hash_of_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs7hash_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs=link_of_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs7link_ofC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_srliwC45stdpp9bitvector;definitions8bv_swrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_srliwK4ELinuxProcessSemantics5Riscv5Instr5instr0<C56Stdlib6ZArith6BinInt1Z9div_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge?zb_shl_shr_landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeAunsigned_lit_landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge;zr_land_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib4Init5Logic7f_equalC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic5proj2K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs7find_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs8walk_hitC46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs9walk_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small<sx32_small_AC47Corelib4Init9Datatypes7nat_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK46Stdlib9micromega=RingMicromega5Psatz06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C56Stdlib6ZArith4Znat5Nat2Z8inj_succI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w0K46Stdlib9micromega:ZMicromega;ZArithProof01K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs8depot_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs9depot_repC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5d_totC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs4d_hsI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs3d_nC47Corelib4Init3Nat3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs6tab_ofC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00I47Corelib4Init5Logic2or00C46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs;tab_of_snocK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@link_of_snoc_newC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@hash_of_snoc_newC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@link_of_snoc_oldC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@hash_of_snoc_oldC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib5Lists4List:length_appK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5depot01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List2InC46Stdlib9micromega;ZifyClasses6eq_iffK46Stdlib9micromega5Tauto8GFormula06I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5depot00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs:depot_hashc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_depot_put>depot_put_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@depot_hash_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs3boxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs5boxedC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defsArw_cells_c8_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs5unboxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr@u64arr_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs<tab_of_rangeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv5Instr5instr0>C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defsEnode_family_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameFstk_transport_disjointC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_lock9lock_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_lock9lock_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transC45stdpp9bitvector;definitions5bv_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C4ELinuxProcessSemantics5Riscv3Sem;amo_alignedC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memK4ELinuxProcessSemantics5Riscv5Instr5instr0FK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okK4ELinuxProcessSemantics5Riscv3Sem3eff06C4ELinuxProcessSemantics5Riscv3Sem5is_x0K4ELinuxProcessSemantics5Riscv3Sem3eff01K4ELinuxProcessSemantics5Riscv3Sem3eff08K4ELinuxProcessSemantics5Riscv3Sem3eff07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast>u64arr_frame_nC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs>dep_signed_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs<stk_carve_loC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs@node_cells_of_cbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_depot_store;nstore_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_depot_store;nstore_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_4'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andK4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_depot_put>depot_rep_missC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC46Stdlib5Lists4List:length_mapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs9depot_putC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs>depot_put_missC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec7evt_cutC45stdpp9bitvector;definitions>bv_swrap_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_depot_putCamo32_add_bytes_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs?depot_rep_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs=depot_put_hitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs:walk_startc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_depot_put9find_loopc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;R_depot_put;shl44_shr42C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_hash9hash_fragC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr6u64arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDrw_cells_transport_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC56Stdlib5Arith8PeanoNat3Nat3addI47Corelib7Numbers7BinNums1N00K4ELinuxProcessSemantics5Riscv5Instr6awidth01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics5Riscv3Sem3eff00I47Corelib7Numbers7BinNums8positive00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03C4ELinuxProcessSemantics5Riscv3Sem2w1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs>depotput_entry".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Lemma shl44_shr42 : forall x, (0 <= x < 2^64)%Z -> Z.shiftr (Z.land (Z.shiftl x 44) 18446744073709551615) 42 = (4 * bkt x)%Z.
Proof.
  intros x Hx. unfold bkt. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615%Z with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 64)%Z with (2 ^ 20 * 2 ^ 44)%Z by reflexivity. rewrite Z.mul_mod_distr_r by lia.
  replace ((x mod 2 ^ 20) * 2 ^ 44)%Z with ((4 * (x mod 2 ^ 20)) * 2 ^ 42)%Z by lia. apply Z.div_mul. lia.
Qed.

Lemma amo32_add_bytes_lit : forall a b, (0 <= a < 2^32)%Z -> (0 <= b < 2^32)%Z ->
  Z_to_le_bytes 4 (bv_unsigned (amo_val AMO_ADD (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 a)))) (Z_to_bv 32 b)))
  = le4 (Z_to_bv 64 (a + b)).
Proof.
  intros a b Ha Hb. cbn [amo_val]. rewrite bv_add_unsigned.
  rewrite low32_unsigned, le_bytes_to_word_le4, !Z_to_bv_unsigned.
  unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32)%Z. change (bv_modulus 64) with (2 ^ 64)%Z.
  rewrite !(Z.mod_small a (2^64)) by lia. rewrite !(Z.mod_small a (2^32)) by lia. rewrite !(Z.mod_small b (2^32)) by lia.
  rewrite (Z_to_le_bytes_mod 4 (a + b) 32) by lia. rewrite (Z_to_le_bytes_mod 4 (a + b) 64) by lia. reflexivity.
Qed.

Ltac amo32_fix_lit := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 (bv_unsigned (amo_val AMO_ADD
         (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 ?a)))) (Z_to_bv 32 ?b))))) _) =>
      rewrite (amo32_add_bytes_lit a b) by lia; mem_after_store
  end.

Section FIND.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s7 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (hs : list Z) (h DNB : Z) (Q : machine_state -> Prop).
Hypothesis HF : Forall (fun x => 0 <= x < 2 ^ 64)%Z hs.
Hypothesis Rh : (0 <= h < 2 ^ 64)%Z.
Hypothesis Hn : (Z.of_nat (length hs) + 1 < 2 ^ 16)%Z.
Hypothesis HD : (0x61c000 <= DNB /\ DNB + 2 ^ 20 <= 2 ^ 63)%Z.
Hypothesis ND : forall i, (1 <= i <= Z.of_nat (length hs))%Z -> exists sid : word,
  rw_cells bsegs m (DNB + 16 * i) [C8 (Z_to_bv 64 (hash_of hs i)); C4 (Z_to_bv 64 (link_of hs i)); C4 sid].
Hypothesis M1 : rw_cells bsegs m d_map1 [C8 (Z_to_bv 64 DNB)].
Notation ST pc x10 x11 x12 :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 h) s4 s5 (Z_to_bv 64 65535) s7
           (Z_to_bv 64 5934120) s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 pc) fc None m (seg_rom bsegs)).
Hypothesis KA : find_of hs h = 0%Z -> forall a0 a2, evt bsegs Q (ST 0x76e9c a0 (Z_to_bv 64 0) a2).
Hypothesis KB : find_of hs h <> 0%Z -> forall a1 a2, evt bsegs Q (ST 0x76f48 (Z_to_bv 64 (find_of hs h)) a1 a2).

Lemma find_loop : forall k s a0 a2, (s < Z.of_nat k)%Z -> walk_inv hs h s -> evt bsegs Q (ST 0x76e44 a0 (Z_to_bv 64 s) a2).
Proof.
  induction k as [|k IH]; intros s a0 a2 Hk HW; pose proof (walk_range _ _ _ HW) as Rs; [lia|].
  zhide.
  zstep.
  destruct (Z.eq_dec s 0) as [->|Ns].
  - ifT. apply KA. apply walk_zero. exact HW.
  - ifF.
    destruct (ND s ltac:(lia)) as (sid & NC).
    pose proof (hash_of_range hs s HF) as Rhs. pose proof (link_of_range hs s ltac:(lia)) as Rl.
    do 2 zstep.
    assert (E0 : bv_swrap 32 (Z.shiftr (bv_wrap 32 s) 16) = 0%Z).
    { unfold bv_wrap. change (bv_modulus 32) with (2^32)%Z. rewrite Z.mod_small by lia.
      rewrite Z.shiftr_div_pow2, Z.div_small by lia. reflexivity. }
    rewrite E0.
    do 4 zstep. ifF.
    do 5 zstep.
    assert (E1 : Z.shiftl (Z.land (Z.land s 4294967295) 65535) 4 = (16 * s)%Z).
    { change 4294967295%Z with (Z.ones 32). change 65535%Z with (Z.ones 16). rewrite !Z.land_ones by lia.
      rewrite !Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. }
    rewrite E1. remember (DNB + 16 * s)%Z as NA eqn:ENA.
    zstep. zstep. rewrite (sx32_small_A (link_of hs s)) by lia.
    zstep.
    destruct (Z.eq_dec (hash_of hs s) h) as [Eq|Nq].
    + ifF. zstep. rewrite <- (walk_hit _ _ _ HW Ns Eq). apply KB. rewrite (walk_hit _ _ _ HW Ns Eq). exact Ns.
    + ifT. destruct (walk_next _ _ _ HW Ns Nq) as [HW' Rl'].
      apply IH; [lia| exact HW'].
Qed.
End FIND.

Lemma depot_rep_miss : forall (D : depot) BK DNB SSB lo h sz SL SH (sid : word) (m m' : mem),
  depot_ok D DNB SSB lo -> depot_rep D BK DNB SSB m -> (0 <= h < 2^64)%Z -> (1 <= sz)%Z -> (d_tot D + sz + 1 < 2^20)%Z ->
  (lo <= SL)%Z ->
  munch [(d_tab + 4 * bkt h, d_tab + 4 * bkt h + 4); (d_nuniq, d_nuniq + 4);
         (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1), DNB + 16 * (Z.of_nat (length (d_hs D)) + 1) + 16);
         (s_total, s_total + 8); (s_stored0, s_stored0 + 4); (SSB + 8 * d_tot D, SSB + 8 * (d_tot D + sz + 1)); (SL, SH)]%Z m m' ->
  wmono bsegs m m' ->
  rw_cells bsegs m' (d_tab + 4 * bkt h) [C4 (Z_to_bv 64 (Z.of_nat (length (d_hs D)) + 1))] ->
  rw_cells bsegs m' d_nuniq [C4 (Z_to_bv 64 (Z.of_nat (length (d_hs D)) + 1))] ->
  rw_cells bsegs m' d_map1 [C8 (Z_to_bv 64 DNB)] ->
  rw_cells bsegs m' (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1))
    [C8 (Z_to_bv 64 h); C4 (Z_to_bv 64 (tab_of (d_hs D) (bkt h))); C4 sid] ->
  stk bsegs m' (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1) + 16) (DNB + 2 ^ 20) ->
  rw_cells bsegs m' s_total [C8 (Z_to_bv 64 (d_tot D + sz + 1))] -> rw_cells bsegs m' s_data0 [C8 (Z_to_bv 64 SSB)] ->
  rw_cells bsegs m' s_stored0 [C4 (Z_to_bv 64 (d_tot D + sz + 1))] ->
  stk bsegs m' (SSB + 8 * (d_tot D + sz + 1)) (SSB + 2 ^ 23) ->
  depot_rep (mkDepot (d_hs D ++ [h]) (d_tot D + sz + 1)) BK DNB SSB m'.
Proof.
  intros D BK DNB SSB lo h sz SL SH sid m m' OK REP Rh Hsz Hroom HSL MU WM BKC NU' M1' NC FS' TT' DT' SD' FF'.
  destruct OK as (HF & Hn & Ht & HD1 & HD2 & HS1 & HS2 & HDS). unfold d_n in Hn.
  destruct REP as (TAB & _ & _ & ND & _ & _ & _ & _ & _).
  assert (Rb : (0 <= bkt h < 2^20)%Z) by (unfold bkt; apply Z.mod_pos_bound; lia).
  unfold depot_rep, d_n. cbn [d_hs d_tot]. rewrite app_length. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1%Z.
  split; [| split; [exact NU'| split; [exact M1'| split; [| split; [| split; [exact TT'| split; [exact DT'| split; [exact SD'| exact FF']]]]]]]].
  - intros b Hb. destruct (TAB b Hb) as [Rb' C]. split; [exact Rb'|]. rewrite tab_of_snoc.
    destruct (Z.eqb_spec (bkt h) b) as [E|E]; [subst b; exact BKC|].
    apply (rw_cells_transport bsegs _ m m' _ _ C MU WM). cbn [disjoint_from cells_size csize Nat.add]. lia.
  - intros i Hi. destruct (Z.eq_dec i (Z.of_nat (length (d_hs D)) + 1)) as [->|Ni].
    + exists sid. rewrite hash_of_snoc_new, link_of_snoc_new. exact NC.
    + destruct (ND i ltac:(unfold d_n; lia)) as (sid' & C). exists sid'.
      rewrite hash_of_snoc_old, link_of_snoc_old by lia.
      apply (rw_cells_transport bsegs _ m m' _ _ C MU WM). cbn [disjoint_from cells_size csize Nat.add]. lia.
  - replace (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1 + 1))%Z with (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1) + 16)%Z by lia.
    exact FS'.
Qed.

Definition depot_put_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D : depot) (BK : list Z) (DNB SSB TR : Z) (ws rest : list word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (snd (depot_put D (map bv_unsigned ws)))) a1' a2' a3' a4' a5' a6'
                  a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(d_tab, d_nuniq + 4); (d_map1, d_map1 + 8); (DNB, DNB + 2 ^ 20); (s_total, s_total + 8); (s_data0, s_stored0 + 4);
             (SSB, SSB + 2 ^ 23); (bv_unsigned sp - 224, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ depot_rep (fst (depot_put D (map bv_unsigned ws))) BK DNB SSB m'
    /\ u64arr bsegs m' TR (ws ++ rest)
    /\ stk bsegs m' lo (bv_unsigned sp).

Lemma depot_put_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (D : depot) (BK : list Z) (DNB SSB TR lo : Z) (ws rest : list word),
  depot_ok D DNB SSB lo -> (1 <= Z.of_nat (length ws) <= 254)%Z -> (d_tot D + Z.of_nat (length ws) + 1 < 2^20)%Z ->
  depot_rep D BK DNB SSB m -> In (bkt (depot_hash (map bv_unsigned ws))) BK -> u64arr bsegs m TR (ws ++ rest) ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 224)%Z -> (bv_unsigned sp <= TR)%Z ->
  length (ws ++ rest) = 255%nat -> (TR + 2040 <= 2^63)%Z ->
  mem_inv bsegs m ->
  evt bsegs (depot_put_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D BK DNB SSB TR ws rest lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 TR) (Z_to_bv 64 (Z.of_nat (length ws))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 depotput_entry) fc None m (seg_rom bsegs)).
Proof.
  intros until rest. intros OK Hsz Hroom REP HBK TB ST HLO HTR HL255 HTR2 MI. unfold depotput_entry.
  remember (Z.of_nat (length ws)) as sz eqn:Esz.
  pose proof OK as (HF & Hn & Ht & HD1 & HD2 & HS1 & HS2 & HDS).
  unfold d_n in Hn.
  remember (depot_hash (map bv_unsigned ws)) as h eqn:Eh.
  assert (Rh : (0 <= h < 2^64)%Z) by (rewrite Eh; apply depot_hash_range).
  pose proof (munch_refl [(d_tab + 4 * bkt h, d_tab + 4 * bkt h + 4); (d_nuniq, d_nuniq + 4);
             (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1), DNB + 16 * (Z.of_nat (length (d_hs D)) + 1) + 16);
             (s_total, s_total + 8); (s_stored0, s_stored0 + 4); (SSB + 8 * d_tot D, SSB + 8 * (d_tot D + sz + 1));
             (bv_unsigned sp - 224, bv_unsigned sp)]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 224, bv_unsigned sp)]%Z m) as MUs.
  pose proof (wmono_refl bsegs m) as WM.
  apply box in REP. apply box in TB.
  carve_frame 88%nat ST. carve_frame 16%nat ST. carve_frame 8%nat ST.
  zhide.
  do 8 zstep.
  do 17 zstep. ifT.
  lazymatch goal with H : rw_cells bsegs _ (bv_unsigned sp + -104)%Z [C8 _; C8 _] |- _ =>
    apply (rw_cells_c8_split _ _ [C8 (Z_to_bv 64 TR)] []) in H; [cbn [app] in H| lia] end.
  do 3 zstep. rewrite Z.add_0_r, bv_swrap_small by (change (bv_half_modulus 32) with (2^31)%Z; lia). ifF.
  zstep. ifF.
  let mm := curmem in
  pose proof (u64arr_transport bsegs _ m mm TR (ws ++ rest) (unbox _ TB) MUs WM ltac:(cbn [disjoint_from]; rewrite HL255; lia)) as TBm.
  eapply (hash_frag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TR sz ws rest _ ltac:(lia) ltac:(lia) ltac:(lia) TBm).
  { exact MI. }
  intros a0' a1' a2' a4' a5' a6'.
  rewrite <- Eh.
  do 2 zstep. rewrite shl44_shr42 by lia.
  zstep.
  assert (Rb : (0 <= bkt h < 2^20)%Z) by (unfold bkt; apply Z.mod_pos_bound; lia).
  remember (1739800 + 4 * bkt h)%Z as BA eqn:EBA.
  let mm := curmem in
  destruct (unbox _ REP) as (TAB & _);
  pose proof (rw_cells_transport bsegs _ m mm _ _ (proj2 (TAB (bkt h) HBK)) MUs WM
                ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as TABh;
  clear TAB; rewrite <- EBA in TABh.
  zstep.
  remember (tab_of (d_hs D) (bkt h)) as hd eqn:Ehd.
  assert (Rhd : (0 <= hd <= Z.of_nat (length (d_hs D)))%Z) by (rewrite Ehd; apply tab_of_range).
  rewrite (sx32_small_A hd) by lia.
  do 7 zstep.
  assert (Ehd31 : Z.land hd 2147483647 = hd).
  { change 2147483647%Z with (Z.ones 31). rewrite Z.land_ones, Z.mod_small by lia. reflexivity. }
  rewrite Ehd31.
  destruct (unbox _ REP) as (_ & NU & M1 & ND & FS & TT & DT & SD & FF).
  let mm := curmem in
  pose proof (rw_cells_transport bsegs _ m mm _ _ M1 MUs WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as M1m;
  pose proof (node_family_transport _ m mm _ _ _ ND MUs WM ltac:(cbn [disjoint_from]; lia) ltac:(unfold d_n; lia)) as NDm.
  eapply find_loop with (hs := d_hs D) (DNB := DNB) (k := S (length (d_hs D))).
  all: try (first [ exact HF | exact NDm | exact M1m | (rewrite Ehd; apply walk_start) | lia ]).

  { intros NF ax0 ax2.

    let mm := curmem in
    pose proof (rw_cells_transport bsegs _ m mm _ _ NU MUs WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as NUm;
    pose proof (rw_cells_transport bsegs _ m mm _ _ TT MUs WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as TTm;
    pose proof (rw_cells_transport bsegs _ m mm _ _ DT MUs WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as DTm;
    pose proof (rw_cells_transport bsegs _ m mm _ _ SD MUs WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as SDm;
    pose proof (stk_transport_disjoint bsegs _ m mm _ _ FF MUs WM ltac:(cbn [disjoint_from]; lia)) as FFm;
    pose proof (stk_transport_disjoint bsegs _ m mm _ _ FS MUs WM ltac:(cbn [disjoint_from]; lia)) as FSm.
    unfold d_n in NUm, FSm.
    clear MUs NU TT DT SD FF FS ND NDm.
    do 2 zstep.
    sp_facts.
    call (lock_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ BA hd lo).
    all: rewrite ?Esp in *; try lia; try eassumption.
    lazymatch goal with H : exists w, rw_cells bsegs _ BA [C4 w] |- _ => destruct H as (wl & BAC) end.
    zstep. zstep. ifT.
    do 3 zstep.
    assert (AMO : amo_aligned AW (Z_to_bv 64 5934104) = true) by (vm_compute; reflexivity).
    amo_step AMO. amo32_fix_lit.
    rewrite (sx32_small_A (Z.of_nat (length (d_hs D)))) by lia.
    zstep. rewrite bv_swrap_small by (change (bv_half_modulus 32) with (2^31)%Z; lia).
    do 2 zstep.
    assert (En32 : Z.land (Z.of_nat (length (d_hs D)) + 1) 4294967295 = (Z.of_nat (length (d_hs D)) + 1)%Z).
    { change 4294967295%Z with (Z.ones 32). rewrite Z.land_ones, Z.mod_small by lia. reflexivity. }
    rewrite En32.
    zstep. dIfF_s.
    do 2 zstep.
    assert (En16 : Z.shiftr (Z.of_nat (length (d_hs D)) + 1) 16 = 0%Z).
    { rewrite Z.shiftr_div_pow2, Z.div_small by lia. reflexivity. }
    rewrite En16.
    do 4 zstep. ifF.
    do 3 zstep.
    assert (ENn : Z.shiftl (Z.land (Z.of_nat (length (d_hs D)) + 1) 65535) 4 = (16 * (Z.of_nat (length (d_hs D)) + 1))%Z).
    { change 65535%Z with (Z.ones 16). rewrite Z.land_ones, Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. }
    rewrite ENn.
    remember (DNB + 16 * (Z.of_nat (length (d_hs D)) + 1))%Z as NA eqn:ENA.
    let mm := curmem in
    destruct (stk_carve_lo mm NA (DNB + 2 ^ 20) 16%nat FSm ltac:(lia)) as [FS2 (nj & NCB)]; clear FSm;
    apply node_cells_of_cb in NCB.
    do 5 zstep.
    sp_facts.
    call (nstore_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ NA h SSB (d_tot D) (bv_unsigned sp + -104)%Z TR lo
            ws rest _ _ _).
    all: rewrite ?Esp, ?Esp0, ?Esp1 in *; rewrite <- ?Esz; try lia; try eassumption.
    zstep. zstep. zstep. zstep. zstep. dIf_closed.
    do 12 zstep.
    lazymatch goal with H : stk bsegs _ lo (bv_unsigned sp + -112)%Z |- _ => rename H into STK end.
    release_frame FR1 STK (bv_unsigned sp - 104)%Z.
    release_frame FR0 STK (bv_unsigned sp - 88)%Z.
    release_frame FR STK (bv_unsigned sp).
    zstep.
    unfold depot_put_post. rewrite (depot_put_miss D _ ltac:(rewrite <- Eh; exact NF)). cbn [fst snd].
    rewrite <- Eh, map_length, <- Esz. unfold d_n.
    finish.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside app]. intros; lia.
    - subst BA NA hd. rewrite <- Esz in *.
      lazymatch goal with |- depot_rep _ _ _ _ ?mm =>
        eapply (depot_rep_miss D BK DNB SSB lo h sz (bv_unsigned sp - 224)%Z (bv_unsigned sp) _ m mm OK (unbox _ REP)) end;
        try eassumption; try lia. }

  { intros NZ ax1 ax2.
    do 12 zstep.
    lazymatch goal with H : stk bsegs _ lo (bv_unsigned sp + -112)%Z |- _ => rename H into STK end.
    release_frame FR1 STK (bv_unsigned sp - 104)%Z.
    release_frame FR0 STK (bv_unsigned sp - 88)%Z.
    release_frame FR STK (bv_unsigned sp).
    zstep.
    unfold depot_put_post. rewrite (depot_put_hit D _ ltac:(rewrite <- Eh; exact NZ)). cbn [fst snd]. rewrite <- Eh.
    finish.
    - eapply munch_weaken; [| exact MUs]. unfold sub_fp. cbn [outside app]. intros; lia.
    - lazymatch goal with |- depot_rep _ _ _ _ ?mm =>
        apply (depot_rep_frame D BK DNB SSB lo _ m mm (unbox _ REP) OK MUs WM); cbn [disjoint_from]; lia end. }
Qed.
