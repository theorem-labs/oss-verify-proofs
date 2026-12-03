(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_adler32 Zg_adler32_loops Zg_adler32.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Z_adler32 Zg_adler32_ifaceA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_adler32_loopsA () := "C35stdpp6option;from_optionC47Corelib4Init9Datatypes2IDC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C56Stdlib6ZArith6BinInt1Z3subC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt5Pos2Z:pos_is_posC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7mod_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge;Z_to_bv_eqmC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205I47Corelib7Numbers7BinNums8positive00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romI47Corelib4Init5Logic2ex00K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSI47Corelib4Init9Datatypes4prod00C45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr05C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA=eqb_neg_falseC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow5sh_okC56Stdlib6ZArith6BinInt1Z7add_0_rC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3sxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAsext_extract_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateAunsigned_lit_wrapC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;I4ELinuxProcessSemantics5Riscv7Prelude4tree00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops9TNode_eq3C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops6wz_eq1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops8Some_eq1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops6MS_eq2K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B?Zg_adler32_kitA;swrap32_cntC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic5proj2C46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned9sxb_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl2bZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9ZChecksum7adl_rawC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr0:C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA=ltu_neg_falseK46Stdlib9micromega5Tauto8GFormula03C46Stdlib5Lists4List9nth_errorC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_byteC45stdpp9bitvector;definitions8bv_swrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned<signed_lit64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned5land7C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK4ELinuxProcessSemantics5Riscv5Instr5aluop01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBK47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01I47Corelib4Init5Logic2or00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA;PA_AZ_IN16Tc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA:PA_AZ_IN16C56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Peano2le00C47Corelib4Init9Datatypes6lengthC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC47Corelib4Init3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith6BinInt1Z4succK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem<bytes_at_appC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow7acc_subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA:az_iblk16AC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C46Stdlib9micromega;ZifyClasses5mkappC47Corelib4Init5Logic9False_indK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops;firstn_blk0C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec6evt_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:AdlerModel<adl_raw_app'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops6bZ_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops:firstn_blkC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_lec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA;PA_AZ_NBODYI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA;PA_AZ_DO16Tc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA:PA_AZ_DO16c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9az_blk16Ac99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA:PA_AZ_TAILK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_adler328ad_savedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_ifaceA>adler32_postASC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr5msize04C4ELinuxProcessSemantics5Riscv3Sem2w1c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9PA_AZ_EPIC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z6shiftlC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec4v_orC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6alu_orc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA7az_epiAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops;shl16_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepK4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop09c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9PA_AZ_FINc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9az_frameMC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>rw_cells_mergeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C46Stdlib5Lists4List9app_nil_rc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA8AZ_AUIPCc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9az_frameTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image:ro_bytes_bC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image>ro_cells_imageC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl8RQ_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl2RQC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl8RH_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl2RHC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl8RT_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl2RTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_mulhuC4ELinuxProcessSemantics5Riscv3Sem7mul_divC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7m_mulhuK4ELinuxProcessSemantics5Riscv5Instr5instr0BC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:zr_mod_anyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge9zr_shiftrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5m_mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops3azqc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA<az_frameM_72c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA7az_finAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops7az_red1C56Stdlib6ZArith6BinInt1Z9add_opp_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9ZChecksum5ABASEK4ELinuxProcessSemantics5Riscv5Instr5aluop02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZChkAdl4RLIMK4ELinuxProcessSemantics5Riscv5Instr5mulop04K4ELinuxProcessSemantics5Riscv5Instr5mulop01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9PA_AZ_MODC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:AdlerModel<adl_raw_consC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops7bZ_consC47Corelib4Init9Datatypes8list_indc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA;PA_AZ_BYTESI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P@Zg_adler32_loops7adl_bndc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9az_bytesAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA7az_modAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA<PA_AZ_BYTES0c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA;az_frameT_Mc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BAZg_adler32_loopsA9az_tail1A".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition PA_AZ_EPI : Z := 0x940f4.
Definition PA_AZ_FIN : Z := 0x940ec.
Definition PA_AZ_MOD : Z := 0x940a4.
Definition PA_AZ_TAIL : Z := 0x9409c.
Definition PA_AZ_TAIL1 : Z := 0x94130.
Definition PA_AZ_BYTES0 : Z := 0x94138.
Definition PA_AZ_BYTES : Z := 0x94140.
Definition PA_AZ_DO16 : Z := 0x93d4c.
Definition PA_AZ_DO16T : Z := 0x93fd4.
Definition PA_AZ_IN16 : Z := 0x93984.
Definition PA_AZ_IN16T : Z := 0x93c00.
Definition PA_AZ_NBODY : Z := 0x938ec.
Definition AZ_TRAP : Z := 0x94184.
Definition AZ_AUIPC : Z := 67748.

Lemma ltu_neg_false : forall p a, 0 <= a -> a + Z.pos p <= 2^64 -> bv_ltu (Z_to_bv 64 (Zneg p)) (Z_to_bv 64 a) = false.
Proof.
  intros p a Ha Hp. unfold bv_ltu. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.
Lemma eqb_neg_false : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 (Zneg p)) = false.
Proof.
  intros p a Ha Hp. unfold bv_eqb. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia.
Qed.
Ltac gcond tac := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; tac; lia] end.
Ltac gE := zs; gcond ltac:(apply eqb_neg_false).
Ltac gN := zs; gcond ltac:(apply ltu_neg_false).

Lemma az_iblk16A_h2 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (sp' gp tp x9 x18 x19 x20 x21 x22 x23 y6 : word) (b7 : byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B ofs a b c : Z),
  bytes_at bsegs m (B + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (B + ofs) 16 ->
  0 <= B + ofs -> B + ofs + 16 < 2^47 -> - 2^31 <= c < 2^31 - 1 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz (c + 1)) sp' gp tp (wz SHB) (wz (ofs + 16)) x7' x8' x9' x10' (wz B) x12' x13' x14' (wz (snd ab))
                   (wz (SHB + (B + ofs) / 8 + 2)) (wz (fst ab)) x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17))
                   x27' x28' x29' x30' x31')
               F (wz PA_AZ_IN16T) fc None m (seg_rom bsegs))
    (MS (mkR (wz c) sp' gp tp (wz SHB) (wz ofs) (wz (bv_unsigned c3)) y6 x9 (wz (Z.shiftr (B + ofs + 2) 3 + SHB))
             (wz B) (wz (bv_unsigned c0)) (wz (B + ofs)) (wz (B + ofs + 7)) (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 (wz (bv_unsigned c1)) (wz (-16)) (wz (-17)) (wz (bv_unsigned c2))
             (wz (bv_unsigned c4)) (wz (bv_unsigned c5)) (wz (bv_unsigned c6)) (wz (bv_unsigned b7)))
        F (wz 0x93ab0) fc None m (seg_rom bsegs)).
Proof.
  intros until c; intros BY ACC Hp Hl Hc MI. cbv zeta. unfold PA_AZ_IN16T, SHB in *.

  az_grp BY ACC (B + ofs) 8 9 0x93ac8. az_grp BY ACC (B + ofs) 9 18 0x93ae0.
  az_grp BY ACC (B + ofs) 10 19 0x93af8. az_grp BY ACC (B + ofs) 11 20 0x93b10. az_grp BY ACC (B + ofs) 12 21 0x93b28.
  az_grp BY ACC (B + ofs) 13 22 0x93b40. az_grp BY ACC (B + ofs) 14 23 0x93b58. az_grp BY ACC (B + ofs) 15 14 0x93b70.

  az_rd BY (B + ofs) 15 RD15. zs. zs. clear RD15 BY ACC. zs_to 0x93c00. rewrite (swrap32_cnt c) by lia. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 19 eexists. zreg_eq.
Qed.

Lemma az_iblk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B ofs a b c : Z),
  bytes_at bsegs m (B + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (B + ofs) 16 ->
  0 <= B + ofs -> B + ofs + 16 < 2^47 -> - 2^31 <= c < 2^31 - 1 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz (c + 1)) sp' gp tp (wz SHB) (wz (ofs + 16)) x7' x8' x9' x10' (wz B) x12' x13' x14' (wz (snd ab))
                   (wz (SHB + (B + ofs) / 8 + 2)) (wz (fst ab)) x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17))
                   x27' x28' x29' x30' x31')
               F (wz PA_AZ_IN16T) fc None m (seg_rom bsegs))
    (MS (mkR (wz c) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bsegs)).
Proof.
  intros until c; intros BY ACC Hp Hl Hc MI. cbv zeta. unfold PA_AZ_IN16, PA_AZ_IN16T, SHB in *.

  zs. zs. gE. do 13 (zs; gN). gN. gN.

  az_sh0 ACC (B + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 0x93a08; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (B + ofs) 1 7 0x93a20. az_grp BY ACC (B + ofs) 2 28 0x93a38. az_grp BY ACC (B + ofs) 3 28 0x93a50.
  az_grp BY ACC (B + ofs) 4 29 0x93a68. az_grp BY ACC (B + ofs) 5 30 0x93a80. az_grp BY ACC (B + ofs) 6 31 0x93a98.
  az_grp BY ACC (B + ofs) 7 8 0x93ab0. exact (az_iblk16A_h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 rest sp' gp tp x9 x18 x19 x20 x21 x22 x23 y6 b7 F fc m B ofs a b c
           BY ACC Hp Hl Hc MI).
Qed.

Lemma az_in16A : forall (j : nat) (d : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B ofs a b : Z),
  bytes_at bsegs m (B + ofs) d -> acc bsegs m (B + ofs) (16 * Z.of_nat j) ->
  (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= B + ofs -> B + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz 0) sp' gp tp (wz SHB) (wz (ofs + 16 * Z.of_nat j)) x7' x8' x9' x10' (wz B) x12' x13' x14'
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (SHB + (B + ofs) / 8 + 2 * Z.of_nat j))
                   (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17)) x27' x28' x29' x30' x31')
               F (wz PA_AZ_NBODY) fc None m (seg_rom bsegs))
    (MS (mkR (wz (- Z.of_nat j)) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bsegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY ACC Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bsegs m (B + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bsegs m (B + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (B + ofs + 16) with (B + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bsegs m (B + ofs) _ (B + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bsegs m (B + ofs) _ (B + (ofs + 16)) (16 * Z.of_nat j) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x7' & x8' & x9' & x10' & x12' & x13' & x14' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x27' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_IN16T. zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. unfold PA_AZ_NBODY. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x7'' & x8'' & x9'' & x10'' & x12'' & x13'' & x14'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x27'' & x28'' & x29'' & x30'' & x31'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_blk16A_h2 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (sp' gp tp x8 x9 x18 x19 x20 x21 x31 y6 : word) (b7 : byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ofs a b n : Z),
  bytes_at bsegs m (p + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (p + ofs) 16 ->
  0 <= p + ofs -> p + ofs + 16 < 2^47 -> 16 <= n < 2^32 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x1' x6' x8' x9' x10' x12' x13' x16' x18' x19' x20' x21' x22' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' (wz (p + ofs)) x12' x13' (wz (ofs + 16))
                   (wz (snd ab)) x16' (wz (fst ab)) x18' x19' x20' x21' x22' (wz p) (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2))
                   (wz (n - 16)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_DO16T) fc None m (seg_rom bsegs))
    (MS (mkR (wz (bv_unsigned c2)) sp' gp tp (wz SHB) (wz (bv_unsigned c4)) (wz (bv_unsigned c5)) x8 x9
             (wz (Z.shiftr (p + ofs + 2) 3 + SHB)) (wz (p + ofs)) (wz (bv_unsigned c0)) (wz (p + ofs + 7)) (wz ofs) (wz b)
             (wz (bv_unsigned c3)) (wz a) x18 x19 x20 x21 (wz (bv_unsigned c1)) (wz p) (wz (-17)) (wz (SHB + (p + ofs) / 8))
             (wz n) (wz 15) (wz (bv_unsigned c6)) (wz (bv_unsigned b7)) y6 x31)
        F (wz 0x93e80) fc None m (seg_rom bsegs)).
Proof.
  intros until n; intros BY ACC Hp Hl Hn MI. cbv zeta. unfold PA_AZ_DO16T, SHB in *.

  az_grp BY ACC (p + ofs) 8 31 0x93e98. az_grp BY ACC (p + ofs) 9 8 0x93eb0.
  az_grp BY ACC (p + ofs) 10 9 0x93ec8. az_grp BY ACC (p + ofs) 11 18 0x93ee0. az_grp BY ACC (p + ofs) 12 19 0x93ef8.
  az_grp BY ACC (p + ofs) 13 20 0x93f10. az_grp BY ACC (p + ofs) 14 21 0x93f28. az_grp BY ACC (p + ofs) 15 13 0x93f40.

  az_rd BY (p + ofs) 15 RD15. zs. zs. zs. clear RD15 BY ACC. zs_to 0x93fd4. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 17 eexists. zreg_eq.
Qed.

Lemma az_blk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ofs a b n : Z),
  bytes_at bsegs m (p + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (p + ofs) 16 ->
  0 <= p + ofs -> p + ofs + 16 < 2^47 -> 16 <= n < 2^32 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x1' x6' x8' x9' x10' x12' x13' x16' x18' x19' x20' x21' x22' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' (wz (p + ofs)) x12' x13' (wz (ofs + 16))
                   (wz (snd ab)) x16' (wz (fst ab)) x18' x19' x20' x21' x22' (wz p) (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2))
                   (wz (n - 16)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_DO16T) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bsegs)).
Proof.
  intros until n; intros BY ACC Hp Hl Hn MI. cbv zeta. unfold PA_AZ_DO16, PA_AZ_DO16T, SHB in *.

  zs. zs. gE. do 14 (zs; gN). gN. zs.

  az_sh0 ACC (p + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 0x93dd8; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (p + ofs) 1 16 0x93df0. az_grp BY ACC (p + ofs) 2 6 0x93e08. az_grp BY ACC (p + ofs) 3 6 0x93e20.
  az_grp BY ACC (p + ofs) 4 7 0x93e38. az_grp BY ACC (p + ofs) 5 28 0x93e50. az_grp BY ACC (p + ofs) 6 29 0x93e68.
  az_grp BY ACC (p + ofs) 7 30 0x93e80. exact (az_blk16A_h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 rest sp' gp tp x8 x9 x18 x19 x20 x21 x31 y6 b7 F fc m p ofs a b n
           BY ACC Hp Hl Hn MI).
Qed.

Lemma az_do16A : forall (q : nat) (d : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ofs a b n : Z),
  bytes_at bsegs m (p + ofs) d -> acc bsegs m (p + ofs) (16 * Z.of_nat q) ->
  (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> 16 * Z.of_nat q <= n < 16 * Z.of_nat q + 16 -> n < 2^32 ->
  0 <= p + ofs -> p + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x1' x6' x8' x9' x10' x11' x12' x13' x16' x18' x19' x20' x21' x22' x23' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' x11' x12' x13' (wz (ofs + 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) x16' (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2 * Z.of_nat q))
                   (wz (n - 16 * Z.of_nat q)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_TAIL) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bsegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY ACC Hq Hlo Hn Hn32 Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bsegs m (p + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bsegs m (p + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (p + ofs + 16) with (p + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bsegs m (p + ofs) _ (p + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bsegs m (p + ofs) _ (p + (ofs + 16)) (16 * Z.of_nat q) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x1' & x6' & x8' & x9' & x10' & x12' & x13' & x16' & x18' & x19' & x20' & x21' & x22' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_DO16T. zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. unfold PA_AZ_TAIL. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv) (n := n - 16);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x1'' & x6'' & x8'' & x9'' & x10'' & x11'' & x12'' & x13'' & x16'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x28'' & x29'' & x30'' & x31'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_epiA : forall (sp v lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_EPI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH MI MU WM. unfold PA_AZ_EPI, adler32_postAS, ad_saved in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  do 13 zs. zs. release_frame FR ST sp. zs.
  apply evt_done. do 16 eexists. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Lemma az_finA : forall (sp a b lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_FIN) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM. unfold PA_AZ_FIN.
  do 2 zs. rewrite P.Zg_adler32_loops.shl16_small by lia.
  eapply az_epiA; eassumption.
Qed.

Ltac az_magicA MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes bsegs 0x10310 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells bsegs mm 0x10310 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

Definition az_frameM (j1 j2 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 32 j2 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition az_frameT (j1 j2 : list byte) (n : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 24 j2 :: C8 (wz n) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma az_frameM_72 : forall (m : mem) A j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bsegs m A (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m A (CB 72 (j1 ++ cells_bytes [C8 (wz AZ_AUIPC)] ++ j2) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. pose proof (rw_cells_merge bsegs m A [] [CB 32 j1; C8 (wz AZ_AUIPC); CB 32 j2] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M. rewrite app_nil_r in M. exact M.
Qed.
Lemma az_frameT_M : forall (m : mem) A j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bsegs m A (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m A (az_frameM j1 (j2 ++ cells_bytes [C8 (wz n)]) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. unfold az_frameT, az_frameM in *.
  pose proof (rw_cells_merge bsegs m A [CB 32 j1; C8 (wz AZ_AUIPC)] [CB 24 j2; C8 (wz n)] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M |- *. exact M.
Qed.

Lemma az_red3 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr ((x - (P.Zg_adler32_loops.azq x) mod 18446744073709551616) mod 18446744073709551616) 1
                  + P.Zg_adler32_loops.azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. unfold RQ, AMAGIC_IMAGE in Q.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q. fold (P.Zg_adler32_loops.azq x) in Q.
  rewrite (Z.mod_small (x - P.Zg_adler32_loops.azq x mod 18446744073709551616) 18446744073709551616).
  - apply P.Zg_adler32_loops.az_red1; exact Hx.
  - rewrite (Z.mod_small (P.Zg_adler32_loops.azq x) 18446744073709551616); unfold RLIM in *; lia.
Qed.

Lemma az_modA : forall (sp a b lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_MOD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM.
  unfold PA_AZ_MOD, RLIM, az_frameM, ad_saved, AZ_AUIPC in *. az_magicA MI.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (RQ_bound a Ha) as Qa. pose proof (RQ_bound b Hb) as Qb.
  pose proof (RH_bound a Ha) as Ha2. pose proof (RH_bound b Hb) as Hb2.
  pose proof (RT_bound a Ha) as Ta. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in *.
  zs. zs. do 16 zs. rewrite !Z.add_opp_r. fold (P.Zg_adler32_loops.azq a) (P.Zg_adler32_loops.azq b).
  rewrite ?az_red3, ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound a ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound b ABASE ltac:(unfold ABASE; lia)) as Mb.
  unfold ABASE in Ma, Mb.
  eapply (az_finA sp); first [apply (az_frameM_72 m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE; lia].
Qed.

Lemma az_bytesA : forall (d : list byte) (x1 sp' gp tp x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at bsegs m p d -> acc bsegs m p (Z.of_nat (length d)) -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x12' x13',
      ms' = MS (mkR x1 sp' gp tp (wz SHB) (wz 0) (wz (p + Z.of_nat (length d))) x8 x9 (wz (-1)) (wz (p + Z.of_nat (length d))) x12' x13' x14
                   (wz (snd (adl_raw (bZ d) a b))) x16 (wz (fst (adl_raw (bZ d) a b)))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PA_AZ_MOD) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 (wz (-1)) (wz p) x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES) fc None m (seg_rom bsegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY ACC NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, ACC, BY |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at bsegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  pose proof (acc_sub bsegs m p _ (p + 1) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold PA_AZ_BYTES. gE. az_sh1 ACC p RS OK BB.
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia. join 13 0x94154; [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  az_rd BY p 0 Rd. zs. clear Rd BY. do 5 zs.
  try replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite P.Zg_adler32_loops.bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  -
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false. unfold PA_AZ_MOD. zs.
    apply evt_done. do 2 eexists. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH x1 sp' gp tp) with (p := p + 1) (a := a + bv_unsigned c) (b := b + (a + bv_unsigned c)); [exact BY' | exact ACC' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x12' & x13' & ->). do 2 eexists. zreg_eq.
Qed.

Lemma az_tail1A : forall (d : list byte) (sp a b p lo : Z) (j1 j2 : list byte)
    (x1 gp tp x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bsegs m p d -> acc bsegs m p (Z.of_nat (length d)) -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES0) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC NE LE Hp Hl Ha Hb MI MU WM.
  destruct (P.Zg_adler32_loops.adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PA_AZ_BYTES0. zs. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytesA d); [exact BY | exact ACC | exact NE | lia | lia | exact MI]]. zreg_eq. }
  intros ms' (x12' & x13' & ->).
  eapply az_modA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tailA : forall (d : list byte) (sp a b p k n lo : Z) (j1 j2 : list byte)
    (x1 gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bsegs m (p + k) d -> acc bsegs m (p + k) (Z.of_nat (length d)) -> Z.of_nat (length d) <= 15 ->
  n = k + Z.of_nat (length d) -> 0 <= k -> 0 <= n < 2^32 -> 0 <= p -> p + n < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz k) (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 (wz (n - k)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_TAIL) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hn Hk Hn32 Hp Hl Ha Hb MI MU WM.
  unfold PA_AZ_TAIL. unfold az_frameT, ad_saved in FR.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  zs. destruct d as [|c d].
  - cbn [length Z.of_nat] in Hn. zs. br_false. cbn [bZ map adl_raw fst snd].
    eapply az_modA; first [apply (az_frameT_M m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in Hn, LE. rewrite ?Nat2Z.inj_succ in Hn, LE.
    zs. br_true. unfold PA_AZ_TAIL1. zs. zs.
    eapply evt_eq; [| eapply (az_tail1A (c :: d)) with (p := p + k);
      first [apply (az_frameT_M m); exact FR | exact ST | exact BY | exact ACC | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia ] ].
    zreg_eq.
Qed.
