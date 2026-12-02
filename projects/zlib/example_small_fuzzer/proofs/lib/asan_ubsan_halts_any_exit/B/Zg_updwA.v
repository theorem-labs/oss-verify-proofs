
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2 Z_updwin_pure Zg_updwin_pure.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_iimgA Z_updwA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_updwA () := "C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z4lxorC56Stdlib6ZArith6BinInt1Z7lxor_eqC56Stdlib6ZArith6BinInt1Z;lxor_nonnegC47Corelib4Init5Logic3iffK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z3b2zC47Corelib4Init5Logic6eq_indK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litI47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep8ilay_okAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep9ichunk_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4il_SC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep8istrm_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep8sh_apartI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AwC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep6ii_topC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep9isA_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wsizeC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:RefUpdWin12sAI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep<ilayA_rangesC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic9False_indC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@in_fframe_shadowK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit<wclient_consC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_modeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_dmaxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wbitsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_offsetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_extraC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lencodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep7cp_addrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lenbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ncodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nlenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ndistC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep8win_addrK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit6zal_exC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib2FP9bv_lit_eqK46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit6shz_rdC56Stdlib6ZArith6BinInt1Z7add_0_rC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atK4ELinuxProcessSemantics5Riscv5Instr5instr06C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:iset_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:iset_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:iset_whaveK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sllwC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z6shiftlC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6w_sllwK4ELinuxProcessSemantics5Riscv5Instr5instr0=K47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_4'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeK4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4zx32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@zext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA8sx32_wz'C46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr5aluop01I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA6G_geomC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA4G_EUc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA7G_EU112C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPK4ELinuxProcessSemantics5Riscv5Instr5aluop07C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5msize03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=inflate_state00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr5aluop03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA:zx32_32768c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA6UPDW_KC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA6UPDW_JK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA:updw_savedC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z3minC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_subwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6w_subwC56Stdlib6ZArith6BinInt1Z8min_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:v_sltu_b2zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_sltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_sltiuC45stdpp9bitvector;definitions7bv_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge;v_sltiu_b2zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9alu_sltiuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_xorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_b2zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_xorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge?zb_shl_shr_landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeAunsigned_lit_landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge7zr_lxorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA;land_ones32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_bkit=xor_guard_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_bkit9xor_guardC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs=swrap32_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_dkit7zx32_wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop06K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr5msize04C46Stdlib9micromega8ZifyInst7Inj_Z_ZK4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_updwA8UPDW_RA2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=e_asan_memcpyc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA8UPDW_RA3C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6w_addwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC46Stdlib9micromega;ZifyClasses;rew_iff_revC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_dkit7sx32_wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_pure2=mask_eq_clangC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;ret_pc_evenK4ELinuxProcessSemantics5Riscv5Instr5aluop0:C4ELinuxProcessSemantics5Riscv3Sem2w1c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA>xor_guard_sub1c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zg_updwA8UPDW_RA4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Definition UPDW_K : Z := 0xa4248.
Definition UPDW_RA3 : Z := 0xa436c.
Definition UPDW_RA4 : Z := 0xa4304.

Lemma xor_guard_sub1 : forall a b, 0 < a -> 0 <= b -> a <> b -> Z.lxor 1 (Z.b2z (Z.lxor a b <? 1)) = 1.
Proof.
  intros a b Ha Hb Hne. assert (NZ : Z.lxor a b <> 0) by (intros E0; apply Hne; apply Z.lxor_eq; exact E0).
  pose proof (Z.lxor_nonneg a b) as NN.
  replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Section UPDWG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (L : ilay) (s : inflate_state) (c : icall) (gp tp : word).
Hypothesis ES : il_S L = S.
Hypothesis LO : lo + 0x10070 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis SLO : il_S L + 112 <= lo.
Hypothesis AsLO : il_As L + 7176 <= lo.
Hypothesis Hwb : is_wbits s = 15.

Lemma G_EU : bv_unsigned (wz sp) = sp.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_updwA ()) ["UPDWG"; "Mid"] "h02Hah14__x1h24__x2h37__arithh44__ffh56__sat0h66__sat1h76__sat2h86__sat3h98__varmaph:5__witp;1p;2p;3p;4p;7p;8g009>j10Tg003<j12Tg00JLj2?Tg0000j2;Tg00K4j2FTg00KQj3CTg00L5j1@Tg00LTj2=Tg00M=j3GTg00Mfj2KTg0053j1^Tg00NRj3\Tg005Sj1WTg0063j2VTg00O2j1UTg006Qj4HTg006oj1PTg007Mj1OTg008[j2ETg0088j26Tg00OPj3BTg00P3j1DTg00PQj3ATg00:Hj1NTg009cj11Tg00:jj4ITg00Q4j7MTg00<9j2LTg00<[j2QTg00=5j2RTg000Lj3STg00=aj3TTg00>@j4]Tg00QXj2JTg0047j28Tg00G:j2[Tg00R5j2ZTg00@Gj7XTg00AOj8YTf0R0#1#1#1#1p=4g00B3R1/80p=3%00#0p=9g00CQR2f1R3g00CoP0CIp=:P3g00DVR4g00E5R5P5g00EUR6P0g00F5FXp=7%10#1p=>%00#0#0#0p=5f3R7P4P5P5P6f2R8P3P0GYp=<p,2spR9g00FUR:#0R;#2R<%4;R=#2R>'?1;1<R?%3>1F<>R@,;1[[%3<RAg00SXRBAC<>3UW0%3@\B^0A%0;R;#9R>#9RC#2RD,?<%3D1F<DRE,;1[\?AC<D3VBX0A%3E\B^0Ag00GURAg00T4RB#@RD#@,=21=2D1=2B5G25G2g00TS'K%^A3\%WAP2P21V28P8%U2RACHP3PACH%P2%O2RA1E2:RB%2>R>,625B2162<R<%D=5A2':,7A%N5R=PA%>:#4#4#4#0#4#4#0#9#5#5#5#5#5#2R:,621E2;R;':,7AP=PA%0C#9#1#>#5#2RD,629B2;/:B,7AP=PAP4P5P5P61621/:B,7AP2PBg00Hh%DC9A2<CI,7AFMC<C<C<1LA6P0P8g00BQRAg00IOR6'Q1R08=SA6dAT213C]b4b9b:X12X221J0>/8@18:81J7D/88%371;7E'[[[[^12^22P0p,2loP9p,3SPHp,3LOSp,2LOO5b3b5b6b7b8'Zo"). Qed.
Lemma G_EU112 : bv_unsigned (wz (sp + -112)) = sp + -112.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_updwA ()) ["UPDWG"; "Mid"] "h02Hah14__x1h24__x2h37__arithh44__ffh56__sat0h66__sat1h76__sat2h86__sat3h98__varmaph:5__witp;1p;2p;3p;4p;7p;8g00U?j1PTg00QXj2:Tg009>j10Tg003<j16Tg00JLj2DTg0000j2<Tg00K4j2ATg00KQj3FTg00L5j1ITg00LTj2>Tg00M=j3GTg00Mfj2XTg0053j1WTg00NRj3VTg005Sj1UTg0063j2TTg00O2j1QTg006Qj4ETg006oj1OTg007Mj1NTg008[j2CTg0088j25Tg00OPj3?Tg00P3j1BTg00PQj3@Tg00:Hj1MTg009cj12Tg00:jj4HTg00Q4j7LTg00<9j2KTg00<[j2RTg00=5j2STg000Lj3_Tg00=aj3^Tg00>@j4]Tg0047j2;Tg00G:j2\Tg00R5j2[Tg00@Gj7YTg00AOj8ZTf0R0#2#2p=J%00#0#0#0p=1%20#2#2#2p=3g00B3R1/;0p=4%00#0p=9g00CQR2f1R3g00CoP0CHp=8P3g00DVR4g00E5R5P5g00EUR6P0g00F5FYp=7f3R7P4P5P5P6f2R8P3P0GZp==p,2spR9g00FUR:#JR;#1#PR<':%0:R=#6R>%3=R?#6R@'D1<1>RA%4@1A>@RB,<1[[%4>RCg00SXRDAF>@3UW0%4B\D^0C%0=R=#9R@#9RE#6RF,D>%4F1A>FRG,<1[\AAF>F3VDX0C%4G\D^0Cg00GURCg00T4RD#IRF#I,>21>2F1>2D5G25G2g00TS'X%WC3V%UCP2P21T28P8%Q2RCCEP3PCCE%O2%N2RC1C2:R:%6@R@,525?2152>R>%B?5@2'8,7C%M5R?PC%3;#3#3#0#3#3#0#9#1#1#1#1#1#6R;,521C2=R='8,7CP?PC%0E#9#2#J#1#6RD,529?2=/8:,7CP?PCP4P5P5P61521152<9?2:R:'8,7CP2P:g00Hh%BE9@2>CH,7CFLC=C=C=1KC6P0P8g00BQRCg00IOR6'R1S08=_C6dA^213C]b4b9b:X12X221:0@/;B1;;81:7D/;81:7<R<#41<<G'\[[[^12^22P0p,2loP9p,3SPHp,3LOSp,2LOO5b3b5b6b7b8'[o"). Qed.
Lemma G_geom : 0 < il_As L /\ il_As L mod 16 = 0 /\ 0 < il_S L /\ il_S L mod 8 = 0 /\ 0x5f9980 <= il_S L
  /\ (il_S L + 112 <= il_As L \/ il_As L + 7176 <= il_S L) /\ (il_As L + 7176 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_As L)
  /\ (il_S L + 112 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_S L).
Proof.
  pose proof LAY as ((a1 & a2 & a3 & _) & (f1 & f2 & f3 & f4) & AP & SH1 & SH2 & _). unfold apart, sh_apart in *. cbn [ii_top haII] in f4. unfold ZA_SEGTOP in f4.
  repeat split; lia.
Qed.

Lemma updw_wjG : forall (x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = Some b ->
  (is_wsize s <> 0 -> is_wsize s = 32768) ->
  evt bsegs (fun ms => exists (m1 : mem) (x11' : word),
      ms = MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11' (wz 32768) x13 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_K) fc None m1 (seg_rom bsegs)
      /\ munch [(il_As L + 72, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (sA s)))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 x8 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_J) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN GA HB Hws. unfold UPDW_J, UPDW_K in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 72, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 72, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hwb, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  xsteps_to 0xa41c4. zstep. zstep. if_false. zstep.
  destruct (Z.eq_dec (is_wsize s) 0) as [W0z|W0n].
  -
    rewrite W0z in GA |- *.
    assert (ESA : sA s = iset_whave (iset_wnext (iset_wsize s 32768) 0) 0) by (unfold sA; rewrite W0z, Hwb; reflexivity).
    rewrite ESA.
    rewrite (sx32_wz' 0) by lia. zstep. if_false.

    xsteps_to 0xa41e0. zstep. zstep. if_false. zstep. rewrite (sx32_wz' 15) by lia. zstep. zstep. br_false.
    zstep. zstep. if_false. zstep. zstep. zstep. lstep.
    xsteps_to 0xa4214. zstep. zstep. if_false. lstep.
    xsteps_to 0xa422c. zstep. zstep. if_false. lstep.

    zstep. zstep. if_false. zstep. rewrite zx32_32768. zstep.
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. ired. rewrite HB, Hwb. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
  -
    specialize (Hws W0n). rewrite Hws in GA |- *.
    assert (ESA : sA s = s) by (unfold sA; rewrite Hws; reflexivity).
    rewrite ESA. rewrite (sx32_wz' 32768) by lia. zstep. br_true.
    zstep. zstep. if_false. zstep. rewrite zx32_32768. zstep.
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. rewrite HB, Hwb, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.

Lemma updw_wcG_part : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = 32768 -> 0 <= is_wnext s1 < 32768 -> 0 <= copy < 32768 -> 0 < E - copy -> E < 2^47 ->
  let dist := 32768 - is_wnext s1 in let n1 := Z.min dist copy in
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L + is_wnext s1)) (wz (E - copy)) (wz n1) (wz (is_wnext s1)) a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz n1) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 112, sp + -104)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L s1))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11 (wz 32768) x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN ST FR GA HB1 HB Hws Hwn Hc E0 E1. cbv zeta. unfold UPDW_K, UPDW_RA2, e_asan_memcpy, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112. pose proof ST as (STa & STb & _).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 112, sp + -104)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp + -104)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  xsteps_to 0xa4258. zstep. zstep. if_false. zstep. rewrite (zx32_wz (is_wnext s1)) by lia. zstep. rewrite ?swrap32_small by lia. zstep.
  zstep. if_cases Kd; revert Kd; br_norm; intros Kd.
  -
    zify_bool Kd. replace (Z.min (32768 - is_wnext s1) copy) with (32768 - is_wnext s1) by lia.

    zstep. zstep. if_false. lstep. zstep. zstep. zstep. br_false. zstep. zstep. zstep. gX.
    zstep. zstep. rewrite (land_ones32 copy) by lia. zstep. br_false.
    zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
    zstep. zstep. zstep. rewrite (land_ones32 (32768 - is_wnext s1)) by lia. zstep.
    replace (E + - copy) with (E - copy) by lia. replace (0 <? E) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    unfold isA_cells. rewrite HB1, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
  -
    zify_bool Kd. replace (Z.min (32768 - is_wnext s1) copy) with copy by lia.
    zstep.
    zstep. zstep. if_false. lstep. zstep. zstep. zstep. br_false. zstep. zstep. zstep. gX.
    zstep. zstep. rewrite (land_ones32 copy) by lia. zstep. br_false.
    zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
    zstep. zstep. zstep. rewrite (land_ones32 copy) by lia. zstep.
    replace (E + - copy) with (E - copy) by lia. replace (0 <? E) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    unfold isA_cells. rewrite HB1, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.

Lemma updw_wcG_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = 32768 -> 32768 <= copy < 2^32 -> 0 < E - copy -> E < 2^47 ->
  evt bsegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L)) (wz (E - 32768)) (wz 32768) x13 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz 32768) x11 (wz 32768) x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hc E0 E1. unfold UPDW_K, UPDW_RA3, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. br_false.
  zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
  zstep. zstep. if_false. zstep. zstep. zstep.
  replace (E + - 32768) with (E - 32768) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_app : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = 32768 -> 0 <= is_wnext s1 < 32768 -> 0 <= is_whave s1 <= 32768 -> 0 <= copy <= 32768 - is_wnext s1 ->
  evt bsegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L)
           (isA_cells haII L (iset_whave (iset_wnext s1 (if is_wnext s1 + copy =? 32768 then 0 else is_wnext s1 + copy))
                                         (if is_whave s1 <? 32768 then is_whave s1 + copy else is_whave s1))))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz (32768 - is_wnext s1)) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hwn Hwh Hc. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia). unfold UPDW_RA2, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  assert (EU68 : bv_unsigned (wz (il_As L + 80)) = il_As L + 80) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. zstep. if_false. zstep. lstep. zstep. rewrite (sx32_wz (is_wnext s1)) by lia. zstep. if_false. zstep. rewrite (sx32_wz 32768) by lia.
  zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep.
  rewrite mask_eq_clang by lia.
  zstep. lstep.

  zstep. zstep. zstep. zstep. if_false. zstep. rewrite (sx32_wz (is_whave s1)) by lia. zstep.
  destruct (Z_lt_le_dec (is_whave s1) 32768) as [WH|WH].
  - br_false. zstep. zstep. if_false. zstep. zstep. lstep. zstep.
    replace (is_whave s1 <? 32768) with true by (symmetry; apply Z.ltb_lt; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
  - br_true. zstep. zstep.
    replace (is_whave s1 <? 32768) with false by (symmetry; apply Z.ltb_ge; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_wrap1 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = 32768 -> 0 <= is_wnext s1 < 32768 -> 0 <= copy < 32768 -> 32768 - is_wnext s1 < copy -> 0 < E - copy -> E < 2^47 ->
  let dist := 32768 - is_wnext s1 in
  evt bsegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (il_Aw L)) (wz (E - (copy - dist))) (wz (copy - dist)) a3 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz (copy - dist)) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hwn Hc Hd E0 E1. cbv zeta. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia).
  unfold UPDW_RA2, UPDW_RA4, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  zstep. rewrite ?swrap32_small by lia. zstep. zstep. rewrite (land_ones32 (copy - (32768 - is_wnext s1))) by lia. zstep. br_false.
  zstep. zstep. zstep. rewrite xor_guard_sub1 by lia. zstep. br_false.
  zstep. zstep. if_false. zstep. zstep. zstep.
  replace (E + - (copy - (32768 - is_wnext s1))) with (E - (copy - (32768 - is_wnext s1))) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_wrap2 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word)
    (E n2 dist : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = 32768 -> 0 <= n2 < 32768 ->
  evt bsegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 n2) 32768)))
    (MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz n2) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA4)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hn2. rewrite (ret_pc_even UPDW_RA4) by (unfold UPDW_RA4; lia). unfold UPDW_RA4, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_true. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_full : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = 32768 ->
  evt bsegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 0) 32768)))
    (MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA3)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN ST FR GA HB Hws. rewrite (ret_pc_even UPDW_RA3) by (unfold UPDW_RA3; lia). unfold UPDW_RA3, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. zstep. zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.
End Mid. End UPDWG.
