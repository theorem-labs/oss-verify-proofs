(* reloc-zl14c cad2504ca83e6de34fe8bfb4bf232eae *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_tr_bt16.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 GenBitlenModel GenCodesModel SendModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4 Z_trbtA_iface Z_trbtA1 Z_trbtA2 Z_trbtA7 Z_trbtA9 Z_trbtA_mid Z_trbtA_pbk Z_bkit Z_bkit2 Z_trbtA11 Z_trbtA14 Z_trbtA16 Z_trbtA17.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trbtA18 () := "C47Corelib7Classes?RelationClasses9ReflexiveC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface@arr_get_set_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIfaceAarr_get_set_otherK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt163nclC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit4u16sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le2C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr3updC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview<u16s_upd_le2C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9not_morphC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt168upd_commC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview8av16_updC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16:ncl_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit<u16arr_writeC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib4Init9Datatypes3nat01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9ZA_tremit9lo16_idemC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface:wrap16_modC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9ZA_tremit@lo16_unsigned_wzC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview:le2_wz_modK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt166res_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=GenCodesModel3brlc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA18<gcA_brl_postc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA184agcRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16:res_ok_lorC56Stdlib6ZArith6BinInt1Z3lorC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16<res_ok_boundC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_andiI47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z4landK47Corelib4Init9Datatypes4prod01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec4v_orC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge;zr_land_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6alu_orK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_slliC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_lorC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_srliwC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions8bv_swrapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7w_srliwK4ELinuxProcessSemantics5Riscv5Instr5instr0<C56Stdlib6ZArith6BinInt1Z3divK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_transMRC56Stdlib6ZArith6BinInt1Z3ltbK46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto8GFormula0:C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=GenCodesModel8brl_lastC56Stdlib6ZArith6BinInt1Z8lor_commC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=GenCodesModel9land1_modC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt166srliw1C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16;res_ok_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=GenCodesModel8brl_stepC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z9add_assocC56Stdlib6ZArith6BinInt1Z7add_0_rC35stdpp7tactics<f_equal_helpC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_monoK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_dkit=bv_swrap32_idC47Corelib4Init9Datatypes7nat_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepK46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBK47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C56Stdlib6ZArith4Znat5Nat2Z8inj_succc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA186GC_BRLI47Corelib4Init5Logic4True00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5aluop09K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K46Stdlib9micromega5Tauto4kind02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4avctc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA188gc_slotsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA18=gcA_iter_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview<avct_zlengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16;ncl_zlengthC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;avct_nth_dlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit;u16arr_readK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_srliC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_srliC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit6shz_rdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4zx16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@zext_extract_le2C56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_dkit9signed_wzC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib4Bool4Bool=negb_true_iffK47Corelib4Init5Logic2or01K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt167ncl_nthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7shz_rdSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit?u16arr_store_okC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_2'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA18:le2_wrap16c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA18:ancl_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem=mem_inv_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=u8arr_frame_nC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit;zsh_frame_nC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt168res_ok_0c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA187gcA_brlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr?u8arr_transportC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk9bt_allcovC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk=bt_sub_fp_covC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9zsh_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees:bi_reverseC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;avct_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview=avct_write_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit6u16arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=GenCodesModel>bi_reverse_brlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit:zx16_smallC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_getC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractK4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2K47Corelib7Numbers7BinNums1N01I4ELinuxProcessSemantics5Riscv3Sem4core00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA187GC_HEADK4ELinuxProcessSemantics5Riscv5Instr5msize04I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5msize02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA187GC_EXITc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA187GC_BRLXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>BuildTreeModel6bt_updc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA18=gcA_loop_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt16:gc2_model'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk>bt_sub_fp_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z9SendModel=wrap16_range'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA98AM_shiftc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA188gcA_iterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees?gen_codes_loop2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P9Z_tr_bt167gc2_outI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Z_tr_bt16 (res_ok, res_ok_0, res_ok_lor, res_ok_step, res_ok_bound, srliw1, ncl, ncl_length, ncl_zlength, ncl_nth, upd_comm, gc2_model', gc2_out).

Definition GC_HEAD : Z := 0x99734.
Definition GC_BRL : Z := 0x99794.
Definition GC_BRLX : Z := 0x997ac.
Definition GC_EXIT : Z := 0x99804.

Lemma ancl_write : forall (m : mem) A w0 nc i (w : word) v,
  u8arr bsegs m A (u16s (ncl w0 nc)) -> 1 <= i < 16 -> arr_len nc = 16 -> le2 w = le2 (wz v) ->
  u8arr bsegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (u16s (ncl w0 (arr_set nc i v))).
Proof.
  intros m A w0 nc i w v ARR Hi Hn E.
  assert (EQ : u16s (ncl w0 (arr_set nc i v)) = u16s (upd (ncl w0 nc) (Z.to_nat i) w)).
  { unfold ncl. rewrite <- av16_upd by lia. rewrite (upd_comm (av16 nc 16) (Z.to_nat i) 0%nat) by lia. apply u16s_upd_le2. symmetry. exact E. }
  rewrite EQ. apply (u16arr_write bsegs); [exact ARR|]. rewrite ncl_length. lia.
Qed.
Ltac anc_store ARR w0 nc A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (ncl w0 nc) idx (wa (A + 2 * idx)) ARR ltac:(rewrite ncl_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (ancl_write m0 A w0 nc idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "LNC" in pose proof (ncl_zlength w0 (arr_set nc idx v)) as LN;
      let LA := fresh "LNB" in pose proof (arr_len_set nc idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.
Lemma le2_wrap16 : forall x y, x = y -> le2 (wz x) = le2 (wz (wrap16 y)).
Proof. intros x y ->. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem. reflexivity. Qed.

Definition agcR (T n mc Fr : Z) (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) (gp tp : word) :=
  mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 (wz n) (wz (ONES - (Fr + 32))) (wz 16) (wz 2147483647) (wz 1) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)).

Definition gc_slots (T : Z) (w264 : word) : list cell := [C8 (wz 0); C8 w264; C8 (wz (ONES - T))].

Notation WgcA T N Fr := [(T%Z, (T + 4 * N)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Section GC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gcA_brl_post (T n mc Fr v : Z) (x1 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x17 m',
    ms' = MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 (wz v) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_BRLX) fc None m' (seg_rom bsegs)
    /\ munch [] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

Lemma gcA_brl : forall (d : nat) (T n mc Fr c r l : Z) (x1 x7 x8 x9 x10 x11 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv bsegs m -> Z.of_nat d = l - 1 -> 1 <= l <= 15 -> 0 <= c < 65536 -> res_ok r l ->
  evt bsegs (gcA_brl_post T n mc Fr (brl c r l) x1 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (agcR T n mc Fr x1 (wz c) (wz r) x7 x8 x9 x10 x11 (wz (l + 1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_BRL) fc None m (seg_rom bsegs)).
Proof.
  induction d as [|d IH]; intros until m; intros MI Ed Rl Rc RO.
  - assert (l = 1) by lia. subst l.
    pose proof (res_ok_lor c r 1 ltac:(lia) RO) as RB. pose proof (res_ok_bound r 1 ltac:(lia) RO) as Rr.
    unfold agcR, GC_BRL. zstep. zs2. zstep. zstep. shl_norm. zs2. rewrite srliw1 by lia. zstep. br_cases K; [exfalso; lia|].
    rewrite land1_mod, Z.lor_comm. rewrite <- (brl_last c r) by lia.
    apply evt_done. unfold gcA_brl_post, agcR, GC_BRLX. do 5 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
  - pose proof (res_ok_lor c r l ltac:(lia) RO) as RB. pose proof (res_ok_bound r l ltac:(lia) RO) as Rr. pose proof (res_ok_step c r l ltac:(lia) RO) as RO'.
    pose proof (brl_step c r l ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as ES. change (2 ^ 1) with 2 in ES, RO'.
    unfold agcR, GC_BRL. zstep. zs2. zstep. zstep. shl_norm. zs2. rewrite srliw1 by lia. zstep. br_cases K; [|exfalso; lia].
    rewrite land1_mod. change (2 ^ 1) with 2. rewrite (Z.lor_comm r). reg_as l (l - 1 + 1). rewrite ES.
    eapply evt_mono; [eapply (IH T n mc Fr (c / 2) (Z.lor (c mod 2) r * 2) (l - 1)); [exact MI| lia| lia| Z.div_mod_to_equations; lia| exact RO']|].
    intros ms' H. exact H.
Qed.

Definition gcA_iter_post (T N n mc Fr : Z) (w0 : word) (FC' DL nc' : arr)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x17 pcx m',
    ms' = MS (agcR T (n + 1) mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz pcx) fc None m' (seg_rom bsegs)
    /\ munch (WgcA T N Fr) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ u8arr bsegs m' T (u16s (avct FC' DL N)) /\ u8arr bsegs m' (Fr + 32) (u16s (ncl w0 nc')) /\ zsh bsegs m' (Fr + 32) 4
    /\ ((pcx = GC_HEAD /\ n + 1 <= mc) \/ (pcx = GC_EXIT /\ n = mc)).

Ltac gcA_latch n MU WM ARR NCA ZS :=
  let K3 := fresh "K3" in
  ustep GB_TRAP; zs2; zstep; zstep; br_cases K3;
  [ apply evt_done; unfold gcA_iter_post, agcR, GC_HEAD; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; split; [exact ZS|]; left; split; [reflexivity| lia]
  | zstep; apply evt_done; unfold gcA_iter_post, agcR, GC_EXIT; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; split; [exact ZS|]; right; split; [reflexivity| lia] ].

Lemma gcA_iter : forall (T N n mc Fr : Z) (w0 w264 : word) (FC DL nc : arr)
    (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m T (u16s (avct FC DL N)) -> u8arr bsegs m (Fr + 32) (u16s (ncl w0 nc)) -> zsh bsegs m (Fr + 32) 4 ->
  rw_cells bsegs m (bv_unsigned x9 + 256) (gc_slots T w264) -> mem_inv bsegs m ->
  (forall m', munch (WgcA T N Fr) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> T mod 4 = 0 ->
  0 <= n <= mc -> mc < N -> 0 <= arr_get DL n <= 15 -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  evt bsegs (gcA_iter_post T N n mc Fr w0
               (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL
               (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1)))
               x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_HEAD) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros ARR NCA ZS FR MI AM RT1 RT2 RN LFC LDL LNC F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SEPf9 AL4 Rn Rmc Rl RNC.
  pose proof (munch_refl (WgcA T N Fr) m) as MU. pose proof (wmono_refl bsegs m) as WM. unfold gc_slots in FR.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  assert (ESH : shad (Fr + 32) = Z.shiftr Fr 3 + SHB + 4) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (F8 : (Fr + 32) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (u16arr_read bsegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  unfold agcR, GC_HEAD.

  zstep. shl_norm. zstep. ustep GB_TRAP. zstep. zstep. ck3. sl.
  zs. rewrite zx16_small by lia. zstep. br_cases K.
  -
    rewrite (proj2 (Z.eqb_eq _ 0) K).
    gcA_latch n MU WM ARR NCA ZS.
  - rewrite (proj2 (Z.eqb_neq _ 0) K).
    set (len := arr_get DL n) in *.
    pose proof (RNC len ltac:(lia)) as Rc.
    pose proof (u16arr_read bsegs m _ (ncl w0 nc) len _ (wa (Fr + 32 + len * 2)) NCA (ncl_nth w0 nc len ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDc.

    ustep GB_TRAP. zstep. shl_norm. ustep GB_TRAP. zstep. ck3. sl.
    zstep. zs. rewrite zx16_small by lia. zstep.
    anc_store NCA w0 nc (Fr + 32) len (wrap16 (arr_get nc len + 1)) ltac:(apply le2_wrap16; reflexivity).
    zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gcA_brl (Z.to_nat (len - 1)) T n mc Fr (arr_get nc len) 0 len) drop LNCZ end.
    1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ exact Rc. } 1:{ apply res_ok_0. lia. }
    rewrite <- bi_reverse_brl by lia.
    unfold agcR, GC_BRLX. ck3. sl.
    ct_store_fc ARR FC DL N T n (wrap16 (bi_reverse (arr_get nc len) len)) ltac:(apply le2_wrap16; reflexivity).
    gcA_latch n MU WM ARR NCA ZS.
Qed.

Definition gcA_loop_post (s : deflate_state) (t : tree_id) (T N mc Fr : Z) (w0 w264 : word) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x17 FC' nc' m',
    ms' = MS (agcR T (mc + 1) mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_EXIT) fc None m' (seg_rom bsegs)
    /\ munch (WgcA T N Fr) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ u8arr bsegs m' T (u16s (avct FC' DL N)) /\ u8arr bsegs m' (Fr + 32) (u16s (ncl w0 nc')) /\ zsh bsegs m' (Fr + 32) 4
    /\ rw_cells bsegs m' (bv_unsigned x9 + 256) (gc_slots T w264)
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).

Lemma gcA_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N n mc Fr : Z) (w0 w264 : word) (FC DL nc HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (m0 : mem)
    (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m T (u16s (avct FC DL N)) -> u8arr bsegs m (Fr + 32) (u16s (ncl w0 nc)) -> zsh bsegs m (Fr + 32) 4 ->
  rw_cells bsegs m (bv_unsigned x9 + 256) (gc_slots T w264) -> mem_inv bsegs m ->
  munch (WgcA T N Fr) m0 m -> wmono bsegs m0 m -> (forall m', munch (WgcA T N Fr) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> T mod 4 = 0 ->
  Z.of_nat f = mc + 1 - n -> 0 <= n <= mc -> mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  R = gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n ->
  evt bsegs (gcA_loop_post s t T N mc Fr w0 w264 DL HP HL HM DP BC OL SL MC R x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m0)
      (MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_HEAD) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR NCA ZS FR MI MU WM AM RT1 RT2 RN LFC LDL LNC F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SEPf9 AL4 Ef Rn Rmc RDL RNC RFC ER.
  { exfalso. lia. }
  pose proof (gc2_model' s t FC DL HP HL HM DP BC OL SL MC f nc mc n R ER ltac:(lia)) as ER'. clear ER.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ. pose proof (bt_sub_fp_refl (WgcA T N Fr)) as SUBr.
  assert (ESH : shad (Fr + 32) = Z.shiftr Fr 3 + SHB + 4) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  set (FC' := if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) in *.
  set (nc' := if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) in *.
  assert (LFC' : arr_len FC' = N) by (subst FC'; destruct (arr_get DL n =? 0); [exact LFC| rewrite arr_len_set; exact LFC]).
  assert (LNC' : arr_len nc' = 16) by (subst nc'; destruct (arr_get DL n =? 0); [exact LNC| rewrite arr_len_set; exact LNC]).
  assert (RNC' : forall k, 1 <= k <= 15 -> 0 <= arr_get nc' k < 65536).
  { intros k Hk. subst nc'. destruct (arr_get DL n =? 0); [apply RNC; exact Hk|].
    destruct (Z.eq_dec (arr_get DL n) k) as [<-|NE]; [rewrite arr_get_set_same by (pose proof (RDL n ltac:(lia)); lia); apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RNC; exact Hk]. }
  assert (RFC' : forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).
  { intros i Hi. subst FC'. destruct (arr_get DL n =? 0); [apply RFC; exact Hi|].
    destruct (Z.eq_dec n i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RFC; exact Hi]. }
  pose proof (avct_zlength FC' DL N ltac:(lia)) as LCT'. pose proof (ncl_zlength w0 nc') as LNCZ'. unfold gc_slots in FR.
  callx (gcA_iter T N n mc Fr w0 w264 FC DL nc) drop ARR NCA ZS.
  1:{ exact ARR. } 1:{ exact NCA. } 1:{ exact ZS. } 1:{ unfold gc_slots; exact FR. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
  1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact AL4. }
  1:{ exact Rn. } 1:{ exact Rmc. } 1:{ apply RDL. lia. } 1:{ exact RNC. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - match goal with HFR : rw_cells bsegs ?mm (bv_unsigned x9 + 256) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N (n + 1) mc Fr w0 w264 FC' DL nc' HP HL HM DP BC OL SL MC R m0);
      [eassumption| eassumption| eassumption| unfold gc_slots; exact HFR| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact RN| exact LFC'| exact LDL| exact LNC'
      | exact F0| exact F64| exact FH| exact SEPfs| exact SEPsA| exact SEPfA| exact SP9| exact SPH| exact SEPf9| exact AL4| lia| lia| exact Rmc| exact RDL| exact RNC'| exact RFC'| exact ER'] end.
  - rewrite gc2_out in ER' by lia. subst n.
    apply evt_done. unfold gcA_loop_post. do 6 eexists. exists FC', nc'. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [unfold gc_slots; assumption|]. split; [exact ER'|]. split; [exact LFC'| exact RFC'].
Qed.
End GC.
