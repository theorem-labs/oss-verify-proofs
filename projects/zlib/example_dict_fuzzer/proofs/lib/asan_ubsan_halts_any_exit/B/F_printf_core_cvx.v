(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Printf_mlib Printf_zfacts.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import IcptSpec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_m2s I_consts F_achk.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_printf_core_cvx () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad5implMC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>F_printf_iface;fpcall_stmtC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4implC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel8conv_intC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5epostC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common6S_HEADC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7SysStep=impl_from_evtC46Stdlib5Lists4List9app_nil_rC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common7ctx_allC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common4finvK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common8lo_cellsK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes4list01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>F_printf_iface7args_okI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common3sfxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel8fp_callsI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>F_printf_iface4frm0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common3FokC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common1WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common8hi_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6FX_lib2zbK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common4POSTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9F_pop_arg7va_areaC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common9zb_lengthC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr;u64s_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr4u64sC47Corelib4Init3Nat3mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common<rw_CB_lengthC56Stdlib6ZArith6BinInt1Z4landK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_commonAhex_digits_lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic2eq00C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel:hex_digitsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common@hex_digits_rangeC46Stdlib5Lists4List;Forall_implC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes7at_nodeI:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree3Exc3exc00C47Corelib4Init9Datatypes3sndK4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC45stdpp9bitvector;definitions6bv_addK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC47Corelib4Init5Logic8eq_transC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_symC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes4andbC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega6VarMap1t01C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common:sink_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common<bytes_at_nilC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common<hex_digits_0C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init3Nat3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common7pfx_subK47Corelib5Lists7ListDef6Forall01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common;implM_eq_msC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6FX_lib7le8_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common7S_XLOOPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common:xloop_postC47Corelib5Lists7ListDef6firstnI47Corelib4Init5Logic2ex00C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBbytes_at_transportC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDrw_cells_transport_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDro_cells_transport_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameFstk_transport_disjointK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transK47Corelib5Lists7ListDef6Forall02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common9sink_callC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib5Lists4List:skipn_all2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6FX_libBrw_cells_bytes_at'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem<bytes_at_appC47Corelib4Init3Nat3minC46Stdlib5Lists4List=length_firstnC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge;zr_land_litC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z6shiftrC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directK47Corelib4Init5Logic3and01C46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1BDF_printf_core_common6S_CV_XC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel;printf_loopC56Stdlib6ZArith6BinInt1Z3b2zC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad5mbindC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallK47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFastFbytes_at_write_other_nK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel7INT_MAXI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9FX_Layout7got_sspC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9FX_Layout9ssp_guardC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel8ALT_FORMI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node00I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics5Riscv3Sem4core00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init9Datatypes3nat01K47Corelib4Init5Logic4True01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI47Corelib4Init5Logic4True00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z7inj_minK47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec;PrintfModel4parg00K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w0C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr5aluop07I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).

Module DJR.
  Import Ltac2.
  Ltac2 is_hidden (t : constr) : constr option := lazy_match! t with sf_hide ?p => Some p | _ => None end.
  Ltac2 unhide_rel () : unit :=
    let gv := SF2.vars_of [] (Control.goal ()) in
    let rm := List.map_filter (fun h => let (id, body, ty) := h in
      match body with
      | Some _ => None
      | None =>
          match is_hidden ty with
          | Some p => if SF2.meets (SF2.vars_of [] p) gv
                      then (let c := Control.hyp id in ltac1:(c |- unfold sf_hide in c) (Ltac1.of_constr c); None)
                      else Some id
          | None => None
          end
      end) (Control.hyps ()) in
    match rm with [] => () | _ :: _ => Std.clear rm end.
  Ltac2 unhide_rel1 () : unit := Control.enter unhide_rel.
End DJR.
Local Ltac dj_unhide_rel := ltac2:(DJR.unhide_rel1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | dj_unhide_rel; Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.

  Hypothesis HA : (A + zlength fmt <= 778240)%Z.

  Hypothesis SEP_F : ((800464 <= Fp /\ Fp + 232 <= 809600) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6403232 <= B /\ B + BS <= lo /\ B + BS <= 6410240) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  Hypothesis RIP : rip_stmt.
  Hypothesis HA0 : aext m0 lo q A fmt B BS.

  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp m0 lo canary A fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0 HA0).
  Local Notation memset_callq := (F_printf_core_common.memset_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation memset_postq := (F_printf_core_common.memset_postq q gp tp lo).
  Local Notation chkr_W := (F_printf_core_common.chkr_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation ictx_W := (F_printf_core_common.ictx_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation hsh := (F_printf_core_common.hsh B BS q m0 lo A fmt HA0).
  Local Notation chkr_stack0 := (F_printf_core_common.chkr_stack0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_fmt0 := (F_printf_core_common.chkr_fmt0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_pfx0 := (F_printf_core_common.chkr_pfx0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_xdig0 := (F_printf_core_common.chkr_xdig0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_nulls0 := (F_printf_core_common.chkr_nulls0 B BS q m0 lo A fmt HA0).
  Local Notation arg_ok_chk := (F_printf_core_common.arg_ok_chk Fp B BS).
  Local Notation chkr_buf0 := (F_printf_core_common.chkr_buf0 B BS q m0 lo A fmt HA0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation nullstr_arg_ok := (F_printf_core_common.nullstr_arg_ok Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP).
  Local Notation S_CV_S2 := (F_printf_core_common.S_CV_S2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;

        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Ltac chk0_tac :=
    first [ apply chkr_stack0; try unfold zrepeat; unfold zlength in *; rewrite ?repeat_length, ?Z2Nat.id by lia; lia
          | apply chkr_fmt0; unfold zlength in *; lia
          | apply chkr_pfx0; unfold PFX_A, zlength in *; lia
          | apply chkr_xdig0; unfold XDIG_A, zlength in *; lia
          | match goal with H : chkr m0 ?b ?n |- chkr m0 _ _ => apply (chkr_sub m0 b n _ _ H); unfold zlength in *; lia end ].
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : ro_cells _ _ 786400 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6403224 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp & BCHK);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Hypothesis HS_INTC : S_INTC.
  Hypothesis HS_XLOOP : S_XLOOP.

  Lemma L_CV_X : S_CV_X.
Proof using BS0 GLO HA HAP HS_INTC HS_XLOOP HVA LO QHI SEP_B SEP_F SFR.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp u t pfx s2s za pl plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi4 Hfl Hw Hc XP Hu Ht.
    pose proof FI as FI'. dest_finv FI. unfold INT_MAX in *. unfold lo_cells, ssp_guard in LOW.
    pose proof (rw_CB_length _ _ _ _ DIG) as LDS.
    stmt (HS_INTC fuel HH) as NX.
    unfold ALT_FORM.
    assert (Hl : (Z.land t 32 = 0 \/ Z.land t 32 = 32)%Z) by (destruct Ht as [-> | ->]; [right | left]; reflexivity).
    pose proof (hex_digits_length (Z.land t 32) u) as LH.
    assert (HRNG : Forall (fun c0 => 0 <= c0 < 256)%Z (hex_digits (Z.land t 32) u)).
    { eapply Forall_impl; [|apply hex_digits_range; exact Hl]. cbv beta. intros. lia. }
    ienter.
    zs. zs. zs. zs. brf K0.
    -
      replace (u =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact K0). cbn [negb andb].
      zs. zs. zs. zs.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := []) (BA := (q + -368)%Z) (PFXA := 68460%Z));
        [ mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
        | rewrite K0, hex_digits_0; apply bytes_at_nil; lia | exact HRNG | rewrite K0, hex_digits_0; zl | zl
        | intros mq MIq; exact (pfx_sub mq 0 0 MIq ltac:(lia)) | apply Forall_nil | lia | zl | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
    - replace (u =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact K0). cbn [negb andb].
      zs. zs.
      replace (Z.land t 32) with (Z.land t 32) by reflexivity.
      stmt HS_XLOOP as NL.
      callx (eapply NL with (l := Z.land t 32) (x := u) (j := 24%Z) (ds := digs);
             [ exact MI | exact DIG | lia | exact Hl | unfold zlength; lia | f_equal; lia ]).
      destruct_ands POST. cbv zeta in *.
      match goal with H : rw_cells _ _ (q + -392)%Z [CB 24 ?l] |- _ =>
        rewrite (skipn_all2 digs) in H by (rewrite LDS; lia); rewrite app_nil_r in H; rename H into DIG' end.
      pose proof (rw_cells_bytes_at' _ _ _ _ DIG') as BODY. cbn [cells_bytes cbytes app] in BODY. rewrite app_nil_r in BODY.
      apply bytes_at_app in BODY. destruct BODY as [_ BODY]. rewrite length_firstn, LDS in BODY.
      replace (Z.of_nat (Nat.min (Z.to_nat (24 - zlength (hex_digits (Z.land t 32) u))) 24)) with (24 - zlength (hex_digits (Z.land t 32) u))%Z in BODY by (unfold zlength in *; lia).
      zs. zs. brf K1.
      +
        replace (Z.land fl 8 =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact K1). cbn [negb andb].
        zs. zs. zs. zs. zs. zs. zs. zs.
        destruct Ht as [-> | ->]; cbn [Z.eqb Pos.eqb].
        * jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [48; 120]%Z)
                                 (BA := (q + -392 + (24 - zlength (hex_digits (Z.land 120 32) u)))%Z) (PFXA := 68467%Z));
            [ mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
            | exact BODY | exact HRNG | unfold zlength in *; lia | zl
            | intros mq MIq; exact (pfx_sub mq 7 2 MIq ltac:(lia)) | repeat constructor; lia | lia | zl | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
          match goal with H : SINK _ _ |- _ => exact H end.
        * jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [48; 88]%Z)
                                 (BA := (q + -392 + (24 - zlength (hex_digits (Z.land 88 32) u)))%Z) (PFXA := 68465%Z));
            [ mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
            | exact BODY | exact HRNG | unfold zlength in *; lia | zl
            | intros mq MIq; exact (pfx_sub mq 5 2 MIq ltac:(lia)) | repeat constructor; lia | lia | zl | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
          match goal with H : SINK _ _ |- _ => exact H end.
      +
        replace (Z.land fl 8 =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact K1). cbn [negb andb].
        zs. zs. zs.
        jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [])
                               (BA := (q + -392 + (24 - zlength (hex_digits (Z.land t 32) u)))%Z) (PFXA := 68460%Z));
          [ mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
          | exact BODY | exact HRNG | unfold zlength in *; lia | zl
          | intros mq MIq; exact (pfx_sub mq 0 0 MIq ltac:(lia)) | apply Forall_nil | lia | zl | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
        match goal with H : SINK _ _ |- _ => exact H end.
  Qed.
End PrintfCore.
