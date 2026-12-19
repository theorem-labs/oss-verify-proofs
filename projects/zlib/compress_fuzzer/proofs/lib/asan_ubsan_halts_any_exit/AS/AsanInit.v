(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 136 of its 978 lines of code are new or changed and 134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanInit () := "C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6usp_hiC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6len_avI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6len_evK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init9gap_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init3uE0I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS2uEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init2E0K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4V_S1C56Stdlib6ZArith6BinInt1Z3divC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4V_S2C56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6V_ARGCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6V_ENVCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4V_L0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3V_WC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5V_BRKC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3V_GC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6e_atr8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init5u_sp8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4eaddC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6escaleC47Corelib4Init5Logic8eq_ind_rI45stdpp9bitvector;definitions2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26edenotC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX25mkAluC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24mkMdK4ELinuxProcessSemantics5Riscv5Instr5mulop01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr01C4ELinuxProcessSemantics5Riscv3Sem7mul_divC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S;mkAlu_denotC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S:mkMd_denotC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S:edenot_litC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S7u_add64C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S7u_mul64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AgentLib7u64_litK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z6of_natC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout=block_pad_lenC4ELinuxProcessSemantics?LinuxProcessSem;StackLayoutClaunch_string_bytesC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?block_head_sizeC56Stdlib5Arith8PeanoNat3Nat6moduloC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;block_itemsK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C47Corelib4Init9Datatypes6lengthC47Corelib5Lists7ListDef3nthI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6rseq_zC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib6ZArith4Znat5Nat2Z7inj_modC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith4Znat3N2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9LiaFastAS9zify_doneI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z9mod_smallK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03I47Corelib4Init5Logic5False00K46Stdlib9micromega:ZMicromega;ZArithProof04K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init<model0_factsI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6model0I47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS7fds_stdC4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem3RunAsegments_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct:eager_usedI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS5cs_ok00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3NX0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit5LIMITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init5SINV0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init5argH0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init2R0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init5FULL0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit7if_hullC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6img_loC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6img_hiC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init9brk_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP8BRK_ASLRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec9u64_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init;abytes_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct7A_bytesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6allowAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP8vis_costC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7BANDLENK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS5cs_ok01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init<init_regs_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S7regs_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26s_regsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4a_ssI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26sentry00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX25s_logC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init:init_kn_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S7know_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS2MrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP2knC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6fds_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4a_fdC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP8a_tidsetI47Corelib4Init5Logic2ex00I47Corelib5Lists7ListDef6Forall00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS=resx_entry_okI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6n_resxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS9sum_sizesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP:resx_bytesC56Stdlib6ZArith6BinInt1Z3maxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3KHIC47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init:vtop_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State=mmap_base_minC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init8mb_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State=mmap_base_maxC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit7if_resxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6p_resxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init=resx_bytes_loK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4prod01K47Corelib5Lists7ListDef6Forall02C47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics?LinuxProcessSem5StateApage_round_down_ZC56Stdlib6ZArith6BinInt1Z3minC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib6ZArith6BinInt1Z8min_specI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04K47Corelib5Lists7ListDef6Forall01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init7resx_eqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init8resx_lenC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init8resx_sumC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula06C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5a_yloC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS:maps_matchI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4amap00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6a_mapsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS7hole_okI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS4seps00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS4seps01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra6ivs_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeil:init_sp_okC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra5iv_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanCeilEinit_sp_ok_init_modelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init3inpC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra<model_ivs_wfC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6in_ivsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5mkind00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7am_kindK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5mkind03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5mkind04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS8amap_denK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5mkind02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7am_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6am_lenC4ELinuxProcessSemantics?LinuxProcessSem5State>page_in_rangesC4ELinuxProcessSemantics?LinuxProcessSem5State9page_baseC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit8if_sizesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init=sum_sizes_appC46Stdlib5Lists4List9app_nil_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7a_totszC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlacement<ledger_splitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlacement;kHighMemBegC46Stdlib5Lists4List9in_app_orC47Corelib4Init5Logic5proj1C46Stdlib5Lists4List=Forall_forallC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit6if_resK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic7f_equalI47Corelib7Numbers7BinNums1N00C45stdpp9bitvector;definitions5bv_eqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX22evC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5a_brkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7a_eagerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP8a_abytesK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4MInv01I46Stdlib5Lists4List5NoDup00K46Stdlib5Lists4List5NoDup01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct=page_allowedbI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4MInv00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS3hidC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS8in_ghostC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS5in_swK47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic9False_indC47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec8wrap_memI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX23env00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9AxSymRun39env_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5e_sp0C4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init<edenot_e_sp0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS=edenot_agree'C4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_loC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spC46Stdlib4Bool4Bool8orb_propC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z6leb_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init5atop0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS<lazy_in_mapsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS;iv_disjointC46Stdlib5Lists4List4inclC4ELinuxProcessSemantics?LinuxProcessSem5State=vdso_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State8m_kernelC4ELinuxProcessSemantics?LinuxProcessSem5State8vdso_topI4ELinuxProcessSemantics?LinuxProcessSem5State;KernelBuild00C4ELinuxProcessSemantics?LinuxProcessSem5State9in_kernelC47Corelib4Init5Logic6eq_symC4ELinuxProcessSemantics?LinuxProcessSem5StateCvdso_top_init_modelC46Stdlib5Lists4List9incl_apprC46Stdlib5Lists4List9incl_reflC4ELinuxProcessSemantics?LinuxProcessSem5State@m_channel_reader".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition LIMIT : Z := source_alloc_limit.

Record img_facts (segs : list Segment) (A : atable) (ph : PhdrInfo) : Prop := IMG_FACTS {
  if_ph    : ph_addr_z A = Z.of_N (ph_addr ph) /\ ph_ent_z A = Z.of_N (ph_ent ph) /\ ph_num_z A = Z.of_N (ph_num ph);
  if_hull  : 0 <= img_lo A <= img_hi A /\ img_hi A <= 2 ^ 32 /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0;
  if_top   : reserved_top (segments_reserved segs) = img_hi A;
  if_res   : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
                    (segments_reserved segs);
  if_sizes : sum_sizes (segments_reserved segs) = img_hi A - img_lo A;
  if_rw    : (0 <= rw_lo A /\ 0 <= rw_len A /\ rw_lo A + rw_len A < 2 ^ 64)
             /\ forall m (x : word), rw_lo A <= bv_unsigned x < rw_lo A + rw_len A -> wview segs m x <> None;
  if_shadow : 0 <= shadow_off A <= 2 ^ 47;
  if_resx  : (2 <= n_resx A)%nat /\ (20 <= p_resx A)%nat
}.

Definition stack_image_size (sp top : word) : Z :=
  (bv_unsigned top - bv_unsigned sp)%Z.

Lemma auxv_words_null : forall la ph entry uid gid hw ar ae,
  nth (Z.to_nat (2 * (26 + 2 * rseq_z (la_rseq la))))
      (auxv_words la ph entry uid gid hw ar ae) (Z_to_bv 64 0) = Z_to_bv 64 0
  /\ nth (Z.to_nat (2 * (26 + 2 * rseq_z (la_rseq la)) + 1))
         (auxv_words la ph entry uid gid hw ar ae) (Z_to_bv 64 0) = Z_to_bv 64 0.
Proof. intros [ehdr c msz [|]] ph entry uid gid hw ar ae; split; reflexivity. Qed.

Section Init.
  Variable segs : list Segment.
  Variable A : atable.
  Variable ph : PhdrInfo.
  Variable apc : N.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.

  Variable uid gid : word.
  Variable hw : word.
  Variable groups : list word.
  Variable net : NetQueue.

  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hapc : Z.of_N apc = a_entry A.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.

  Hypothesis Hfit : entry_stack_fits sp argv envp.

  Hypothesis Huid : valid_id uid.
  Hypothesis Hhw : valid_hwcap hw.
  (* the launch input is general in every field valid_input leaves free (nofile, sigmask,
     abort declaration, urandom, kernel build, execfn, SIGPIPE default); the channel reader is true and SIGPIPE is
     not terminal (valid_input pins both); the private /tmp is folded into fs by the caller, as before. *)
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable lim : Z.
  Hypothesis Hlim : LIMIT <= lim.
  Variable kb : KernelBuild.
  Variable efn : list byte.
  Variable sigdef : bool.
  Definition inp : ProcInput :=
    mkProcInput_full argv envp fs stdin uid gid groups net nof sigm hw abt Sv48 urnd [] (recorded_kernel kb)
      efn true sigdef false.

  Hypothesis Hlaunch : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) inp.

  Let rseq : bool := kb_rseq kb.
  Let RZ : Z := rseq_z rseq.
  Let execfn : list byte := efn.
  Let entryw : word := Z_to_bv 64 (Z.of_N apc).
  Let la : LaunchAuxv := launch_auxv inp sp mbase.
  Let top : word := ed_top rdraw.

  Lemma inp_argv : in_argv inp = argv.        Proof. reflexivity. Qed.
  Lemma inp_envp : in_envp inp = envp.        Proof. reflexivity. Qed.
  Lemma inp_uid : in_uid inp = uid.           Proof. reflexivity. Qed.
  Lemma inp_gid : in_gid inp = gid.           Proof. reflexivity. Qed.
  Lemma inp_hwcap : in_hwcap inp = hw.        Proof. reflexivity. Qed.
  Lemma inp_kernel : in_kernel inp = recorded_kernel kb. Proof. reflexivity. Qed.
  Lemma inp_execfn : in_execfn inp = execfn.  Proof. reflexivity. Qed.
  Lemma inp_rseq : kb_rseq (in_kernel inp) = rseq. Proof. reflexivity. Qed.
  Lemma la_rseq_eq : la_rseq la = rseq.       Proof. reflexivity. Qed.
  Lemma RZ_range : 0 <= RZ <= 1.              Proof. exact (rseq_z_range rseq). Qed.
  Lemma auxv_count_RZ : Z.of_nat (auxv_count rseq) = 27 + 2 * RZ.
  Proof. unfold RZ, rseq, rseq_z, auxv_count. destruct (kb_rseq kb); reflexivity. Qed.

  Let bsb := entry_stack_image inp mbase ph entryw sp rdraw.
  (* at the whole image is bsb. *)
  Let SIMG := bsb.
  Let usp := bv_unsigned sp.
  (* CEIL is AsanPlanCore's constant (our stack-window design), not a run parameter. *)
  Lemma ceil_le_sp : CEIL <= usp - stack_max_size.
  Proof.
    destruct Hsp as (Hlo & _ & _). unfold sp_window_lo in Hlo. unfold CEIL, stack_max_size, usp in *. lia.
  Qed.

  Let utop := bv_unsigned top.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let L0 := Z.of_nat (length (nth 0 argv [])).
  Let L1 := Z.of_nat (length (nth 1 argv [])).
  Let G := Z.of_nat (block_items argv envp mod 2).
  Let CHEAD := Z.of_nat (block_head_size rseq argv envp).
  Let LSTR := Z.of_nat (launch_string_bytes argv envp execfn).
  Let W := Z.of_nat (block_pad_len rseq sp top argv envp execfn).
  Let STR0 := usp + CHEAD + W.

  Definition vals0 : list word :=
    [Z_to_bv 64 (usp / 32768); Z_to_bv 64 argc; Z_to_bv 64 envc; Z_to_bv 64 L0; Z_to_bv 64 W;
     Z_to_bv 64 (bv_unsigned brk0 / 4096); Z_to_bv 64 ((usp mod 32768) / 16); Z_to_bv 64 L1; uid; hw;
     (* rows 50/51 (K): their split (no V_SP; S2 = (usp mod 32768) / 16); V_G = 10, then
        V_GID, V_EHDR, V_EFN, the auxv values musl stores (as the twin's port) *)
     Z_to_bv 64 G;
     gid; vdso_text_base (recorded_kernel kb) sp mbase; at_execfn_ptr top execfn].
  Definition E0 : env := Env (fun n => nth n vals0 (Z_to_bv 64 0))
                             (fun k => if Nat.eqb k K_RND then at_random_bytes (ed_random rdraw) else []).

  Definition argH0 (E : env) (a : word) : bool :=
    let z := bv_unsigned a in
    (((usp + 8 * argc + 16 <=? z) && (z <? usp + 8 * argc + 8 * envc + 24))
     || ((STR0 <=? z) && (z <? utop)))%bool.

  Definition SINV0 (E : env) (M : word -> option byte) : Prop :=
    (forall n, (n < NX0)%nat -> ev E n = ev E0 n)
    /\ (forall a, argH0 E a = true -> M a = wrap_mem inp mbase ph entryw sp rdraw a).

  Lemma argH0_high : forall E a, argH0 E a = true -> CEIL <= bv_unsigned a.
  Proof using Hsp Hva apc.
    intros E a H. unfold argH0 in H. pose proof ceil_le_sp as HCs. unfold stack_max_size in HCs.
    pose proof (valid_argv_len argv Hva).
    assert (HC : 0 <= CHEAD) by (unfold CHEAD; lia).
    assert (HW : 0 <= W) by (unfold W; lia).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0 in H; lia.
  Qed.

  Lemma argH0_agree : forall E E' a, env_agree NX0 E E' -> argH0 E a = argH0 E' a.
  Proof using . reflexivity. Qed.

  Lemma SINV0_frame : forall E M M', (forall a, argH0 E a = true -> M' a = M a) -> SINV0 E M -> SINV0 E M'.
  Proof using . intros E M M' Hf [H1 H2]. split; [exact H1|]. intros a Ha. rewrite (Hf a Ha). apply H2. exact Ha. Qed.

  Lemma SINV0_agree : forall E E' M, env_agree NX0 E E' -> SINV0 E M -> SINV0 E' M.
  Proof using .
    intros E E' M [Hag _] [H1 H2]. split; [|exact H2]. intros n Hn. rewrite <- (Hag n) by (unfold NX0 in *; lia). apply H1. exact Hn.
  Qed.

  Lemma Hlo' : (sp_window_lo <= bv_unsigned sp)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hhi' : (bv_unsigned sp <= sp_window_hi)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hal' : (bv_unsigned sp mod 16 = 0)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hav0 : (0 < length argv)%nat. Proof using G Hva LSTR RZ STR0 apc envc utop. destruct Hva as [[? ?] _]; lia. Qed.

  Lemma len_av : 1 <= argc <= 1024.
  Proof using G Hva L0 L1 LSTR RZ STR0 apc envc utop. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof using G Hve L0 L1 LSTR RZ STR0 apc argc utop. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof using Hsp. unfold usp. destruct Hsp as [H _]. exact H. Qed.
  Lemma usp_al : usp mod 16 = 0.
  Proof using Hsp. unfold usp. destruct Hsp as (_ & _ & H). exact H. Qed.

  Lemma gap_range : 0 <= G <= 1.
  Proof. unfold G. pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia. Qed.

  Lemma chead_eq : CHEAD = 8 * argc + 8 * envc + 472 + 32 * RZ + 8 * G.
  Proof.
    pose proof (AUXSZ_of rseq) as HA. unfold AUXSZ in HA. change (rseq_z rseq) with RZ in HA.
    unfold CHEAD, G, argc, envc, block_head_size, block_items.
    lia.
  Qed.

  Lemma chead_range : 480 <= CHEAD <= 10752.
  Proof.
    pose proof chead_eq. pose proof len_av. pose proof len_ev. pose proof gap_range. pose proof RZ_range. lia.
  Qed.

  Lemma lstr_lo : 2 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map]. rewrite !length_app. cbn [length]. lia.
  Qed.

  Lemma s0_in_strings : L0 + 1 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes, L0.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map nth]. rewrite !length_app. cbn [length]. lia.
  Qed.

  Lemma lstr_hi : LSTR + 8 * argc + 8 * envc <= 2097152.
  Proof.
    destruct Hlaunch as [_ Hb]. unfold launch_bytes, e2big_limit in Hb.
    rewrite inp_argv, inp_envp, inp_execfn in Hb. unfold LSTR, argc, envc. lia.
  Qed.

  Lemma pad_bounds_Z : 0 <= utop - 8 - LSTR - usp - CHEAD <= 4110.
  Proof.
    destruct Hlau as (_ & Hsw & _). destruct Hsw as (_ & Hslo & Hshi).
    unfold launch_sp_lo, launch_sp_hi, align_down16 in Hslo, Hshi.
    rewrite inp_argv, inp_envp, inp_execfn, inp_rseq in Hslo, Hshi.
    change (ed_top rdraw) with top in Hslo, Hshi.
    fold LSTR in Hslo, Hshi. fold CHEAD in Hslo, Hshi. fold utop usp in Hslo, Hshi.
    pose proof (Z.mod_pos_bound (utop - 8 - LSTR) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (utop - 8 - LSTR - 4095) 16 ltac:(lia)).
    lia.
  Qed.

  Lemma pad_eq : W = utop - 8 - LSTR - usp - CHEAD.
  Proof.
    pose proof pad_bounds_Z.
    unfold W, block_pad_len, LSTR, CHEAD, utop, usp in *.
    rewrite Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma pad_range : 0 <= W <= 4110.
  Proof. pose proof pad_bounds_Z. pose proof pad_eq. lia. Qed.

  Lemma length_bsb_eq : Z.of_nat (length bsb) = stack_image_size sp top.
  Proof using Hlau entryw ph.
    unfold bsb, stack_image_size.
    exact (length_entry_stack_image_launch Sv48 inp mbase ph entryw sp brk0 rdraw Hlau).
  Qed.

  Lemma length_bsb_sum : Z.of_nat (length bsb) = CHEAD + W + LSTR + 8.
  Proof.
    pose proof pad_eq. rewrite length_bsb_eq. unfold stack_image_size. fold utop usp. lia.
  Qed.

  Lemma bsb_nw : usp + Z.of_nat (length bsb) < 2 ^ 64.
  Proof.
    unfold usp, bsb.
    exact (entry_stack_image_no_wrap Sv48 inp mbase ph entryw sp brk0 rdraw Hlau).
  Qed.

  Lemma bsb_len_hi : Z.of_nat (length bsb) <= 2101782.
  Proof. unfold bsb. exact (bsb_bound Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau). Qed.

  Lemma usp_fit : usp + Z.of_nat (length bsb) <= 2 ^ 47.
  Proof using G Hlau L0 L1 LSTR RZ STR0 argc entryw envc ph utop.
    rewrite length_bsb_eq. unfold stack_image_size. fold utop usp.
    pose proof (entry_page_top_within_window Sv48 inp mbase sp brk0 rdraw Hlau) as H.
    unfold entry_page_top, va_stack_top, sp_window_hi in H. fold top utop in H. lia.
  Qed.

  Lemma bsb_ge : 8 * argc + 8 * envc + 482 <= Z.of_nat (length bsb).
  Proof using G Hfit Hlau Hva L0 L1 LSTR RZ STR0 entryw ph utop.
    pose proof length_bsb_sum. pose proof chead_eq. pose proof lstr_lo. pose proof pad_range.
    pose proof gap_range. pose proof RZ_range. lia.
  Qed.

  Lemma str0_hi : STR0 + LSTR + 8 = utop.
  Proof. unfold STR0. pose proof pad_eq. lia. Qed.


  Lemma brk_range : img_hi A <= bv_unsigned brk0 <= img_hi A + BRK_ASLR /\ bv_unsigned brk0 mod 4096 = 0.
  Proof using G Hbrk IMG L0 L1 LSTR RZ STR0 apc argc envc utop.
    destruct Hbrk as (H1 & H2 & H3). unfold brk_aslr_max in H2. unfold page_size in H3.
    rewrite (if_top _ _ _ IMG) in H1, H2. unfold BRK_ASLR. lia.
  Qed.

  Lemma usp_hi : usp + 192 <= 2 ^ 47.
  Proof using G Hfit Hlau Hva Hve L0 L1 LSTR RZ STR0 argc bsb envc utop. pose proof usp_fit. pose proof bsb_ge. pose proof len_av. pose proof len_ev. lia. Qed.

  Lemma uE0 :
    uE E0 (EVar V_S1) = usp / 32768 /\ uE E0 (EVar V_S2) = (usp mod 32768) / 16
    /\ uE E0 (EVar V_ARGC) = argc /\ uE E0 (EVar V_ENVC) = envc /\ uE E0 (EVar V_L0) = L0
    /\ uE E0 (EVar V_W) = W /\ uE E0 (EVar V_BRK) = bv_unsigned brk0 / 4096
    /\ uE E0 (EVar V_G) = G.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof gap_range.
    pose proof (u64_range brk0) as [B1 B2].
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. }
    unfold uE. cbn [edenot E0 ev nth vals0 V_S1 V_S2 V_ARGC V_ENVC V_L0 V_W V_BRK V_G].
    rewrite !u64_lit by lia. repeat split; reflexivity.
  Qed.

  Lemma uE0_envc : uE E0 (EVar V_ENVC) = envc.
  Proof. destruct uE0 as (_ & _ & _ & H & _). exact H. Qed.

  Lemma L1_range : 0 <= L1 <= 131071.
  Proof using G Hva L0 LSTR RZ STR0 apc argc envc utop.
    unfold L1. destruct (Nat.lt_ge_cases 1 (length argv)) as [Hl|Hl].
    - pose proof (valid_argv_str_len argv 1 Hva Hl). lia.
    - rewrite nth_overflow by lia. cbn. lia.
  Qed.

  Lemma uE0_L1 : uE E0 (EVar V_L1) = L1.
  Proof using Hva apc. pose proof L1_range. unfold uE. cbn [edenot E0 ev nth vals0 V_L1]. rewrite u64_lit by lia. reflexivity. Qed.

  Lemma uE0_uid : uE E0 (EVar V_UID) = bv_unsigned uid.
  Proof using . reflexivity. Qed.

  Lemma edenot_hw : hw = edenot E0 (EVar V_HW).
  Proof. reflexivity. Qed.
  Lemma uE0_hw : uE E0 (EVar V_HW) = bv_unsigned hw.
  Proof. reflexivity. Qed.
  Lemma hw_range : 0 <= bv_unsigned hw <= 0x3FFFFF.
  Proof. destruct Hhw as [Hx | Hx]; rewrite Hx; split; vm_compute; intros Hc; discriminate Hc. Qed.

  Lemma u_e_sp0 : uE E0 e_sp0 = usp.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _).
    unfold e_sp0, eadd, escale, uE in *. rewrite mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma edenot_e_sp0 : edenot E0 e_sp0 = sp.
  Proof using Hfit Hlau Hsp Hva Hve bsb. apply bv_eq. exact u_e_sp0. Qed.

  Lemma argH0_high2 : forall E M a, SINV0 E M -> argH0 E a = true -> uE E e_sp0 <= bv_unsigned a.
  Proof.
    intros E M a [HE _] H.
    assert (U : uE E e_sp0 = uE E0 e_sp0).
    { unfold e_sp0, eadd, escale, uE. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit. cbn [edenot].
      rewrite !HE by (unfold NX0, V_S1, V_S2; lia). reflexivity. }
    rewrite U, u_e_sp0. unfold argH0 in H. pose proof (valid_argv_len argv Hva).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0, CHEAD, W in H |- *; lia.
  Qed.

  Lemma u_sp8 : uE E0 (eadd (escale 4096 (EVar V_S1)) (escale 2 (EVar V_S2))) = usp / 8.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _).
    unfold eadd, escale, uE in *. rewrite mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_envp : uE E0 e_envp = usp + 8 * argc + 16.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. destruct uE0 as (_ & _ & U3 & _).
    pose proof u_e_sp0 as US. unfold e_envp, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite US, U3.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_auxv : uE E0 e_auxv = usp + 8 * argc + 8 * envc + 24.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. destruct uE0 as (_ & _ & _ & U4 & _).
    pose proof u_e_envp as UE. unfold e_auxv, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UE, U4.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_atrandom : uE E0 (e_atrandom RZ) = usp + CHEAD - 16.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof gap_range. pose proof chead_eq. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & _ & _ & U8).
    pose proof u_e_auxv as UA. unfold e_atrandom, eadd, eaddz, escale, uE, AUXSZ in *.
    rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UA, U8. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str0 : uE E0 (e_str0 RZ) = STR0.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof chead_eq. pose proof gap_range. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & U6 & _).
    pose proof u_e_atrandom as UA. unfold e_str0, eadd, eaddz, uE, STR0 in *.
    rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64, !u64_lit by lia. rewrite UA, U6. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str1 : uE E0 (e_str1 RZ) = STR0 + L0 + 1.
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof chead_eq. pose proof gap_range. pose proof bsb_ge. pose proof RZ_range.
    pose proof length_bsb_sum. pose proof lstr_hi.
    destruct uE0 as (_ & _ & _ & _ & U5 & _).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    pose proof u_e_str0 as US. unfold e_str1, eadd, eaddz, uE, STR0 in *. rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64, !u64_lit by lia. rewrite US, U5. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_atr8 : uE E0 e_atr8 = usp / 8 + argc + envc + G.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    ltac2:(KReplay.run1 (kr_t_AsanInit ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001NS10g001jS11g002HS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g002mS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13g003RS14O1O1S15O1O1O1O1O1O1O1S16O1S17O1O1O1O1O1S18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S19p,3uspO2g0047Q10g005US1:p,3uspQ11Q12Q12Q12Q12Q12Q12Q13Q14O1O1S1;O1S1<O1S1=O1S1>O1O1O1S1?O2g0062S1@Q11Q12Q14O1O1S1AQ11Q13Q13Q13Q13Q12Q14O1O1S1BO1S1CO1S1DO1S1EO1S1FO2S1GO2g006Og007mS1HQ10Q11Q14O1p,4argcO2Q10p,4argcQ11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q14O1O1S1IO1S1JO1S1KO1O1S1LO1O1S1MO1O1S1NO1S1OO2O2g008HQ1HQ10g009fS1Pp,4envcO2S1QQ10p,4envcQ11Q1MO1S1RO2O2g00:DQ1HQ10Q1Pp,1GO2Q10p,1GQ11Q14O1O2O2g00;eQ1Hg00=@S1Sg00=ZS1Tg00>8S1Ug00?VS1Vg00A0S1Wg00BOS1XO1O2g00CiS1Yp,3uspQ11Q12Q12Q12Q12Q12Q1NO1O1S1ZO1O1O1S1[O1S1\O2S1]O3S1^Q1HQ1SQ1TQ1UQ1VQ1Wg00DFS1_O1O2Q1Yg00E`S1`p,3uspQ1\O2S1aQ11Q1KO1S1bO2S1cO3S1dQ1HQ1SQ1TQ1UQ1VQ1Wg00F@S1eO1O2p,4argcO3S1fQ1HQ1SQ1TQ1UQ1VQ1Wg00G\S1gO1O2p,4envcO3S1hQ1HQ1SQ1TQ1UQ1VQ1Wg00I8O1O2p,2L0O3S1iQ1HQ1SQ1TQ1UQ1VQ1Wg00JRO1O2p,1WO3S1jQ1HQ1SQ1TQ1UQ1VQ1Wg00KkO1O2Q1Yg00MFS1kg00N0S1lQ1LO1S1mp,4brk0O2S1nQ11Q1ZO1S1oO2S1pO3S1qQ1SQ1TQ1UQ1VQ1Wg00NNS1rO1O2p,1GO3S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2Q1HQ1^Q1yQ1SQ1TQ1UQ1Vg00OgO2Q1:Q1:Q1:Q1Yp,3uspQ11Q1JO1S1zO2S1{p,4argcO2p,4envcO2p,1GO2S1|O3S1}f0Q1^Q1yQ1HQ1dQ1xQ1}f0Q1dQ1xQ1HQ1fQ1wQ1}f0Q1fQ1wQ1HQ1hQ1vQ1}f0Q1hQ1vQ1HQ1iQ1uQ1}f0Q1iQ1uQ1HQ1jQ1tQ1}f0Q1jQ1tQ1HQ1qQ1sQ1}f0Q1qQ1sg00QCQ1SQ1TQ1UQ1Vg00R`g00T:S1~Q1oQ1WQ1XO1O2Q1~Q1AQ1WQ1_O1O2O2O2Q1{O3g00UVS20g00V4S21Q1mO1S22g00VWS23g00W?S24g00WkS25Q1Vg00YJS26Q24g00ZhS27g00\ES28g00]1S29Q1oO1S2:Q1WQ1XO1O3S2;Q27Q28Q29Q1AO1S2<Q1WQ1_O1O3S2=O3S2>O2S2?Q25Q1VQ26Q24Q1WQ1eO1Q26Q24Q1WQ1gO1Q1WQ1rO1O3S2@O3S2AO2S2BO3Q22Q1SQ1TQ1kQ1mf0O2S2CQ1|O3i201bpB0120Q20Q22Q23Q24Q25Q1VQ2;O2S2DQ25Q1VQ2=O2S2EO3S2FQ22Q1SQ1TQ1kQ1mQ23Q24f0Q2BO3O2Q1|O3pB0120Q20Q22Q23Q24Q25Q1VQ1WQ1eO1O2S2GQ25Q1VQ2@O2S2HO3Q22Q1SQ1TQ1kQ1mQ23Q24Q2Ff0O3O2Q1|O3pB0120Q20Q22Q23Q24Q25Q1VQ1WQ1gO1O2S2IQ25Q1VQ1WQ1rO1O2S2JO3S2KQ22Q1SQ1TQ1kQ1mQ23Q24Q2FQ23Q24Q2Gf0O3O3O2Q1|O3pB0120Q20Q22g00^PS2LQ1mQ28Q25Q1VQ2:O2S2MQ25Q1VQ1WQ1XO1O2S2NO4S2OQ22Q1SQ1TQ1kQ1mQ23Q24Q23Q24f0Q2EO3S2PQ23Q24Q2GQ2KO3S2QO3O2Q1|O3pB0120Q20Q22Q2LQ1mQ28Q25Q1VQ2<O2S2RQ25Q1VQ1WQ1_O1O2S2SO4S2TQ22Q1SQ1TQ1kQ1mQ23Q24Q23Q24Q2Of0O3S2UQ2QO3O2Q1|O3pB0120Q20Q22g00_:S2VQ1mQ1oO2S2WQ22Q1SQ1TQ1kQ1mQ23Q24Q23Q24Q2LQ1mQ28f0Q2NO4Q2TO3S2XQ2QO3O2Q1|O3pB0120Q20Q22Q2VQ1mQ1AO2S2YQ22Q1SQ1TQ1kQ1mQ23Q24Q23Q24Q2LQ1mQ28Q2WQ2NO4S2ZQ2LQ1mQ28f0Q2SO4O3S2[Q2QO3O2Q1|O3pB0120Q20Q1TQ1`Q1:Q1kQ1mQ23Q24Q2ZQ2LQ1mQ28Q2YQ2SO4S2\O3S2]O2S2^Q1kQ1mQ2QO2S2_O2Q1@Q1AQ11Q1LO1S2`O2S2aO2Q1TQ1SQ1Tf0Q1|O3i211zpB0121S2bQ20Q1TQ1`Q1:Q1kQ1mQ2ZO2S2cQ1kQ1mQ2\O2S2dO2Q2aO2S2eQ1TQ1SQ1TQ1`Q1:f0Q2_O2Q2aO2Q1|O3pB0121Q20Q1TQ1`Q1:Q1kQ1mQ2GO2S2fQ1kQ1mQ2KO2S2gO2Q2aO2Q1TQ1SQ1TQ1`Q1:Q2ef0O2Q2aO2Q1|O3pB0121Q20Q1TQ1`Q1:Q1kQ1mQ2IO2S2hQ1kQ1mQ2JO2S2iO2Q2aO2S2jQ1TQ1SQ1TQ1`Q1:Q2eQ1`Q1:Q2ff0O2Q2aO2O2Q2aO2Q1|O3pB0121Q20Q1TQ1`g00_`S2kQ1kQ1mQ2WO2S2lQ1kQ1mQ2NO2S2mO2S2nQ2aO2S2oQ1TQ1SQ1TQ1`Q1:Q1`Q1:f0Q2dO2Q2aO2S2pQ1`Q1:Q2fQ2jO2Q2aO2S2qO2Q2aO2Q1|O3pB0121Q20Q1TQ1`Q2kQ1kQ1mQ2YO2S2rQ1kQ1mQ2SO2S2sO2S2tQ2aO2S2uQ1TQ1SQ1TQ1`Q1:Q1`Q1:Q2of0O2Q2aO2S2vQ2qO2Q2aO2Q1|O3pB0121Q20Q1TQ1oQ1TQ1SQ1TQ1`Q1:Q1`Q1:Q1`Q2kf0Q2mO2Q2aO2Q2uO2Q2aO2S2wQ2qO2Q2aO2Q1|O3pB0121Q20Q1TQ1AQ1TQ1SQ1TQ1`Q1:Q1`Q1:Q1`Q2kQ1oQ2mO2S2xQ2aO2S2yQ1`Q2kf0Q2sO2Q2aO2O2Q2aO2S2zQ2qO2Q2aO2Q1|O3pB0121g00`=S2{Q22Q2?Q22Q1SQ1TQ2CQ1{O3pB0120f0Q2Fg00`YS2|Q1VQ24Q2;Q2=O4S2}O6Q1SQ1TQ1kQ1mQ2FO2Q1{O3Q2{Q22Q2DQ22Q1SQ1TQ1kQ1mQ2PO2Q1{O3pB0120f0Q2Og00bCS2~Q1VQ28Q2:Q1WQ1XO1O4S30O6Q1SQ1TQ1kQ1mQ23Q24Q2OQ2EO3O2Q1{O3Q2{Q22Q2EQ22Q1SQ1TQ1kQ1mQ2UO2Q1{O3pB0120f0Q2TQ2~Q1VQ28Q2<Q1WQ1_O1O4S31O6Q1SQ1TQ1kQ1mQ23Q24Q2OQ2TO3O2Q1{O3Q2{Q22Q2MQ22Q1SQ1TQ1kQ1mQ2XO2Q1{O3pB0120f0Q2Wg00clS32Q1VQ1oO2S33O6Q1SQ1TQ1kQ1mQ23Q24Q2ZQ2TO3O2Q1{O3Q2{Q22Q2RQ22Q1SQ1TQ1kQ1mQ2[O2Q1{O3pB0120f0Q2YQ32Q1VQ1AO2S34O6Q1SQ1TQ2^Q1{O3Q2{Q1TQ2^Q1TQ1SQ1Tf0Q1{O3pB0121S35f0Q2eg00eUS36Q2ZQ2\O2S37O6Q1SQ1TQ2eQ1{O3Q2{Q1TQ2cQ1TQ1SQ1TQ2pQ1{O3pB0121f0Q2og00g;S38Q2WQ2NO2S39O6Q1SQ1TQ1`Q1:Q2oQ2dO2Q2aO2Q1{O3Q2{Q1TQ2dQ1TQ1SQ1TQ2vQ1{O3pB0121f0Q2uQ38Q2YQ2SO2S3:O6Q1SQ1TQ1`Q1:Q2oQ2uO2S3;Q2aO2S3<Q1{O3Q2{Q1TQ2lQ1TQ1SQ1TQ2wQ1{O3pB0121f0Q1og00haS3=Q1og00j;S3>Q1TQ1:Q1:p,3uspp,5CHEADO2p,1WO2S3?O2Q1SQ1Tp,4STR0Q3?O3S3@eS3AQ3@Q3>Q1Tg00jUS3Bg00k5p,4rseqp,2spp,3topp,4argvp,4envpp,6execfnO6S3CO1S3DO2Q1SQ1Tp,1WQ3DO3S3EeS3FQ3EQ3>Q1TQ3Bg00l7p,4argvp,4envpp,6execfnO3S3GO1S3HO2Q1SQ1Tp,4LSTRQ3HO3S3IeS3JQ3IQ3>Q1TQ3Bg00m?p,4rseqp,4argvp,4envpO3S3KO1S3LO2Q1SQ1Tp,5CHEADQ3LO3S3MeS3NQ3MQ3>Q1TQ3Bg00nCS3Og00nfp,4argvp,4envpO2S3Pg00ofS3QQ3Qg010ES3RO1O1S3SO2S3TO1S3UO2Q1SQ1Tp,1GQ3UO3S3VeS3WQ3VQ3>Q1TQ3Bg010dS3XQ21Q1lQ1JO1O1S3Yg011DS3Zg011`S3[Q3YO1S3\Q3QQ3RO1p,4argvg012@S3]Q3YO1S3^O4O2S3_O1S3`O2Q1SQ1Tp,2L1Q3`O3S3aeS3bQ3aQ3>Q1TQ3BQ3XQ3YQ3ZQ3\Q3Rp,4argvQ3^O4O2S3cO1S3dO2Q1SQ1Tp,2L0Q3dO3S3eeS3fQ3eQ3>Q1TQ3BQ3XQ3\p,4envpO2S3gO1S3hO2Q1SQ1Tp,4envcQ3hO3S3ieS3jQ3iQ3>Q1TQ3BQ3XQ3\p,4argvO2S3kO1S3lO2Q1SQ1Tp,4argcQ3lO3S3meS3nQ3mQ3>Q1TQ1kQ1mp,3topO2S3oO2Q1SQ1Tp,4utopQ3oO3S3peS3qQ3pQ3>Q1TQ1kQ1mp,2spO2S3rO2Q1SQ1Tp,3uspQ3rO3S3seS3tQ3sQ3>Q1Tg012`S3up,4rseqO1O2Q1SQ1Tp,2RZQ3up,4rseqO1O3S3veS3wQ3vg014<Q3VQ1SQ1Tp,1GQ1`Q3BQ3PO1S3xQ1AO2S3yO3S3zg014cQ1TQ1TQ1SQ1TO1Q1Tf0i221xpB0122Q1SQ1TO1Q1TQ1Tg015HQ1SQ1Tf1f0O3O1i231ypB0123pB0122p,1Gp,1GQ3>Q1Tp,1GO2Q3UQ1Tf0pB0122Q3yO1g015fg016KS3{Q1TQ1TQ1TQ3BQ3BQ1Tf0pB0122Q1Tf0pB0122Q3{Q3>Q1TQ3Bf0O1O2pB0122Q3TQ3yg016jQ3{Q3{Q3{Q1TQ1TQ1TQ3OQ3BQ3BQ3BQ1`g017PQ3PQ3xQ3>Q1TQ3xO2Q3SQ1AQ3>Q1TQ1AO2OBO<O<f7O4S3|Q3zg0183S3}Q3_O1S3~Q10Q1PQ3`O2S40g018XS41p,3apcO1Q10Q1Pg019;p,3apcO1O2S42Q3}Q3CO1S43Q10Q1PQ3DO2S44Q3}Q3cO1S45Q10Q1PQ3dO2S46Q3}Q3kO1S47Q10Q1PQ3lO2S48Q3}Q3GO1S49Q10Q1PQ3HO2S4:Q3}Q3gO1S4;Q10Q1PQ3hO2S4<Q3}Q3KO1S4=Q10Q1PQ3LO2S4>Q3}Q3PO1S4?Q10Q1PQ3xO2S4@g019YS4AQ2tQ2aO2S4BQ10Q1PQ2tO2Q10Q1PQ2aO2S4CQ10Q1PQ2uO2S4DpB1000pB1000S4EQ4Ap,3uspQ1\O2S4FQ10Q1Pp,3uspO2S4GQ10Q1PQ1\O2S4HQ10Q1PQ1aO2S4IpB1000pB1000S4Jg01:JS4KQ1nQ1oO2S4LQ10Q1PQ1nO2Q10Q1PQ1oO2S4MQ10Q1PQ1pO2pB1000pB1000S4NQ4AQ3;Q2aO2Q10Q1PQ3;O2Q4CQ10Q1PQ3<O2S4OpB1000pB1000Q4Kp,3uspQ1zO2S4PQ4GQ10Q1PQ1zO2Q10Q1PQ1{O2pB1000pB1000S4QQ4Kp,3uspQ1\O2S4RQ4GQ4HQ10Q1PQ1]O2pB1000pB1000S4Sg01;;S4TQ1AQ1FO2S4Ug01;cS4VQ1PQ1AO2S4WQ10Q1PQ1FO2Q4VQ1PQ1GO2pB1000pB1000S4XQ10Q1PQ1AO2S4Yg01<?S4Zg01<[S4[Q1AQ1Ff1O3pB0000i242HapB0124S4\Q4YQ4ZQ10Q1PQ1GO2pB1000pB1124S4]Q4AQ3xQ1Af8O3S4^Q4YQ10Q1PQ3yO2S4_pB1000S4`Q4TQ1AQ2`O2S4aQ4WQ10Q1PQ2`O2Q4VQ1PQ2aO2S4bpB1000pB1000S4cQ4YQ4ZQ4[Q1AQ2`f1O3pB0000pB0124S4dQ4YQ4ZQ4CpB1000pB1124S4eQ4KQ1aQ1bO2S4fQ4IQ10Q1PQ1bO2S4gQ10Q1PQ1cO2pB1000pB1000S4hQ4AQ2nQ2aO2Q10Q1PQ2nO2Q4CQ10Q1PQ2oO2S4ipB1000pB1000g01=?S4jQ1aQ1bO2S4kg01=`S4lQ1SQ1TQ1bQ1PO3S4mO1Q1SQ1TQ1aQ1:Q2kQ1bQ1cO2Q1`Q1aQ1bO2S4nO2O3pB1000S4og01>9S4pQ1aQ1bQ3>g01>`g01?FO2S4qQ4VQ1PQ1bO2eO3S4rQ1HQ10Q1PQ4nO2Q4VQ4nQ1bO2S4sO2S4tg01?lS4ug01@HS4vQ1aQ1bO2S4weS4xQ4wQ4jp,3uspQ1\O2S4yQ4lQ1SQ1TQ1\Q1PO3S4zO1Q1SQ1Tp,3uspQ1:Q2kQ1\Q1]O2Q1aO2O3pB1000S4{Q4pp,3uspQ1\Q4qQ4VQ1PQ1\O2eO3S4|Q1HQ4IQ4VQ1aQ1\O2O2S4}Q4uQ4vp,3uspQ1\O2S4~eS50Q4~Q4jp,3uspQ1zO2S51Q4lQ1SQ1TQ1zQ1PO3S52O1Q1SQ1Tp,3uspQ1:Q2kQ1zQ1{O2Q1`p,3uspQ1zO2S53O2O3pB1000S54Q4pp,3uspQ1zQ4qQ4VQ1PQ1zO2eO3S55Q1HQ10Q1PQ53O2Q4VQ53Q1zO2O2S56Q4uQ4vp,3uspQ1zO2S57eS58Q57Q4jQ1nQ1oO2S59Q4lQ1SQ1TQ1oQ1PO3O1Q1SQ1TQ1nQ1:Q2kQ1oQ1pO2Q1`Q1nQ1oO2S5:O2O3pB1000S5;Q4pQ1nQ1oQ4qQ4VQ1PQ1oO2eO3S5<Q1HQ10Q1PQ5:O2Q4VQ5:Q1oO2O2S5=Q4uQ4vQ1nQ1oO2S5>eS5?Q5>Q4jQ2nQ2aO2Q4lQ1SQ1TQ2aQ1PO3S5@O1S5AQ1SQ1TQ2nQ1:Q2kQ2aQ1YQ2nQ2aO2O2Q2oO2O3pB1000Q4pQ2nQ2aQ4qQ4beS5BO3Q1HQ4iQ4VQ2oQ2aO2O2Q4uQ4vQ2nQ2aO2S5CeQ5CQ4jQ3xQ1AO2S5DQ4lQ1SQ1TQ1AQ1PO3O1Q1SQ1TQ3xQ1:Q2kQ1AQ1YQ3xQ1AO2O2Q3yO2O3pB1000S5EQ4pQ3xQ1AQ4qQ4WeO3S5FQ1HQ4_Q4VQ3yQ1AO2O2S5GQ4uQ4vQ3xQ1AO2S5HeS5IQ5HQ4jQ2tQ2aO2S5JQ5AQ1SQ1TQ2tQ1:Q2kQ2aQ1YQ2tQ2aO2O2Q2uO2O3pB1000S5KQ4pQ2tQ2aQ5BO3S5LQ1HQ4DQ4VQ2uQ2aO2O2S5MQ4uQ4vQ2tQ2aO2S5NeS5OQ5NQ4jQ3;Q2aO2Q5AQ1SQ1TQ3;Q1:Q2kQ2aQ1YQ3;Q2aO2O2Q3<O2O3pB1000Q4pQ3;Q2aQ5BO3Q1HQ4OQ4VQ3<Q2aO2O2Q4uQ4vQ3;Q2aO2S5PeQ5PQ3]g01AeS5QO1Q3[Q5QO1g01BQS5RQ1TO1g01BoS5SQ1TO1g01CMS5Tg01D1S5UQ1TO1g01D\S5Vg01E;S5WQ5Wg01E[S5Xg01F;S5YQ5UQ1TO1Q5VQ5WQ5WQ5Xg01F_S5ZQ1Tg01GJS5[Q1TQ1PO2S5\g01GmS5]Q5[Q1TQ1oO2S5^O4g01HTS5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5^g01I4S5`g01I[S5aQ1TQ5[Q1TQ1AO2S5bQ1mO3S5cO4Q5_O7O7g01J>Q5UQ1TO1Q5XO2S5dg01J`f0f2Q3>g01KRS5eg01L2S5fO2Q1SQ5eg01LRf0f2O2Q5fO3dg01M>Q1TQ1Pf1O3O4S5gi254__ffpB2125i268__varmappB2126i275__witpB2127Q1HQ4MQ4VQ1oQ2aO2O2S5hf0i287__arithpB2128Q5heS5ii293H27pB2129i2:3H26pB212:i2;3H25pB212;i2<3H24pB212<i2=3H23pB212=i2>3H22pB212>i2?3H21pB212?i2@3H20pB212@i2A3H19pB212Ai2B3H18pB212Bi2C3H17pB212Ci2D3H16pB212Di2E3H15pB212Ei2F3H14pB212Fi2G3H13pB212Gi2H3H12pB212Hi2I3H11pB212Ii2J3H10pB212Ji2K2H9pB212Ki2L2H8pB212Li2M2H7pB212Mi2N2H6pB212Ni2O2H5pB212Oi2P2H4pB212Pi2Q7__sat10pB212Qi2R7__sat11pB212Ri2S7__sat12pB212Si2T7__sat13pB212Ti2U7__sat14pB212Ui2V7__sat15pB212Vi2W7__sat16pB212Wi2X7__sat17pB212Xi2Y7__sat18pB212Yi2Z7__sat19pB212Zi2[7__sat20pB212[i2\7__sat21pB212\i2]7__sat22pB212]i2^5cstr7pB212^i2_5cstr6pB212_i2`5cstr5pB212`i2a5cstr4pB212ai2b5cstr3pB212bi2c5cstr2pB212ci2d5cstr1pB212di2e5cstr0pB212ei2f4cstrpB212fi2g6heq_G0pB212gi2h6heq_RZpB212hi2i7heq_usppB212ii2j8heq_utoppB212ji2k8heq_argcpB212ki2l8heq_envcpB212li2m6heq_L0pB212mi2n6heq_L1pB212ni2o5heq_GpB212oi2p9heq_CHEADpB212pi2q8heq_LSTRpB212qi2r5heq_WpB212ri2s8heq_STR0pB212sO2O6Q1SQ1TQ1`Q1:Q2yQ2uO2S5jQ2aO2S5kQ1{O3Q2{Q1TQ2rQ1TQ1SQ1TQ2zQ1{O3pB0121f0Q1AQ3=Q1AQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ2xQ2aO2Q10Q1PQ2xO2Q4CQ10Q1PQ2yO2S5lpB1000pB1000Q4BQ4EQ4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4AQ5jQ2aO2Q10Q1PQ5jO2Q4CQ10Q1PQ5kO2S5mpB1000pB1000Q4aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ4xQ4wQ4yQ4{Q4|Q4}Q50Q4~Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q4jQ2xQ2aO2Q5AQ1SQ1TQ2xQ1:Q2kQ2aQ1YQ2xQ2aO2O2Q2yO2O3pB1000Q4pQ2xQ2aQ5BO3Q1HQ5lQ4VQ2yQ2aO2O2Q4uQ4vQ2xQ2aO2S5neQ5nQ5JQ5KQ5LQ5MQ5OQ5NQ4jQ5jQ2aO2Q5AQ1SQ1TQ5jQ1:Q2kQ2aQ1YQ5jQ2aO2O2Q5kO2O3pB1000Q4pQ5jQ2aQ5BO3Q1HQ5mQ4VQ5kQ2aO2O2Q4uQ4vQ5jQ2aO2S5oeQ5oQ5DQ5EQ5FQ5GQ5IQ5HQ3]Q5QO1Q3[Q5QO1Q5RQ1TO1Q5SQ1TO1Q5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q5bO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5bQ5`Q5cO4Q5_O7O7Q5dQ5gpB2125pB2126pB2127Q1HQ4YQ4VQ1AQ2aO2O2S5pf0pB2128Q5peS5qpB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO2O6Q1SQ1TQ1`Q1:Q2yQ1`Q2kQ1AQ2sO2Q2aO2S5rO2Q2aO2Q1{O3Q20Q1TQ1]Q1TQ1SQ1TQ1`Q1:Q1`Q1:Q1`Q2kQ1of0O2Q2aO2Q5rO2Q2aO2S5sQ2qO2Q2aO2Q1|O3pB0121Q2{Q1TQ2mQ1TQ1SQ1TQ5sQ1{O3pB0121f0Q1]fTO6Q1SQ1TQ1`Q1:Q1`Q2kQ1oQ1]O2S5tQ2aO2S5uQ5rO2Q2aO2Q1{O3Q20Q1TQ1cQ1TQ1SQ1TQ1`Q1:Q1`Q1:Q5uQ1`Q2kQ1Af0O2Q2aO2O2Q2aO2S5vQ2qO2Q2aO2Q1|O3pB0121Q2{Q1TQ2sQ1TQ1SQ1TQ5vQ1{O3pB0121f0Q1cfQO6Q1SQ1TQ1`Q1:Q5uQ1`Q2kQ1AQ1cO2S5wQ2aO2S5xO2S5yQ2aO2S5zQ1{O3Q20Q1Tp,4argcQ1TQ1SQ1TQ1`Q1:Q5zQ1`Q1:f0Q2jO2Q2aO2O2Q2aO2Q1|O3pB0121Q20Q1Tp,4envcQ1TQ1SQ1TQ1`Q1:Q5zQ1`Q1:p,4argcQ1`Q1:f0Q2iO2Q2aO2O2Q2aO2O2Q2aO2Q1|O3pB0121Q20Q1Tp,1GQ1TQ1SQ1TQ1`Q1:Q5zQ1`Q1:p,4argcQ1`Q1:p,4envcf0O2Q2aO2O2Q2aO2O2Q2aO2Q1|O3pB0121Q20Q1TQ1:Q5zQ1`Q1:p,4argcQ1`Q1:p,4envcp,1GO2S5{Q2aO2S5|O2S5}Q2aO2S5~O2S60Q2bQ20Q1TQ5yQ1TQ1SQ1TQ1:f0Q5~O2Q1|O3pB0121Q20Q1TQ5tQ1TQ1SQ1TQ1:Q1:f0Q5xO2S61Q5~O2Q1|O3pB0121Q20Q1TQ5wQ1TQ1SQ1TQ1:Q1:Q5tf0O2S62Q5~O2Q1|O3pB0121Q2{Q1TQ5zQ35f0Q5yg01M]S63Q5yQ2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q4AQ3xQ1Af6O3S64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ4AQ5yQ2aO2S65Q10Q1PQ5yO2S66Q4CQ10Q1PQ5zO2S67pB1000pB1000S68Q4AQ5wQ2aO2S69Q10Q1PQ5wO2S6:Q4CQ10Q1PQ5xO2S6;pB1000pB1000S6<Q4AQ5tQ2aO2S6=Q10Q1PQ5tO2S6>Q4CQ10Q1PQ5uO2S6?pB1000pB1000S6@Q4yQ4{Q4|Q4}Q50Q4~Q4kQ4oQ4rQ4tQ4xQ4wQ4jQ5tQ2aO2S6AQ5AQ1SQ1TQ5tQ1:Q2kQ2aQ1YQ5tQ2aO2S6BO2Q5uO2O3pB1000S6CQ4pQ5tQ2aQ5BO3S6DQ1HQ6?Q4VQ5uQ2aO2S6EO2S6FQ4uQ4vQ5tQ2aO2S6GeS6HQ6GQ4jQ5wQ2aO2S6IQ5AQ1SQ1TQ5wQ1:Q2kQ2aQ1YQ5wQ2aO2S6JO2Q5xO2O3pB1000S6KQ4pQ5wQ2aQ5BO3S6LQ1HQ6;Q4VQ5xQ2aO2S6MO2S6NQ4uQ4vQ5wQ2aO2S6OeS6PQ6OQ51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q4jQ5yQ2aO2S6QQ5AQ1SQ1TQ5yQ1:Q2kQ2aQ1YQ5yQ2aO2S6RO2Q5zO2O3pB1000S6SQ4pQ5yQ2aQ5BO3S6TQ1HQ67Q4VQ5zQ2aO2O2S6UQ4uQ4vQ5yQ2aO2S6VeS6WQ6VQ5DQ5EQ5FQ5GQ5IQ5Hp-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1Tg01N@S6XQ5Qg01N`S6Yg01OLS6ZQ1Tg01P5S6[Q1TQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3SO1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO2S6gQ6ZQ1TQ6[Q1TQ6cO2S6hQ6[Q1TQ3RO2S6iO3O3g01P^S6jQ6ZQ1Tg01QJS6kQ1Tg01R3S6lQ1TQ1AO2S6mQ6iO3Q6ZQ1TQ6[Q1TQ3QQ3QQ3QQ6fO1S6nO1O1S6oO2Q6ZQ1Tg01R\S6pQ1Tg01SES6qQ1Tg01SfS6rQ14O1O2S6sQ6[Q1TQ6nO2S6tO3S6uQ6ZQ1TQ6gQ6pQ1TQ6sQ6[Q1TQ6dO2S6vO3S6wO3O3O3O3g01TDS6xO2O2Q6XQ5QQ6YQ6ZQ1TQ6tQ6gO3Q6YQ6ZQ1TQ6iQ6[Q1TQ6_O2S6yO3Q6YQ6ZQ1TQ6gQ6[Q1TQ6eO2S6zO3Q6YQ6ZQ1TQ6iQ6[Q1TQ6`O2S6{O3Q6jQ6ZQ1TQ6kQ1TQ6lQ1TQ11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1[O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6|O1S6}O1S6~O1O1O1O2S70Q6[Q1TQ3SO2S71O3Q6ZQ1TQ6kQ1TQ70Q6iO3Q6ZQ1TQ6pQ1TQ6qQ1TQ6rQ1JO1O2S72Q6[Q1TQ3QQ6oO1S73O2S74O3Q6ZQ1TQ6pQ1TQ72Q6tO3Q6ZQ1TQ6gQ6ZQ1TQ6pQ1TQ6sQ6zO3Q6ZQ1TQ6pQ1TQ6sQ6hO3S75Q6ZQ1TQ6yQ6kQ1TQ6lQ1TQ1zO2S76Q6[Q1TQ6]O2S77O3O3O3O3O3O3O3O3O3Q6xO2O2O2O2O2Q3]Q5QO1O3O3Q3[Q5QO1g01U0S78Q1TQ78Q1TQ78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f9g01UNS79Q1Tf9O2S7:O4f9Q5RQ1TO1O4f9Q78Q1TQ5RQ1TO1f4Q78Q1TQ79Q1Tf6O2S7;f9Q5RQ1TO1O4O4O4f2Q78Q1TQ5RQ1TO1f9Q78Q1TQ5RQ1TO1f5Q78Q1TQ79Q1Tf7O2S7<f9Q5RQ1TO1O4O4O4O4f1Q78Q1TQ5RQ1TO1f9Q78Q1TQ5RQ1TO1f3Q78Q1TQ5RQ1TO1f9Q78Q1TQ79Q1Tf8O2S7=f9Q5RQ1TO1O4O4O4O4O4Q5SQ1TO1g01UlS7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]g01VPS7?Q1TQ12Q14O1O2S7@O4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7@Q5`Q5cO4Q5_O7O7S7Ag01W3S7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5Xg01WUS7CQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5cg01X9S7DQ5\O4Q5_O7O6S7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1Tg01X`S7FQ1TQ5bQ7?Q1TQ12Q15O1O2S7GO3S7HQ7Dg01YCS7IQ1TQ7FQ1TQ5cQ7?Q1TQ1>O2S7JO3S7KQ7@O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ14O2S7LO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7LQ5`Q5cO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7FQ1TQ5^Q7?Q1TQ1<O2S7MO3S7NQ7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ1EO2S7OO3S7PQ7LO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ12Q1DO1O2S7QO4Q5_O7S7Rg01YfS7SQ5UQ1TO1Q5VQ5WQ5WQ5Xf;O6O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7CQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5[Q1TQ1bO2S7TQ7DQ5\O4Q5_O7O6S7UQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7?Q1TQ12Q12Q1CO1S7VO1O2S7WQ7DQ7IQ1TQ7FQ1TQ7TQ7GO3S7XQ7QO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7SQ5UQ1TO1Q5VQ5WQ5WQ5Xf<O6S7YQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7WQ5`Q5[Q1TQ1\O2S7ZO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7CQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7ZQ7DQ5\O4Q5_O7O6S7[Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7?Q1TQ15O2S7\Q7DQ7IQ1TQ7FQ1TQ7ZQ7MO3S7]Q7WO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7WO4Q5_O7S7^Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7TO4Q5_O7Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7GO4Q5_O7O8O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7\O4Q5_O7S7_Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7ZO4Q5_O7S7`Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7MO4Q5_O7S7aO8O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7_Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7`Q7BQ5WO1Q7^O8O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ7\Q5[Q1TQ1?O2S7bO3Q5]Q5aQ1TQ5bQ1lQ1EO1O3S7cO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5[Q1TQ19O2S7dQ5]Q7\O4Q5_O7Q7BQ5WO1Q5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7IQ1TQ7LQ7@O3S7eO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7eQ5`Q5cO4Q5_O7O7O8O8S7fO8O8O8O8O8O8O8O8O8O8O8Q5dQ5gpB2125pB2126pB2127i2t4__x1pB012ti2u4__x2pB012ui2v4__x3pB012vi2w4__x4pB012wi2x4__x5pB012xi2y4__x6pB012yi2z4__x7pB012zi2{4__x8pB012{i2|4__x9pB012|i2}4__p1pB012}i2~4__p2pB012~p-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1HQ10Q1Pf1O2Q4Vf1Q2aO2O2Q5@g01ZJS7gpB1000S7hQ1SQ1TQ2kQ1Af6O2Q1:Q2kQ2af:O2f3O2O3pB1000Q1HQ10Q1Pf2O2S7iQ4Vf2Q2aO2O2Q7hQ1SQ1TQ2kQ1of7O2Q1:Q2kQ2af;O2S7jf4O2O3pB1000Q1HQ10Q1Pf:O2f=O2Q4mQ7gpB1000S7kQ1SQ1Tf;Q1:Q2kQ1bf:O2f<O2O3pB1000Q1Hf@Q4Vf;Q1\O2O2Q4zQ7gpB1000S7lQ1SQ1Tf:Q1:Q2kQ1\f;O2f=O2O3pB1000Q10Q1Pf=O2S7mQ4gQ10Q1Pf>O2S7npB1000pB1000Q10Q1Pf;O2S7oQ4HQ7npB1000S7ppB1000Q10Q1Pf<O2S7qQ4HQ10Q1PfAO2pB1000pB1000S7rQ10Q1:f=Q1?O2Q1GO2Q10Q19f>O2Q1HQ10Q1PQ1:f=f>O2S7sO2Q4VQ7sQ2aO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB112}pB112~f0Q4IQ4sQ6JQ6BQ4nQ1aQ1cQ1]p,3uspQ5xQ5uf>f?fAfBfDfEfGfHfLfSfUp+01Zp+01[OHpB2128Q1HQ66Q4VQ5yQ2aO2O2epB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3S7tO6Q1SQ1TQ5yQ1{O3Q2{Q1TQ5uQ1TQ1SQ1TQ61Q1{O3pB0121f0Q5tQ63Q5tQ2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ69Q6<Q6=Q6@Q4yQ4{Q4|Q4}Q50Q4~Q4kQ4oQ4rQ4tQ4xQ4wQ51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q6AQ6CQ6DQ6FQ6HQ6GQ6IQ6KQ6LQ6NQ6PQ6OQ5DQ5EQ5FQ5GQ5IQ5HQ1TQ1TQ1TQ6XQ5QQ6YQ6iQ6jQ6ZQ1TQ6kQ1TQ6lQ1TQ1\O2Q6iO3Q6ZQ1TQ6yQ6ZQ1TQ6[Q1TQ6^O2S7uQ71O3O3O3Q6xO2O2Q6XQ5QQ6jQ6ZQ1TQ6[Q1TQ6\O2S7vQ6ZQ1TQ6pQ1TQ6sQ77O3S7wQ6ZQ1TQ71Q6kQ1TQ76Q6iO3S7xO3O3O3Q6xO2Q3]Q5QO1O3O3S7yQ3[Q5QO1Q78Q1TQ78Q1TQ5RQ1TO1f3Q79Q1Tf2O2O4f1Q78Q1TQ5RQ1TO1f3Q78Q1TQ78Q1TQ5RQ1TO1f3Q78Q1TQ79Q1Tf3O2S7zf3Q5RQ1TO1O4O4S7{f3Q5RQ1TO1O4O4O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ13Q13Q12Q1BO1S7|O1S7}O1O2S7~O4Q5_O7S80Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7~Q5`Q7ZO4Q5_O7O7S81Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7[Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7?Q1TQ1;O2S82Q7DQ7IQ1TQ7FQ1TQ7ZQ7LO3S83Q7~O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q82O4Q5_O7S84Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7`Q7BQ5WO1Q80O8S85O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ82Q7bO3Q5]Q7cO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7dQ5]Q82O4Q5_O7S86Q7BQ5WO1Q5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7FQ1TQ5^Q7LO3S87O4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ87Q5`Q5cO4Q5_O7O7O8O8S88O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vQ1TQ1TQ1TQ1HQ7iQ4Vf2Q1\O2O2S89Q7lQ1SQ1Tf3Q1:Q2kQ1\f2O2f4O2O3pB1000Q10Q1Pf3O2Q4HQ10Q1Pf6O2S8:pB1000pB1000Q10Q1:f4Q1?O2Q1GO2Q10Q19f5O2S8;Q1HQ10Q1PQ2kQ1of5O2S8<O2Q4VQ8<Q2aO2O2pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vS8=f0Q1ap,3uspQ1]fDfEfQp+01Wp+01XO8pB2128Q1HQ6>Q4VQ5tQ2aO2O2S8>epB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3O6Q1SQ1TQ1:Q5tQ5xO2Q1{O3Q2{Q1TQ5xQ1TQ1SQ1TQ62Q1{O3pB0121f0Q5wQ63Q5wQ2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4fQ4hQ4aQ4cQ4dQ4eQ69Q6<Q4kQ4oQ4rQ4tQ4xQ4wQ4yQ4{Q4|Q4}Q50Q4~Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q6IQ6KQ6LQ6NQ6PQ6OQ5DQ5EQ5FQ5GQ5IQ5HQ1TQ1TQ1TQ1TQ6XQ5QQ6YQ6iQ6jQ6ZQ1TQ6kQ1TQ6lQ1TQ1bO2Q6iO3S8?Q6ZQ1TQ7vQ6ZQ1TQ7uQ77O3O3O3Q6xO2O2Q6XQ5QQ6jQ6ZQ1TQ6yQ6ZQ1TQ7uQ6ZQ1TQ6pQ1TQ6sQ7vO3Q7xO3O3O3Q6xO2Q3]Q5QO1O3O3Q3[Q5QO1Q78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f4Q78Q1TQ5RQ1TO1f4Q78Q1TQ79Q1Tf4O2f4Q5RQ1TO1O4O4O4f4Q78Q1TQ78Q1TQ5RQ1TO1f4Q78Q1TQ7zf4Q5RQ1TO1O4O4f2Q5RQ1TO1O4O4f1Q5RQ1TO1O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ12Q7}O1O2S8@O4Q5_O7S8AQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8@Q5`Q7ZO4Q5_O7O7S8BQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7^Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7WQ5`Q7TO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7UQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8@Q7DQ7IQ1TQ7FQ1TQ7TQ7LO3S8CQ7WO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ84Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7`Q7BQ5WO1Q8AO8S8DO8S8EQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ86Q7BQ5WO1Q5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7FQ1TQ5bQ7LO3S8FO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8FQ5`Q5cO4Q5_O7O7O8S8GO8O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vpB012wQ1TQ1TQ1TQ1TQ89Q1HQ10Q1Pf4O2S8HQ4Vf4Q1bO2O2Q7kQ1SQ1Tf5Q1:Q2kQ1bf3O2f6O2O3pB1000Q8HQ4HQ10Q1Pf7O2S8IpB1000pB1000Q8;Q1HQ10Q1PQ2kQ1Af5O2S8JO2Q4VQ8JQ2aO2O2pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vpB112wf0Q4nQ1ap,3uspQ1cf>fAfBfMp+01UO9pB2128Q1HQ6:Q4VQ5wQ2aO2O2S8KepB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3O6Q1SQ1TQ1:Q5tQ5wO2S8LQ1{O3Q3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4fQ4hQ4aQ4cQ4dQ4eQ4AQ5}Q2aO2S8MQ10Q1PQ5}O2Q4CQ10Q1PQ5~O2S8NpB1000pB1000S8OQ4AQ5{Q2aO2S8PQ10Q1PQ5{O2Q4CQ10Q1PQ5|O2S8QpB1000pB1000S8RQ4yQ4{Q4|Q4}Q50Q4~Q4kQ4oQ4rQ4tQ4xQ4wQ51Q54Q55Q56Q58Q57Q4jQ5}Q2aO2S8SQ5AQ1SQ1TQ5}Q1:Q2kQ2aQ1YQ5}Q2aO2S8TO2Q5~O2O3pB1000S8UQ4pQ5}Q2aQ5BO3S8VQ1HQ8NQ4VQ5~Q2aO2O2S8WQ4uQ4vQ5}Q2aO2S8XeS8YQ8XQ4jQ5{Q2aO2S8ZQ5AQ1SQ1TQ5{Q1:Q2kQ2aQ1YQ5{Q2aO2S8[O2Q5|O2O3pB1000S8\Q4pQ5{Q2aQ5BO3S8]Q1HQ8QQ4VQ5|Q2aO2O2S8^Q4uQ4vQ5{Q2aO2S8_eS8`Q8_Q59Q5;Q5<Q5=Q5?Q5>Q5DQ5EQ5FQ5GQ5IQ5Hp-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ6XQ5QQ6YQ6ZQ1TQ6gQ6ZQ1TQ6hQ6ZQ1TQ6pQ1TQ6sQ7uO3Q6iO3O3O3Q6jQ6ZQ1TQ6kQ1TQ6lQ1TQ11Q6}O1O2S8aQ6iO3S8bQ6ZQ1TQ74Q6ZQ1TQ6uQ6ZQ1TQ6gQ6ZQ1TQ6wQ6ZQ1TQ6[Q1TQ6aO2S8cQ6ZQ1TQ7uQ7vO3O3O3O3O3O3O3Q6xO2O2Q6XQ5QQ6YQ6ZQ1TQ6pQ1TQ6sQ6gO3Q6ZQ1TQ75Q6ZQ1TQ7uQ6iO3O3O3Q6jQ6ZQ1TQ8bQ6ZQ1TQ6[Q1TQ3QQ73O1S8dO2S8eQ6ZQ1TQ6tQ6ZQ1TQ6zQ6ZQ1TQ6vQ6ZQ1TQ6[Q1TQ6bO2S8fQ6ZQ1TQ6pQ1TQ6sQ8cO3Q6ZQ1TQ6pQ1TQ6sQ6{O3S8gQ77O3O3O3O3O3O3O3O3Q6xO2O2Q3]Q5QO1O3O3Q3[Q5QO1Q78Q1TQ78Q1TQ78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f>Q79Q1Tf>O2S8hO4f>Q78Q1TQ79Q1Tf:O2S8if>Q5RQ1TO1O4O4f4Q78Q1TQ5RQ1TO1f8Q78Q1TQ79Q1Tf<O2S8jf>Q5RQ1TO1O4O4O4f2Q78Q1TQ78Q1TQ5RQ1TO1f>Q78Q1TQ79Q1Tf;O2S8kf>Q5RQ1TO1O4O4f6Q5RQ1TO1O4O4f1Q78Q1TQ78Q1TQ78Q1TQ78Q1TQ7:f>Q5RQ1TO1O4f>Q5RQ1TO1O4f5Q5RQ1TO1O4f3Q78Q1TQ5RQ1TO1f7Q78Q1TQ5RQ1TO1f>Q78Q1TQ79Q1Tf=O2S8lf>Q5RQ1TO1O4O4O4O4O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ12Q12Q7|O1S8mO1O2S8nO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8nQ5`Q5bO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7^Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7WQ5`Q5cO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ82Q7\O3Q7DQ7IQ1TQ7KQ7WO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ13Q14O1O2S8oO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8oQ5`Q5cO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ7?Q1TQ1BO2S8pQ7WO3Q7DQ7IQ1TQ7PQ8oO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7aQ7BQ5WO1Q8DO8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ13Q1KO1O2S8qO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7\Q7DQ8nO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ82Q7DQ8qO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ87Q7FQ1TQ5bQ7@O3O3S8rQ7DQ7?Q1TQ1IO2S8sO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7SQ5UQ1TO1Q5VQ5WQ5WQ5Xf@O6Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ82Q5]Q5[Q1TQ1RO2S8tO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5[Q1TQ11Q14O1O2S8uQ5]Q8pO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8pQ5]Q5[Q1TQ1OO2S8vO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7dQ5]Q7MO4Q5_O7Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ8rQ8oO3Q7DQ7IQ1TQ7IQ1TQ7IQ1TQ8sQ8pO3Q82O3Q7\O3O4Q5_O7O8O8O8O8O8O8O8O8O8O8O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vpB012wpB012xpB012ypB012zpB012{pB012|i305__x10pB0130i315__x11pB0131i325__x12pB0132i335__x13pB0133i345__x14pB0134pB012}p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1HQ10Q1Pf9O2S8wQ4Vf9Q1AO2O2Q1HQ7qQ4Vf<Q2aO2O2Q7hQ1SQ1TQ1:f8f9O2Q1:Q2kQ2af@O2f>O2O3pB1000Q1HQ10Q1Pf5O2Q4Vf5Q2aO2O2Q7hQ1SQ1TQ1:f9f@O2Q1:Q2kQ2afAO2f7O2O3pB1000Q7rQ7nQ1SQ1Tf=f@O3S8xQ8xQ1SQ1TQ1:Q2kQ1of9O2Q2kQ1Af:O2O2f<O3Q1HfHQ10f?Q1RO2O2Q1HQ10Q11Q14O1f?O2Q10f?Q1OO2O2Q10Q19fCO2Q1SQ1TQ1:Q1:Q2kQ1of=O2Q2kQ1Af>O2O2f?O2Q1:Q1:Q1:f@fAO2fBO2fCO2O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB1130pB1131pB1132pB1133pB1134pB112}f0Q1QQ8[Q8TQ5|Q1aQ3yQ3hp,3uspp,1Gp,4envcp,4argcQ1{Q5~Q1cQ1]f2f8f9f;f<fQfTf[f`fhp+01Wp+01Xp+01ZOLpB2128Q1SQ1TQ1:Q8LQ5~O2Q1|O3epB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212si352U9pB2135pB2135pB2135Q5xQ63Q5wQ2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4fQ4hQ4aQ4cQ4dQ4eQ65Q68Q69Q6<Q6=Q6@Q4kQ4oQ4rQ4tQ4xQ4wQ4yQ4{Q4|Q4}Q50Q4~Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q6AQ6CQ6DQ6FQ6HQ6GQ6IQ6KQ6LQ6NQ6PQ6OQ6QQ6SQ6TQ6UQ6WQ6VQ5DQ5EQ5FQ5GQ5IQ5Hp-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ6XQ5QQ6YQ6iQ6jQ6ZQ1TQ8?Q6ZQ1TQ77Q6ZQ1TQ6yQ7uO3O3O3Q6xO2O2Q6XQ5QQ6jQ6ZQ1TQ8cQ6ZQ1TQ6yQ6ZQ1TQ7wQ7xO3O3O3Q6xO2Q3]Q5QO1O3O3Q3[Q5QO1Q78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f:Q78Q1TQ5RQ1TO1f4Q78Q1TQ7;f:Q5RQ1TO1O4O4O4f:Q78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f:Q8iO4f:Q78Q1TQ79Q1Tf5O2f:Q5RQ1TO1O4O4f2Q78Q1TQ5RQ1TO1f:Q78Q1TQ7=f:Q5RQ1TO1O4O4O4O4f1Q78Q1TQ78Q1TQ78Q1TQ78Q1TQ5RQ1TO1f:Q7:O4f:Q5RQ1TO1O4f:Q78Q1TQ5RQ1TO1f:Q78Q1TQ7<f:Q5RQ1TO1O4O4O4f:Q78Q1TQ7zf:Q5RQ1TO1O4O4O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ13Q7VO1O2S8yO4Q5_O7S8zQ7YO7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8FQ7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ12Q13Q1<O1S8{O1O2O3Q8yO3S8|O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7^Q7SQ5UQ1TO1Q5VQ5WQ5WQ5Xf=O6O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7FQ1TQ5^Q7?Q1TQ1CO2S8}O3Q7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ13Q1=O1O2O3S8~Q7WO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ8BQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7[Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ82Q7DQ7IQ1TQ7FQ1TQ7ZQ8}O3Q8@O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7RQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7QQ5`Q7TO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7UQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8@Q7DQ7IQ1TQ8CQ7QO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ8EQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7MQ7DQ7LO4Q5_O7Q7BQ5WO1Q8GO8O8O8O8O8O8O8O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vpB012wpB012xpB012ypB012zpB012{pB012|pB0130pB012}pB012~p-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1HQ8:f:O2Q7hQ1SQ1TQ2kQ1Af2O2Q1:Q7jf8O2O3pB1000Q1HQ8If=O2Q7hQ1SQ1TQ2kQ1of6O2Q1:Q2kQ2af<O2f9O2O3pB1000Q1HQ10Q1Pf8O2Q4Vf8Q1\O2O2Q7lQ1SQ1Tf7Q1:Q2kQ1\f8O2f:O2O3pB1000Q1HQ7mQ4Vf=Q1bO2O2Q7kQ1SQ1Tf<Q1:Q2kQ1bf8O2f?O2O3pB1000Q8wQ7ppB1000Q1SQ1Tf<f9O3Q10Q19f;O2Q1HQ10Q1PQ2kQ1Af;O2S90O2Q4VQ90Q2aO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB1130pB112}pB112~f0Q6EQ6MQ6JQ6BQ4nQ5xQ5uQ1aQ2sQ1]p,3uspQ1cf8f9f;f<fDfEfGfHfUp+01Op+01[OGpB2128Q8KepB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3O6Q5uQ63Q5tQ2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ65Q68Q69Q6<Q6=Q6@Q4yQ4{Q4|Q4}Q50Q4~Q4kQ4oQ4rQ4tQ4xQ4wQ51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q6AQ6CQ6DQ6FQ6HQ6GQ6IQ6KQ6LQ6NQ6PQ6OQ6QQ6SQ6TQ6UQ6WQ6VQ5DQ5EQ5FQ5GQ5IQ5HQ1TQ1TQ1TQ7yQ3[Q5QO1Q78Q1TQ78Q1TQ5RQ1TO1f3Q78Q1TQ7{f2Q5RQ1TO1O4O4f1Q5RQ1TO1O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ8BQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7[Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ82Q7DQ7IQ1TQ83Q8@O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ8EQ7BQ5WO1Q88O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vQ8=f0Q1ap,3uspQ1]fGfHfUp+01Zp+01[O8pB2128Q8>epB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3O6Q5zQ7tO6Q1`Q60Q2aO2Q63Q60Q2aQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4RQ4SQ4PQ4QQ4UQ4XQ4\Q4]Q64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ65Q68Q8MQ8OQ69Q6<Q6=Q6@Q8PQ8RQ4yQ4{Q4|Q4}Q50Q4~Q4kQ4oQ4rQ4tQ4xQ4wQ6QQ6SQ6TQ6UQ6WQ6VQ6AQ6CQ6DQ6FQ6HQ6GQ6IQ6KQ6LQ6NQ6PQ6OQ8SQ8UQ8VQ8WQ8YQ8XQ8ZQ8\Q8]Q8^Q8`Q8_Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q5DQ5EQ5FQ5GQ5IQ5Hp-0p-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ6XQ5QQ6YQ6ZQ1TQ6[Q1TQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ3QQ8dO1S91O1O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1O1S9=O2Q6ZQ1TQ6[Q1TQ98O2S9>Q6ZQ1TQ6[Q1TQ97O2S9?Q6ZQ1TQ6hQ6ZQ1TQ6pQ1TQ6sQ8fO3Q8gO3O3O3O3O3Q6YQ6iQ6YQ6ZQ1TQ6kQ1TQ6lQ1TQ11Q13Q13Q13Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q17O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S9@Q6[Q1TQ9;O2S9AO3Q6ZQ1TQ6kQ1TQ9@Q9?O3Q6ZQ1TQ6kQ1TQ9@Q6[Q1TQ96O2S9BO3Q6ZQ1TQ6pQ1TQ6qQ1TQ6rQ6}O1O2Q6hO3Q6kQ1TQ6lQ1TQ11Q13Q12Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q16O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q7uO3O3O3O3O3Q6YQ6ig01Zgg01[SQ1TQ13Q8{O1S9Cg01\4Q1TQ6qQ1TQ11Q6|O1O2Q14Q6qQ1TQ11Q13Q13Q12Q13Q12Q12Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12Q13Q13Q13Q18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O4O3Q6YQ6ZQ1TQ6[Q1TQ3QQ3QQ9=O1S9DO1S9EO2S9FQ6ZQ1TQ6pQ1TQ6sQ6[Q1TQ9DO2O3S9GQ6ZQ1TQ6kQ1TQ76Q9?O3S9HQ6ZQ1TQ6kQ1TQ76Q6[Q1TQ95O2S9IO3Q6ZQ1TQ6kQ1TQ76Q6[Q1TQ94O2S9JO3Q6ZQ1TQ6kQ1TQ76Q6vO3Q6{O3O3O3O3O3O3Q6YQ6ZQ1TQ6iQ6ZQ1TQ9FQ6ZQ1TQ6pQ1TQ72Q9>O3Q6ZQ1TQ6pQ1TQ72Q9BO3Q6ZQ1TQ6pQ1TQ72Q9IO3Q6ZQ1TQ9JQ6ZQ1TQ6pQ1TQ6sQ6[Q1TQ92O2O3Q6ZQ1TQ6pQ1TQ6sQ8eO3Q6pQ1TQ72Q6zO3O3O3O3O3O3O3O3O3Q6YQ6ZQ1TQ6[Q1TQ3QQ3QQ3QQ9EO1S9KO1O1S9LO2Q6ZQ1TQ6pQ1TQ6sQ6[Q1TQ9KO2O3Q6ZQ1TQ6kQ1TQ76Q6[Q1TQ99O2O3Q6ZQ1TQ9HQ6ZQ1TQ6kQ1TQ76Q9BO3S9MQ6ZQ1TQ9JQ6ZQ1TQ6[Q1TQ93O2Q6ZQ1TQ6[Q1TQ91O2Q6kQ1TQ76Q6gO3O3O3O3O3O3O3O3O3Q6jQ6ZQ1TQ6kQ1TQ6mQ6[Q1TQ3QQ3RO1O2S9NO3Q6ZQ1TQ6kQ1TQ6lQ1TQ11Q6~O1O2Q6iO3Q6ZQ1TQ6kQ1TQ8aQ7vO3Q6ZQ1TQ6kQ1TQ8aQ6yO3Q6ZQ1TQ6[Q1TQ3QQ3QQ9LO1O1O2Q6ZQ1TQ9GQ6ZQ1TQ6pQ1TQ6sQ6[Q1TQ9<O2O3Q6ZQ1TQ6pQ1TQ6sQ6[Q1TQ9:O2S9OO3Q6ZQ1TQ6pQ1TQ6sQ9>O3Q6ZQ1TQ6pQ1TQ6sQ9?O3Q6ZQ1TQ74Q6ZQ1TQ6gQ6ZQ1TQ6vQ8cO3O3O3O3O3O3O3O3O3O3O3O3O3Q6xO2O2O2O2Q6jQ6ZQ1TQ6kQ1TQ9@Q6iO3Q6ZQ1TQ9NQ6ZQ1TQ6gQ8fO3O3O3Q6xO2O3O2O2O2O2Q6XQ5QQ6jQ6ZQ1TQ9AQ6ZQ1TQ9OQ6ZQ1TQ9MQ6ZQ1TQ6pQ1TQ72Q6yO3Q6ZQ1TQ9NQ7xO3O3O3O3O3Q6xO2Q3]Q5QO1O3O3Q3[Q5QO1Q78Q1TQ78Q1TQ78Q1TQ78Q1TQ78Q1TQ5RQ1TO1fGQ79Q1TfAO2O4f4Q7:O4fGQ78Q1TQ78Q1TQ5RQ1TO1fGQ79Q1TfEO2O4f7Q5RQ1TO1O4O4f2Q78Q1TQ78Q1TQ78Q1TQ8ifGQ79Q1TfCO2O4f6Q5RQ1TO1O4fGQ78Q1TQ78Q1TQ5RQ1TO1fGQ79Q1TfGO2O4f8Q78Q1TQ79Q1Tf?O2fGQ5RQ1TO1O4O4O4O4f1Q78Q1TQ78Q1TQ78Q1TQ78Q1TQ5RQ1TO1fGQ79Q1TfBO2O4f5Q78Q1TQ8jfGQ5RQ1TO1O4O4fGQ78Q1TQ78Q1TQ5RQ1TO1fGQ79Q1TfFO2O4fGQ78Q1TQ8hfGQ5RQ1TO1O4O4O4fGQ78Q1TQ78Q1TQ78Q1TQ8kfGQ79Q1TfDO2O4fGQ78Q1TQ8lfGQ5RQ1TO1O4O4f3Q78Q1TQ5RQ1TO1fGQ78Q1TQ79Q1Tf@O2fGQ5RQ1TO1O4O4O4O4O4Q5SQ1TO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ13Q8mO1O2S9PO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9PQ5`Q5bO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ12Q13Q13Q1;O1S9QO1O1O2S9RO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9RQ5`Q5[Q1TQ1zO2S9SO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7CQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9SQ7DQ5\O4Q5_O7O6Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7\Q7DQ7IQ1TQ7FQ1TQ9SQ7?Q1TQ1=O2S9TO3Q9RO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7OO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7OQ5`Q5cO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ7?Q1TQ13Q1IO1O2S9UQ7?Q1TQ7|O2S9VO3Q7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ13Q12Q9QO1S9WO1O2O3Q7OO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7AQ7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ7?Q1TQ1JO2S9XQ7OO3Q7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ12Q9WO1O2O3Q7@O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7RQ7SQ5UQ1TO1Q5VQ5WQ5WQ5XfIO6O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7HQ7DQ7IQ1TQ7FQ1TQ5cQ7?Q1TQ9CO2O3Q7QO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ8zQ7SQ5UQ1TO1Q5VQ5WQ5WQ5XfJO6O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7NQ7DQ8|O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7EQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7IQ1TQ8yQ7QO3Q7DQ7IQ1TQ8~Q7LO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7JO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7JQ5`Q7TO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7UQ7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7~Q7DQ7IQ1TQ7XQ7JO3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ81Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7[Q7BQ5WO1Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7\Q7DQ7IQ1TQ7]Q7~O3O4Q5_O7O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ7_Q7BQ5WO1Q85O8Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ5\Q5]Q7?Q1TQ12Q13Q1JO1S9YO1O2S9ZO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9VQ7DQ9PO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9XQ7DQ7?Q1TQ13Q9YO1O2O4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9UQ7DQ9ZO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ7LQ7DQ9TO4Q5_O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ7SQ5UQ1TO1Q5VQ5WQ5WQ5XfKO6Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9UQ5]Q8tO4Q5_O7O7Q7BQ5WO1Q7>Q5UQ1TO1Q5VQ5WQ5WQ5XQ5TQ5UQ1TO1Q5VQ5WQ5WQ5XQ5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ8uQ5]Q9XO4Q5_O7Q5YQ5UQ1TO1Q5VQ5WQ5WQ5XQ5ZQ1TQ9XQ5]Q8vO4Q5_O7O7Q7BQ5WO1Q7fO8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q5dQ5gpB2125pB2126pB2127pB012tpB012upB012vpB012wpB012xpB012ypB012zpB012{pB012|pB0130pB0131pB0132pB0133pB0134i365__x15pB0136i375__x16pB0137i385__x17pB0138i395__x18pB0139i3:5__x19pB013:i3;5__x20pB013;i3<5__x21pB013<i3=5__x22pB013=i3>5__x23pB013>pB012}pB012~i3?4__p3pB013?p-0p-0p-0Q1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1HQ7oQ4Vf;Q1AO2O2Q1HQ10Q1PfGO2Q4VfGQ1zO2O2Q52Q7gpB1000Q1SQ1Tf5Q1:Q2kQ1zf;O2fIO2O3pB1000Q1HQ10Q1PfBO2S9[Q4VfBQ2aO2O2Q7hQ1SQ1TQ1:f9f:O2Q1:Q2kQ2afJO2fDO2O3pB1000Q1HQ8:Q4Vf6Q2aO2O2Q7hQ1SQ1TQ1:f:fFO2Q1:Q2kQ2afKO2f8O2O3pB1000Q1HQ10Q1PfEO2fNO2Q7hQ1SQ1TQ2kQ1Af@O2Q1:Q2kQ2afLO2fGO2O3pB1000Q1HQ10Q1PfFO2fQO2Q7hQ1SQ1TQ2kQ1ofAO2Q1:Q2kQ2afMO2S9\fHO2O3pB1000Q7hQ1SQ1TQ1:fIfJO2Q1:Q9\f<O2O3pB1000Q1HQ10Q1PfLO2Q4VfLQ1bO2O2Q7kQ1SQ1TfJQ1:Q2kQ1bfEO2fNO2O3pB1000Q1HQ10Q1PfJO2S9]Q4VfJQ1\O2O2Q7lQ1SQ1TfBQ1:Q2kQ1\fFO2fLO2O3pB1000Q9[Q4HQ10Q1PfNO2pB1000pB1000Q9]Q1SQ1TfGfMO3Q1SQ1TfFfMO3Q1SQ1TfHfMO3Q1SQ1TfEfMO3Q1Hf_Q10fJQ1RO2O2Q1HQ10Q11Q14O1fJO2Q10fJQ1OO2O2Q10Q1:fJQ1?O2Q1GO2Q10Q19fKO2Q1HQ10Q1PQ1:fJfKO2S9^O2Q4VQ9^Q2aO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB1130pB1131pB1132pB1133pB1134pB1136pB1137pB1138pB1139pB113:pB113;pB113<pB113=pB113>pB112}pB112~pB113?f0Q1QQ6EQ6MQ53Q8[Q8TQ6JQ6BQ6RQ4nQ5|Q5xQ5uQ1aQ3yQ3lQ3hQ1{Q1cQ1]p,1Gp,4envcp,4argcp,3uspQ5~Q5zf2f8f9f;f<f>f?fAfBfDfEfHfJfKfMfNf]f`fgfkflftp+01`p+01ap+01bp+01cOdpB2128Q1HQ10Q1PQ60O2Q4VQ60Q2aO2O2ei3@3H33pB213@i3A3H32pB213Ai3B3H31pB213Bi3C3H30pB213Ci3D3H29pB213Di3E3H28pB213EpB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]i3F7__sat23pB213Fi3G7__sat24pB213GpB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO3O6Q2if=O6Q2hfJO6Q2ffNO6pB2135Q2sfQO6pB2135Q2mfTO6pB2135pB2135pB2135pB2135pB2135pB2135pB2135pB2135pB2135pB2135Q2rQ3=Q1AQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ4xQ4wQ4yQ4{Q4|Q4}Q50Q4~Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q5DQ5EQ5FQ5GQ5IQ5HQ5qpB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO2O6Q2lQ3=Q1oQ3AQ3@Q3FQ3EQ3JQ3IQ3NQ3MQ3WQ3VQ3bQ3aQ3fQ3eQ3jQ3iQ3nQ3mQ3qQ3pQ3tQ3sQ3wQ3vQ3|Q3zQ3~Q40Q41p,3apcO1Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q64Q4`Q4aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ4xQ4wQ4yQ4{Q4|Q4}Q50Q4~Q51Q54Q55Q56Q58Q57Q59Q5;Q5<Q5=Q5?Q5>Q5DQ5EQ5FQ5GQ5IQ5HQ5ipB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212sO2O6Q2dQ3:O6Q2cQ39O6Q2gQ36Q2IQ2JO2O6Q2_Q36Q2GQ2KO2O6Q2^Q37O6Q1kQ1mQ23Q24Q2]Q2QO3O2Q36Q2]Q2QO2O6Q2RQ34O6Q2MQ33O6Q2EQ31O6Q2DQ30O6Q2HQ2|Q1VQ24Q1WQ1gO1Q1WQ1rO1O4O6Q2BQ2|Q1VQ24Q1WQ1eO1Q2@O4O6Q2?Q2}O6Q25Q1VQ26Q24Q2>Q2AO3O2Q2|Q1VQ24Q2>Q2AO4O6Q1}epB2135i3H2U8pB013Hi3I2U7pB013If1f0O2n2001000000121000000pB012Pi3J2U6pB013Jf1f0O2n2011000000121000000pB012Pi3K2U5pB013Kf1f0O2n2011000000121000000pB012Pi3L2U4pB013Lf1f0O2n2011000000121000000pB012Pi3M2U3pB013Mf1f0O2n2011000000121000000pB012Pi3N2U2pB013Nf1f0O2n2011000000121000000pB012Pi3O2U1pB013Of1f0O2n2011000000121000000i3P1apB213Pi3Q2H3pB213Qi3R2H2pB213Ri3S2H1pB213Si3T2H0pB213Ti3U1HpB213Uo").
Qed.

  Definition R0 : bvmap 5 word := regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp.
  Definition FULL0 : word -> option byte := wrap_mem inp mbase ph entryw sp rdraw.
  Definition model0 : Model :=
    with_vdso (vdso_run_init (ed_vdso rdraw))
      (init_model (segments_reserved segs) brk0 mbase sp lim inp).

  Let cs0 := init_acs_of RZ A.
  Let cs0z := init_acs_of_zero RZ A.   (* carried under the leave-out rule; no user *)
  Let hid0 := hid A argH0 E0 cs0 model0.
  Let Mr0 := Mr A argH0 E0 cs0 model0 FULL0.

  Let VTOP : Z :=
    page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)).
  Let RESX : list (word * word) := vdso_reserved (in_kernel inp) VTOP.

  Lemma model0_facts :
    m_halted model0 = None /\ m_fds model0 = fds_std /\ m_tid model0 = None
    /\ vm_reserved (m_vmmaps model0) = segments_reserved segs ++ RESX /\ vm_maps (m_vmmaps model0) = []
    /\ vm_noaccess (m_vmmaps model0) = [] /\ m_vm_lazy model0 = [] /\ m_vm_materialized model0 = []
    /\ vm_limit (m_vmmaps model0) = lim /\ vm_brk (m_vmmaps model0) = brk0 /\ vm_start_brk (m_vmmaps model0) = brk0
    /\ vm_mmap_base (m_vmmaps model0) = mbase /\ eager_used model0 = 0.
  Proof using . repeat split; reflexivity. Qed.

  Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
  Proof.
    induction l1 as [|iv l1 IH]; intro l2; cbn [app sum_sizes]; [lia|]. rewrite IH. lia.
  Qed.

  Lemma mb_range : mmap_base_min <= bv_unsigned mbase <= mmap_base_max
                   /\ bv_unsigned mbase mod page_size = 0.
  Proof. destruct Hmb as (Y1 & Y2 & Y3). repeat split; assumption. Qed.

  Lemma vtop_range : mmap_base_min - 4095 <= VTOP <= bv_unsigned mbase
                     /\ VTOP mod 4096 = 0.
  Proof.
    pose proof mb_range as ((Y1 & Y2) & Y3). pose proof usp_lo.
    unfold VTOP, page_round_down_Z, page_size, stack_max_size,
           mmap_base_min, mmap_base_max, sp_window_hi, usp in *.
    split; [split|]; lia.
  Qed.

  Lemma resx_eq : RESX = [(Z_to_bv 64 (VTOP - 24576), Z_to_bv 64 16384);
                          (Z_to_bv 64 (VTOP - 24576 + 16384), Z_to_bv 64 8192)].
  Proof.
    pose proof vtop_range as [[T1 T2] T3].
    unfold RESX, vdso_reserved. cbv zeta.
    replace (vdso_len (in_kernel inp)) with 24576 by (vm_compute; reflexivity).
    replace (vdso_vvar_pages * page_size)%Z with 16384 by (vm_compute; reflexivity).
    replace (vdso_text_pages (in_kernel inp) * page_size)%Z with 8192 by (vm_compute; reflexivity).
    replace (VTOP - 24576 <? page_size)%Z with false
      by (symmetry; apply Z.ltb_ge; unfold page_size, mmap_base_min in *; lia).
    reflexivity.
  Qed.

  Lemma resx_len : (length RESX <= 2)%nat.
  Proof. rewrite resx_eq. cbn [length]. lia. Qed.

  Lemma resx_sum : sum_sizes RESX = 24576.
  Proof.
    pose proof vtop_range as [[T1 T2] T3]. pose proof mb_range as ((Y1 & Y2) & Y3).
    rewrite resx_eq. cbn [sum_sizes fst snd].
    rewrite !u64_lit by (unfold mmap_base_min, mmap_base_max, sp_window_hi in *; lia). lia.
  Qed.

  Lemma resx_bytes_lo : 81920 <= resx_bytes A.
  Proof.
    pose proof (if_resx _ _ _ IMG) as [RX1 RX2]. unfold resx_bytes. lia.
  Qed.

  (* their band's low end: at the stack reservation still starts stack_max_size (8 MiB) below sp *)
  Lemma atop0 : alloc_top (m_vmmaps model0) = usp - 8388608.
  Proof using . unfold model0, alloc_top, stack_max_size. reflexivity. Qed.

  Lemma hid0_eq : forall a : word, hid0 a = (argH0 E0 a || negb (APS.in_hull A (bv_unsigned a) || (usp - 8388608 <=? bv_unsigned a)))%bool.
  Proof using fs gid groups mbase net segs stdin.
    intros a. unfold hid0, hid, vis. destruct model0_facts as (_&_&_&_&Hm&Hn&Hl&_). rewrite Hm. cbn [in_ivs existsb andb].
    rewrite atop0. rewrite orb_false_r. reflexivity.
  Qed.

  Lemma Mr0_visible : forall a : word, usp - 8388608 <= bv_unsigned a -> argH0 E0 a = false -> Mr0 a = FULL0 a.
  Proof using hid0.
    intros a Hc Ha. unfold Mr0, Mr, mrestrict. fold hid0. rewrite hid0_eq, Ha.
    replace (usp - 8388608 <=? bv_unsigned a) with true by (symmetry; apply Z.leb_le; exact Hc). rewrite orb_true_r. reflexivity.
  Qed.

  Lemma FULL0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> FULL0 a = Some (Z_to_bv 8 0).
  Proof using Hlau Hlaunch Mr0.
    generalize (eq_refl Mr0); intros _.
    intros a Ha. unfold FULL0, wrap_mem.
    assert (HW : stack_window_lo (in_kernel inp) mbase rdraw
                 <= bv_unsigned sp + stack_window_reach - stack_max_size)
      by exact (stack_window_lo_valid inp sp brk0 mbase rdraw Hlaunch Hlau).
    assert (Hs : stack_to_mem sp bsb a = None).
    { unfold stack_to_mem. replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; unfold usp in Ha; lia). reflexivity. }
    fold bsb. rewrite Hs.
    unfold stack_window_reach, stack_max_size, usp in *.
    replace (Z.leb (stack_window_lo (in_kernel inp) mbase rdraw) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  Qed.

  Lemma FULL0_low : forall a : word, bv_unsigned a < usp - 8388608 -> FULL0 a = None.
  Proof using Hlau.
    intros a Ha. unfold FULL0, wrap_mem.
    (* Run.stack_window_lo = max (ed_top - stack_max_size) (mbase + guard), and the image
       runs from sp to ed_top (length_bsb_eq), so the window starts at or above sp - 8 MiB: their band's low end *)
    assert (HW : usp - 8388608 <= stack_window_lo (in_kernel inp) mbase rdraw).
    { unfold stack_window_lo. pose proof length_bsb_eq as HL. unfold stack_image_size in HL.
      pose proof (Nat2Z.is_nonneg (length bsb)). unfold stack_max_size, usp, top in *. lia. }
    assert (Hs : stack_to_mem sp bsb a = None).
    { unfold stack_to_mem. replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; unfold usp in Ha; lia). reflexivity. }
    fold bsb. rewrite Hs. unfold stack_max_size, usp in *.
    replace (Z.leb (stack_window_lo (in_kernel inp) mbase rdraw) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  Lemma rdn_Mr0_stack : forall (a : word) n,
    usp <= bv_unsigned a -> bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
    (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n -> argH0 E0 x = false) ->
    rdn segs Mr0 a n = rdn segs (stack_to_mem sp bsb) a n.
  Proof using Hsp hid0.
    intros a n Ha Hn Hvis. pose proof usp_lo. unfold bsb.
    rewrite <- (rdn_wrap_stack_above segs inp mbase ph entryw sp rdraw a n) by (unfold usp in *; lia).
    apply rdn_ext; [exact Hn|]. intros x Hx. apply Mr0_visible; [pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply Hvis; exact Hx].
  Qed.

  Lemma split_u : forall E e b k, split_lit e = (b, k) -> 0 <= k -> k <= uE E e ->
    bv_unsigned (edenot E b) + k = uE E e.
  Proof using Mr0 hid0.
    intros E e b k Hs Hk Hle. unfold uE in *. rewrite (split_lit_denot E e b k Hs) in Hle |- *.
    pose proof (u64_range (edenot E b)) as Rb.
    rewrite Z_to_bv_unsigned in Hle |- *. unfold bv_wrap, bv_modulus in *. change (2 ^ Z.of_N 64) with (2 ^ 64) in *.
    destruct (Z_lt_le_dec (bv_unsigned (edenot E b) + k) (2 ^ 64)).
    - rewrite Z.mod_small by lia. reflexivity.
    - exfalso.
      assert ((bv_unsigned (edenot E b) + k) mod 2 ^ 64 = bv_unsigned (edenot E b) + k - 2 ^ 64).
      { replace (bv_unsigned (edenot E b) + k) with ((bv_unsigned (edenot E b) + k - 2 ^ 64) + 1 * 2 ^ 64) at 1 by lia.
        rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
      lia.
  Qed.

  Lemma adenot_SA : forall E b k, adenot E (SA b k) = Z_to_bv 64 (bv_unsigned (edenot E b) + k).
  Proof using . intros. unfold adenot, v_addi. cbn [a_base a_off]. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

  Lemma argH0_range : forall a : word, argH0 E0 a = true ->
    usp + 8 * argc + 16 <= bv_unsigned a < usp + 8 * argc + 8 * envc + 24
    \/ STR0 <= bv_unsigned a < utop.
  Proof using Hva Hve Mr0 hid0.
    intros a H. unfold argH0 in H.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; [left|right]; lia.
  Qed.

  Lemma not_argH0 : forall a : word,
    (bv_unsigned a < usp + 8 * argc + 16 \/ (usp + 8 * argc + 8 * envc + 24 <= bv_unsigned a < STR0)
     \/ utop <= bv_unsigned a) -> argH0 E0 a = false.
  Proof using Hfit Hlau Hva Hve Mr0.
    generalize (eq_refl Mr0); intros _.
    intros a H. destruct (argH0 E0 a) eqn:Ha; [|reflexivity]. apply argH0_range in Ha.
    pose proof len_av. pose proof len_ev. pose proof chead_eq. pose proof pad_range.
    pose proof gap_range. pose proof str0_hi. pose proof lstr_lo. pose proof RZ_range. unfold STR0 in *. lia.
  Qed.

  Lemma kword_stack : forall b k v (w : word),
    bv_unsigned (edenot E0 b) + k = bv_unsigned w ->
    usp <= bv_unsigned w -> bv_unsigned w + 8 <= usp + Z.of_nat (length bsb) ->
    (forall x : word, bv_unsigned w <= bv_unsigned x < bv_unsigned w + 8 -> argH0 E0 x = false) ->
    rdn segs (stack_to_mem sp bsb) w 8%nat = Some (word_le8 (edenot E0 v)) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof using Hlau Hsp RESX entryw hid0 ph.
    intros b k v w Hw Hlo Hhi Hvis Hrd. pose proof usp_fit. pose proof usp_lo. pose proof (u64_range w).
    cbn [kentry_ok]. split; [lia|].
    assert (Hfl : flat E0 (SA b k) (Z.of_nat 8)) by (unfold flat, estart; cbn [a_base a_off]; change (Z.of_nat 8) with 8; lia).
    split; [exact Hfl|].
    rewrite adenot_SA. cbn [a_base a_off]. rewrite Hw, Z_to_bv_bv_unsigned.
    rewrite rdn_Mr0_stack; [| lia | change (Z.of_nat 8) with 8; lia | exact Hvis].
    rewrite Hrd. rewrite n_to_le_8_spec. reflexivity.
  Qed.

  Lemma spb_eq : split_lit e_sp0 = (e_sp0, 0).
  Proof using . reflexivity. Qed.

  Let AUXW := auxv_words la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn).

  Lemma auxv_word_ok : forall (j : nat) v,
    (j < 2 * auxv_count rseq)%nat ->
    nth j AUXW (Z_to_bv 64 0) = edenot E0 v ->
    kentry_ok segs E0 Mr0 (KWord (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) 8 v).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0 la.
    intros j v Hj Hv. pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum.
    pose proof lstr_lo. pose proof bsb_ge. pose proof RZ_range. pose proof auxv_count_RZ.
    assert (Hab : split_lit e_auxv = (fst e_auxb, snd e_auxb)) by (unfold e_auxb; destruct (split_lit e_auxv); reflexivity).
    set (ab := fst e_auxb) in *. set (ak := snd e_auxb) in *.
    pose proof (split_u E0 e_auxv ab ak Hab) as Hs. rewrite u_e_auxv in Hs.
    assert (Hak : ak = 24) by (subst ak; vm_compute; reflexivity).
    specialize (Hs ltac:(lia) ltac:(lia)).
    apply (kword_stack ab (ak + 8 * Z.of_nat j) v (sp + nat_to_word (auxv_off argv envp + 8 * j))%bv).
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; [|lia]. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; [|lia]. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold auxv_off, usp in *; [|lia].
      rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. unfold STR0. lia.
    - rewrite <- Hv.
      exact (read_auxv_word segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi' j Hj).
  Qed.

  Lemma rseq_z_one : forall b, rseq_z b = 1 -> b = true.
  Proof. intros [|] H; [reflexivity | discriminate H]. Qed.

  (* a key-only auxv fact *)
  Lemma auxk_ok : forall i ty,
    (0 <= i < Z.of_nat (auxv_count rseq)) ->
    nth (Z.to_nat (2 * i)) AUXW (Z_to_bv 64 0) = Z_to_bv 64 ty ->
    know_ok segs E0 Mr0 (auxk i ty).
  Proof.
    intros i ty Hi H1. unfold auxk.
    constructor; [|constructor].
    replace (snd e_auxb + 16 * i) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i))) by lia.
    apply auxv_word_ok; [lia|]. rewrite H1. reflexivity.
  Qed.

  Lemma auxw_ok : forall i ty v,
    (0 <= i < Z.of_nat (auxv_count rseq)) ->
    nth (Z.to_nat (2 * i)) AUXW (Z_to_bv 64 0) = Z_to_bv 64 ty ->
    nth (Z.to_nat (2 * i + 1)) AUXW (Z_to_bv 64 0) = edenot E0 v ->
    know_ok segs E0 Mr0 (auxw i ty v).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0 la.
    intros i ty v Hi H1 H2. unfold auxw.
    constructor; [|constructor; [|constructor]].
    - replace (snd e_auxb + 16 * i) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i))) by lia. apply auxv_word_ok; [lia|]. rewrite H1. reflexivity.
    - replace (snd e_auxb + 16 * i + 8) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i + 1))) by lia. apply auxv_word_ok; [lia|]. exact H2.
  Qed.

  Lemma kr_ok : forall e lo hi, lo <= uE E0 e <= hi -> kentry_ok segs E0 Mr0 (KRange e lo hi).
  Proof using cs0 fs gid groups mbase net stdin. intros e lo hi H. cbn [kentry_ok]. unfold uE in H. exact H. Qed.

  Lemma Mr0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> Mr0 a = Some (Z_to_bv 8 0).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve LSTR RESX bsb hid0.
    intros a Ha. pose proof usp_lo. pose proof len_av.
    rewrite Mr0_visible; [apply FULL0_below; exact Ha | pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply not_argH0; lia].
  Qed.

  Lemma stack_window_ok :
    kentry_ok segs E0 Mr0 (KWr (SA e_sp0 (-6144513)) (ELit 6144513))
    /\ kentry_ok segs E0 Mr0 (KZero (SA e_sp0 (-6144513)) (ELit 6144513)).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_hi.
    assert (Hst : estart E0 (SA e_sp0 (-6144513)) = usp - 6144513).
    { unfold estart. cbn [a_base a_off]. pose proof u_e_sp0 as U. unfold uE in U. rewrite U. lia. }
    assert (Hl : elenZ E0 (ELit 6144513) = 6144513) by (apply elenZ_lit; lia).
    assert (Hfl : flat E0 (SA e_sp0 (-6144513)) (elenZ E0 (ELit 6144513))).
    { unfold flat. rewrite Hst, Hl. lia. }
    split; cbn [kentry_ok]; (split; [exact Hfl|]); rewrite Hst, ?Hl.
    - intros d m Hd Hdm. apply store_ok_of_all; rewrite u_small by lia; [lia|].
      intros x Hx. unfold wview. rewrite (Mr0_below x) by lia. discriminate.
    - intros i Hi. apply Mr0_below. rewrite u_small by lia. lia.
  Qed.

  Lemma argc_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 0) 8 (EVar V_ARGC)).
  Proof using Hfit Hlau Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    apply (kword_stack e_sp0 0 (EVar V_ARGC) sp).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. unfold usp. lia.
    - unfold usp. lia.
    - unfold usp in *. lia.
    - intros x Hx. apply not_argH0. unfold usp in *. lia.
    - pose proof (read_argc inp mbase ph entryw segs sp rdraw) as RW.
      assert (Hv : len_word argv = edenot E0 (EVar V_ARGC)).
      { apply bv_eq. destruct uE0 as (_ & _ & U3 & _). unfold uE in U3. rewrite U3.
        pose proof len_av. unfold len_word, argc in *. rewrite u64_lit by lia. reflexivity. }
      rewrite inp_argv in RW. rewrite <- Hv. apply RW. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
  Qed.

  Lemma cat_argv0_eq :
    bv_unsigned (cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0) = STR0.
  Proof.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof RZ_range.
    rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0 Hav0).
    change (total_arg_bytes_nat (firstn 0 (in_argv inp))) with 0%nat.
    rewrite (cat_string_base_offset Sv48 inp mbase sp brk0 rdraw Hlau).
    change (kb_rseq (in_kernel inp)) with rseq. change (in_execfn inp) with efn.
    change (in_argv inp) with argv. change (in_envp inp) with envp.
    unfold STR0, CHEAD, W, usp, rseq, top, execfn, cat_string_off in *.
    rewrite nat_to_word_add_merge, word_add_nat, u64_lit by lia. lia.
  Qed.

  Lemma argv0_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 8) 8 (e_str0 RZ)).
  Proof using Hfit Hlau Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    apply (kword_stack e_sp0 8 (e_str0 RZ) (sp + nat_to_word (8 + 8 * 0))%bv).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold usp in *; lia.
    - pose proof (read_argv_ptr_k segs inp mbase ph entryw sp rdraw 0) as RW.
      assert (Hv : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0
                   = edenot E0 (e_str0 RZ)).
      { apply bv_eq. rewrite cat_argv0_eq. pose proof u_e_str0 as U. unfold uE in U. rewrite U. reflexivity. }
      rewrite <- Hv. apply RW; [exact Hav0|]. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
  Qed.

  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 (e_argv1w RZ)).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    unfold kw_argv1.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    assert (Hw1 : edenot E0 (e_argv1w RZ) = if (1 <? argc) then edenot E0 (e_str1 RZ) else Z_to_bv 64 0).
    { unfold e_argv1w. cbn [edenot]. destruct uE0 as (_ & _ & U3 & _). unfold uE in U3. cbn [edenot] in U3.
      apply bv_eq. rewrite u_mul64, u_sltu64, u64_lit, U3 by lia.
      pose proof (u64_range (edenot E0 (e_str1 RZ))).
      destruct (1 <? argc); [rewrite Z.mul_1_l, Z.mod_small by lia; reflexivity | rewrite u64_lit by lia; reflexivity]. }
    apply (kword_stack e_sp0 16 (e_argv1w RZ) (sp + nat_to_word (8 + 8 * 1))%bv).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold usp in *; lia.
    - rewrite Hw1. destruct (1 <? argc) eqn:Hc.
      + apply Z.ltb_lt in Hc. assert (Hav1 : (1 < length argv)%nat) by (unfold argc in Hc; lia).
        pose proof (read_argv_ptr_k segs inp mbase ph entryw sp rdraw 1) as RW.
        assert (Hv : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 1
                     = edenot E0 (e_str1 RZ)).
        { apply bv_eq.
          pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof RZ_range.
          assert (TF : forall l : list (list byte), (0 < length l)%nat ->
                        Z.of_nat (total_arg_bytes_nat (firstn 1 l)) = Z.of_nat (length (nth 0 l [])) + 1)
            by (intros [|x t] Hl; [cbn in Hl; lia|]; change (firstn 1 (x :: t)) with [x]; cbn -[Z.of_nat Z.add]; lia).
          pose proof (TF argv Hav0) as TF0.
          pose proof u_e_str1 as U. unfold uE in U.
          rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 1 Hav1).
          rewrite (cat_string_base_offset Sv48 inp mbase sp brk0 rdraw Hlau).
          change (kb_rseq (in_kernel inp)) with rseq. change (in_execfn inp) with efn.
          change (in_argv inp) with argv. change (in_envp inp) with envp.
          rewrite U. unfold STR0, CHEAD, W, usp, L0, rseq, top, execfn, cat_string_off in *.
          rewrite nat_to_word_add_merge, word_add_nat, u64_lit by lia. lia. }
        rewrite <- Hv. apply RW; [exact Hav1|]. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
      + apply Z.ltb_ge in Hc. assert (Hav1 : length argv = 1%nat) by (unfold argc in Hc; pose proof Hav0; lia).
        pose proof (read_argv_null segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as RW.
        rewrite inp_argv in RW. rewrite Hav1 in RW.
        exact RW.
  Qed.

  Lemma atrandom_ok : kentry_ok segs E0 Mr0 (KBlob (SA (fst (e_atrb RZ)) (snd (e_atrb RZ))) (ELit 16) K_RND).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof lstr_lo.
    pose proof RZ_range.
    assert (Hab : split_lit (e_atrandom RZ) = (fst (e_atrb RZ), snd (e_atrb RZ)))
      by (unfold e_atrb; destruct (split_lit (e_atrandom RZ)); reflexivity).
    set (ab := fst (e_atrb RZ)) in *. set (ak := snd (e_atrb RZ)) in *.
    pose proof (split_u E0 (e_atrandom RZ) ab ak Hab) as Hs. rewrite u_e_atrandom in Hs.
    assert (Hak : ak = 24 + AUXSZ RZ) by exact (e_atrb_off rseq). unfold AUXSZ in Hak.
    specialize (Hs ltac:(lia) ltac:(lia)).
    assert (Hst : estart E0 (SA ab ak) = usp + CHEAD - 16) by (unfold estart; cbn [a_base a_off]; lia).
    assert (Hl : elenZ E0 (ELit 16) = 16) by (apply elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl.
    assert (HE : eb E0 K_RND = at_random_bytes (ed_random rdraw)) by (unfold E0; cbn [eb]; rewrite Nat.eqb_refl; reflexivity).
    rewrite HE.
    split; [unfold flat; rewrite Hst; unfold usp in *; lia|].
    split; [rewrite length_at_random_bytes; reflexivity|].
    intros i Hi.
    destruct (at_random_off segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as [off (Hp & Hoff & Hmod & Hrd)].
    rewrite inp_argv, inp_envp, inp_rseq in Hp, Hoff, Hrd.
    assert (Hu : bv_unsigned (at_random_ptr sp rseq argv envp) = usp + CHEAD - 16).
    { rewrite Hp, word_add_nat, u64_lit by (unfold usp in *; lia). unfold CHEAD. lia. }
    specialize (Hrd (Z.to_nat i) 1%nat ltac:(lia)). fold bsb in Hrd.
    rewrite (AsanCeil.firstn1_skipn_nth _ _ (Z_to_bv 8 0)) in Hrd by (rewrite length_at_random_bytes; lia).
    assert (Ha : (at_random_ptr sp rseq argv envp + nat_to_word (Z.to_nat i))%bv = Z_to_bv 64 (usp + CHEAD - 16 + i)).
    { apply bv_eq. rewrite word_add_nat, Hu, u64_lit, u64_lit; unfold usp in *; lia. }
    rewrite Ha in Hrd.
    rewrite Mr0_visible; [| rewrite u64_lit; pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply not_argH0; rewrite u64_lit; unfold STR0, usp in *; lia].
    unfold FULL0. rewrite (wrap_above_sp inp mbase ph entryw sp rdraw) by (rewrite u64_lit; unfold usp in *; lia). fold bsb.
    cbn [rdn] in Hrd.
    destruct (stack_to_mem sp bsb (Z_to_bv 64 (usp + CHEAD - 16 + i))) as [b|] eqn:Hstk.
    - cbn in Hrd. injection Hrd as ->. reflexivity.
    - exfalso. unfold stack_to_mem in Hstk. fold usp in Hstk. rewrite u64_lit in Hstk by (unfold usp in *; lia).
      replace (usp <=? usp + CHEAD - 16 + i) with true in Hstk by (symmetry; apply Z.leb_le; lia).
      cbv zeta in Hstk.
      replace (usp + CHEAD - 16 + i - usp <? Z.of_nat (length bsb)) with true in Hstk by (symmetry; apply Z.ltb_lt; lia).
      apply nth_error_None in Hstk. lia.
  Qed.

  Lemma kimg_ok : kentry_ok segs E0 Mr0 (KImg (img_lo A) (img_hi A)).
  Proof using Hlau Hsp IMG bsb lim.
    pose proof usp_lo. pose proof (if_hull _ _ _ IMG) as (H1 & H2 & H3 & H4). cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    unfold Mr0, Mr, mrestrict. destruct (hid A argH0 E0 cs0 model0 (Z_to_bv 64 i)); [reflexivity|].
    apply FULL0_low. rewrite u64_lit; lia.
  Qed.

  Lemma rw_window_ok : kentry_ok segs E0 Mr0 (KWr (SA (ELit 0) (rw_lo A)) (ELit (rw_len A))).
  Proof using IMG hid0.
    pose proof (if_rw _ _ _ IMG) as ((R1 & R0 & R2) & R3).
    assert (Hst : estart E0 (SA (ELit 0) (rw_lo A)) = rw_lo A) by (unfold estart; cbn [a_base a_off]; rewrite edenot_lit, u64_lit; lia).
    assert (Hl : elenZ E0 (ELit (rw_len A)) = rw_len A) by (apply elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl. split; [unfold flat; rewrite Hst; lia|].
    intros d m Hd Hdm. destruct m as [|m']; [reflexivity|].
    assert (Hu : bv_unsigned (Z_to_bv 64 (rw_lo A + d)) = rw_lo A + d) by (apply u_small; rewrite Nat2Z.inj_succ in Hdm; lia).
    apply store_ok_of_all; rewrite Hu; [lia|].
    intros x Hx. apply R3. lia.
  Qed.

  Lemma atr_ptr_eq : at_random_ptr sp rseq argv envp = edenot E0 (e_atrandom RZ).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve bsb segs.
    pose proof usp_lo. pose proof usp_fit. pose proof chead_eq. pose proof gap_range.
    pose proof len_av. pose proof len_ev. pose proof bsb_ge. pose proof RZ_range.
    destruct (at_random_off segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as [off (Hp & Hoff & _ & _)].
    rewrite inp_argv, inp_envp, inp_rseq in Hp, Hoff.
    apply bv_eq. rewrite Hp, word_add_nat, u64_lit by (unfold CHEAD, usp in *; lia).
    pose proof u_e_atrandom as U. unfold uE in U. rewrite U. unfold CHEAD, usp. lia.
  Qed.

  Lemma auxv_null_ok : know_ok segs E0 Mr0 (auxw (26 + 2 * RZ) 0 (ELit 0)).
  Proof.
    pose proof auxv_count_RZ. pose proof RZ_range.
    destruct (auxv_words_null la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn)) as [N1 N2].
    apply auxw_ok; [lia | exact N1 | rewrite edenot_lit; exact N2].
  Qed.

  Lemma init_kn_with_ok : forall atr, kentry_ok segs E0 Mr0 atr -> know_ok segs E0 Mr0 (init_kn_with RZ atr A).
  Proof using AUXW Hapc Hbrk Hfit Hlau Hlaunch Hsp Huid Hva Hve IMG RESX bsb hid0.
    intros atr Hatr.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof gap_range. pose proof chead_eq. pose proof length_bsb_sum. pose proof lstr_lo.
    pose proof brk_range as [B1 B2]. pose proof bsb_ge. pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    pose proof (if_ph _ _ _ IMG) as (P1 & P2 & P3). pose proof RZ_range. pose proof auxv_count_RZ.
    destruct uE0 as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    unfold init_kn_with.
    destruct stack_window_ok as [SW1 SW2].
    apply Forall_app; split.
    { apply Forall_cons; [apply kr_ok; rewrite U1; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U2; lia|].
      apply Forall_cons; [apply kr_ok; unfold eaddz, uE; rewrite mkAlu_denot, edenot_lit, u_add64, u64_lit by lia;
                          pose proof u_e_atrandom as U; unfold uE in U; rewrite U; rewrite Z.mod_small by lia; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_atr8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_sp0; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_sp8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U3; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U4; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U5; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_L1; pose proof L1_range; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_uid; unfold valid_id in Huid; pose proof (u64_range uid); lia|].
      (* rows 50/51 (K): their knowledge has no KRange on V_HW (the auxv pair 10 still claims it) *)
      apply Forall_cons; [apply kr_ok; rewrite U8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U6; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U7; unfold BRK_ASLR in *; lia|].
      apply Forall_cons; [exact SW1|].
      apply Forall_cons; [exact SW2|].
      apply Forall_cons; [exact argc_word_ok|].
      apply Forall_cons; [exact argv0_word_ok|].
      apply Forall_cons; [exact argv1_word_ok|].
      apply Forall_nil. }
    repeat (apply Forall_app; split).
    10: exact auxv_null_ok.
    9: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           reflexivity
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           exact atr_ptr_eq ].
    1-8: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           try reflexivity .. ].
    all: try (rewrite edenot_lit; reflexivity).
    1: rewrite edenot_lit, P1; reflexivity.
    1: rewrite edenot_lit, P2; reflexivity.
    1: rewrite edenot_lit, P3; reflexivity.
    apply Forall_cons; [exact Hatr|].
    apply Forall_cons; [exact kimg_ok|].
    apply Forall_cons; [exact rw_window_ok|].
    apply Forall_nil.
    (* the rest of the auxv (auxv_more) *)
    all: try unfold auxv_more.
    all: repeat (apply Forall_app; split).
    all: try (apply auxk_ok;
              [ lia
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                reflexivity ]).
    all: try (apply auxw_ok;
              [ lia
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                reflexivity
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                first [ reflexivity | rewrite edenot_lit; reflexivity | rewrite edenot_lit, <- Hapc; reflexivity ] ]).
    all: destruct (Z.eqb RZ 1) eqn:E1; [|constructor].
    all: apply Z.eqb_eq in E1.
    all: assert (Hk : kb_rseq kb = true)
           by (pose proof E1 as E2; unfold RZ in E2; apply rseq_z_one in E2; unfold rseq in E2; exact E2).
    all: pose proof auxv_count_RZ as HC.
    all: repeat (apply Forall_app; split).
    all: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries, la, launch_auxv, inp, recorded_kernel; cbn [la_rseq in_kernel kb_rseq];
           rewrite Hk;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           reflexivity
         | unfold AUXW, auxv_words, auxv_entries, la, launch_auxv, inp, recorded_kernel; cbn [la_rseq in_kernel kb_rseq];
           rewrite Hk;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           first [ reflexivity | rewrite edenot_lit; reflexivity ] ].
  Qed.

  Lemma init_kn_ok : know_ok segs E0 Mr0 (init_kn RZ A).
  Proof using AUXW Hapc Hbrk Hfit Hlau Hlaunch Hsp Huid Hva Hve IMG RESX bsb hid0. exact (init_kn_with_ok _ atrandom_ok). Qed.


  Lemma init_regs_nth : forall n, nth n init_regs (ELit 0) = if Nat.eqb n 2 then e_sp0 else ELit 0.
  Proof using .
    intros n. unfold init_regs.
    do 32 (destruct n as [|n]; [reflexivity|]). cbn. destruct n; reflexivity.
  Qed.

  Lemma init_regs_ok : regs_ok E0 init_regs R0.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    intros r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
    - assert (r = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; lia). subst r. reflexivity.
    - rewrite init_regs_nth. pose proof (ridx_range r) as Hlt.
      destruct (Nat.eqb (ridx r) 2) eqn:H2.
      + apply Nat.eqb_eq in H2. rewrite edenot_e_sp0.
        assert (r = 2%bv) by (rewrite <- (ridx_roundtrip r); rewrite H2; apply bv_eq; reflexivity). subst r. reflexivity.
      + rewrite edenot_lit. apply Nat.eqb_neq in H2.
        rewrite <- (ridx_roundtrip r). rewrite <- (ridx_roundtrip r) in Hr0.
        set (n := ridx r) in *. clearbody n.
        do 32 (destruct n as [|n]; [first [exfalso; lia | vm_compute in Hr0 |- *; first [discriminate | reflexivity]] |]).
        exfalso. lia.
  Qed.

  (* rows 50/51 (theirs, unchanged by the port): SINV0's sp and their band's ends *)
  Lemma SINV0_sp : forall E M, SINV0 E M -> uE E e_sp0 = usp.
  Proof using Hfit Hlau Hsp Hva Hve.
    intros E M [H1 _]. rewrite <- u_e_sp0. unfold e_sp0, eadd, escale, uE. rewrite !mkAlu_denot, !mkMd_denot. cbn [edenot].
    rewrite (H1 V_S1) by (unfold NX0, V_S1; lia). rewrite (H1 V_S2) by (unfold NX0, V_S2; lia). reflexivity.
  Qed.

  Lemma u_e_band : uE E0 e_band = usp - 8388608.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. rewrite APS.e_band_eq. unfold eaddz, uE. rewrite mkAlu_denot, edenot_lit, u_add64, u_lit64.
    change (bv_unsigned (edenot E0 e_sp0)) with (uE E0 e_sp0). rewrite u_e_sp0. change ((-8388608) mod two64) with 18446744073701163008.
    replace (usp + 18446744073701163008) with ((usp - 8388608) + 1 * 2 ^ 64) by lia.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
  Qed.
  Lemma u_e_bandlen : uE E0 e_bandlen = 2 ^ 47 + 8388608 - usp.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. unfold e_bandlen, esub, uE. rewrite mkAlu_denot, edenot_lit, u_sub64, u64_lit by lia.
    change (bv_unsigned (edenot E0 e_sp0)) with (uE E0 e_sp0). rewrite u_e_sp0. apply Z.mod_small. lia.
  Qed.

  Lemma allowA_init : allowA A E0 cs0 =
    [(pagedown (img_lo A), pageup (img_lo A + (img_hi A - img_lo A)));
     (pagedown (shadow_off A + img_lo A / 8), pageup (shadow_off A + (img_lo A + (img_hi A - img_lo A)) / 8));
     (pagedown (usp - 8388608), pageup (usp - 8388608 + (2 ^ 47 + 8388608 - usp)));
     (pagedown (shadow_off A + (usp - 8388608) / 8), pageup (shadow_off A + (usp - 8388608 + (2 ^ 47 + 8388608 - usp)) / 8))].
  Proof using Hfit Hlau Hsp Hva Hve IMG bsb.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    unfold allowA, cs0, init_acs_of, init_acs_of_with, init_vis. cbn [a_vis a_ghost app flat_map allow1 fst snd].
    unfold sh_lo, sh_hi. cbn [fst snd]. rewrite u_e_band, u_e_bandlen.
    unfold uE. rewrite !edenot_lit, !u64_lit by (unfold KHI in *; lia). reflexivity.
  Qed.

  Lemma abytes_init : A_bytes (allowA A E0 cs0) <= vis_cost (img_hi A - img_lo A) + vis_cost BANDLEN
                      /\ vis_cost (img_hi A - img_lo A) + vis_cost BANDLEN <= LIMIT.
  Proof using Hfit Hlau Hsp Hva Hve IMG bsb.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4). pose proof (if_shadow _ _ _ IMG) as S1.
    pose proof usp_lo. pose proof usp_hi.
    rewrite allowA_init. cbn [A_bytes fst snd]. unfold vis_cost, BANDLEN, LIMIT, source_alloc_limit.
    replace (img_lo A + (img_hi A - img_lo A)) with (img_hi A) by lia.
    replace (usp - 8388608 + (2 ^ 47 + 8388608 - usp)) with (2 ^ 47) by lia.
    assert (P1 : forall z, z mod 4096 = 0 -> pagedown z = z) by (intros z Hz; unfold pagedown; lia).
    assert (P2 : forall z, z mod 4096 = 0 -> pageup z = z) by (intros z Hz; unfold pageup; lia).
    rewrite (P1 (img_lo A) I3), (P2 (img_hi A) I4).
    pose proof (pageup_minus_pagedown (shadow_off A + img_lo A / 8) (shadow_off A + img_hi A / 8) ltac:(lia)).
    pose proof (pageup_minus_pagedown (usp - 8388608) (2 ^ 47) ltac:(lia)).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    pose proof (pageup_minus_pagedown (shadow_off A + (usp - 8388608) / 8) (shadow_off A + 2 ^ 47 / 8) ltac:(lia)).
    unfold sp_window_lo in *.
    split; lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  Qed.

  Theorem init_cs_ok : cs_ok segs A NX0 LIMIT SINV0 argH0 fs E0 cs0 R0 FULL0 model0.
  Proof using Hapc Hbrk Hfit Hlau Hlaunch Hlim Hmb Hsp Huid Hva Hve IMG.
    (* rows 50/51 (K): THEIR init_cs_ok field by field,
       with the twin's bullets for co_res / co_limit / co_wf / co_totsz / co_brk and the new co_mres /
       co_vdso / co_rdr, and co_split's point moved to the vDSO pair's base *)
    ltac2:(KReplay.run1 (kr_t_AsanInit ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g01\Ug007mS10g00=@S11g01^9S12g00V4S13g00N0S14g002HS15Q15Q15Q15Q15Q15g003RS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g01^[S1?g01_RS1@O1g01W3S1AQ1=O1S1BO3S1CQ10Q11g011`S1Dg01a0S1EQ1=g01aPO2O1S1Fg01bHQ1@O1g01c<S1GO3S1HQ10Q11Q1>g01d_S1IQ1@O1Q1BO3S1JQ10Q11Q1DQ1EQ1=Q1=O2S1KO1S1Lg01eSg01fMS1MQ1@O1O1S1Ng01gDS1OQ1Kg01gaS1Pp,4segsO1p,4RESXO3S1QO3S1RQ10Q11Q1Lg01h_Q1MQ1@O1O1S1Sg012@S1TQ1KO1S1UO3S1VQ10Q11Q1Lg01iUQ1MQ1@O1O1S1WQ1UO3S1XQ10Q11Q1Lg01jOS1YQ1@O1Q1UO3S1ZQ10Q11Q1DQ1=O1S1[g01kGS1\Q1@O1Q1TQ1=O1S1]O3S1^Q10Q11g00=ZS1_g01lGQ1MQ1@O1O1S1`p,3limO3S1aQ10Q11Q1=g01m>Q1MQ1@O1O1S1bp,4brk0O3S1cQ10Q11Q1=g01n3Q1MQ1@O1O1S1dp,4brk0O3S1eQ10Q11Q1=g01nnQ1MQ1@O1O1S1fp,5mbaseO3S1gQ11Q1_g01oiS1hQ1@O1g009fS1iO3S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2Q10Q1CQ1ug021Fp,4segsp,1Ag022iS1vg024BS1wg025ZS1xg0277S1yp,2fsg00?VS1zp,3cs0g028TS1{g029nS1|Q1@O<S1}f0Q1CQ1uQ10Q1HQ1tQ1}f0Q1HQ1tQ10Q1JQ1sQ1}f0Q1JQ1sQ10Q1RQ1rQ1}f0Q1RQ1rQ10Q1VQ1qQ1}f0Q1VQ1qQ10Q1XQ1pQ1}f0Q1XQ1pQ10Q1ZQ1oQ1}f0Q1ZQ1oQ10Q1^Q1nQ1}f0Q1^Q1nQ10Q1aQ1mQ1}f0Q1aQ1mQ10Q1cQ1lQ1}f0Q1cQ1lQ10Q1eQ1kQ1}f0Q1eQ1kQ10Q1gQ1jQ1}f0Q1gQ1jg02;Kp,4segsp,1Ap,2php,3IMGO4Q10Q10g001NS1~Q1ig02<eS20p,1AO1O2S21Q1~Q20p,1AO1g02>AS22p,1AO1O2S23O2S24Q10Q1~Q22p,1AO1g0062S25g001jS26Q15Q16O1O1S27Q26Q1:O1S28O2S29O2S2:Q10Q11Q1_g00E`S2;Q20p,1AO1Q26Q15Q15Q15Q15Q15Q15Q1;O1S2<O1S2=O1O1S2>O1O1S2?O1S2@O2S2AQ1iO3S2BQ11Q1_Q2;Q22p,1AO1Q2@O2S2CQ1iO3S2DO2S2EO2S2FO2Q10Q24Q2FQ1}f0Q24Q2FQ10Q2:Q2EQ1}f0Q2:Q2EQ10Q2BQ2DQ1}f0Q2BQ2Dg02?]Q10Q10Q1~Q22p,1AO1g00MFS2GQ1<p,4brk0O2S2HO2Q1~Q2Hg005US2IQ22p,1AO1g02A>O2O2O2S2JQ11Q1_Q2;Q2HQ2@O2S2KQ1iO3S2LO2Q10Q2JQ2LQ1}f0Q2JQ2Lg02B\p,4brk0O1Q10Q1~Q1iQ2HO2S2Mg01;cS2NQ2HQ25Q27Q26Q1;O1S2OO2S2PO2S2QO2Q10Q2MQ2QQ1}f0Q2MQ2Qg02D8Q10Q1~g02E[g02G5p,1AQ1zp,3cs0O3S2RO1S2SQ2Ig02HWS2Tg02J5S2UQ22p,1AO1Q20p,1AO1O2S2VO1S2WQ2Tg02JRS2XO1O2S2YO2S2ZQ1~Q2YQ1wO2S2[O2Q10Q2ZQ2[Q1}f0Q2ZQ2[g02Kop,4segsp,1AQ1vQ1wQ1xQ1yp,2fsQ1zp,3cs0Q1{Q1|Q1@g02MRg02O6Q1zg02P\g02R;S2\p,3cs0O1O1Q1{O3eg00j;S2]Q1Dg02SUS2^O1Q1TQ2^O1O2Q11Q1DQ2^O1g02U6Q2\p,3cs0O1O1Q1TQ2^O1O3eg02VTg02X6p,4segsQ1zg02Y\p,1AQ1yQ1zp,3cs0Q1@Q1|O6g02[:p,3cs0O1O4eg00UVS2_Q1>Q1BQ1>Q11Q1>f0Q1BO3i201opB0120Q2]Q1>Q1BO2S2`Q1?Q1@O1fyO6Q1CeQ2]Q1FQ1GO2g02\RQ1zg02^4p,3cs0O1Q1@O3eQ2]g02_NS2ap,2fsO2Q11Q2ag02`<Q1@O1p,2fsO3eQ2_Q1>Q1BQ1>Q11g01KRS2bg02`oS2cQ2cO3S2dQ11Q1>f1Q1BO3pB1000pB0120Q2dQ2`pB0000Q1IQ1@O1fqO6Q11Q2bg02aOp,3cs0O1Q2cO3Q1JpB1000eQ2_Q1LQ1QQ1Lg02bmS2eQ1LQ1LQ10Q11Q1Lf1Q1OQ1KQ1Pp,4segsO1f0O3S2fO3Q10g02cGS2gQ1Kg02chS2hp,1AO1f0O3S2iQ10g02eQS2jg010dS2kQ1Kf0O2g02ekS2lp,1AO1O2S2mQ10Q1~g02gGS2nf0O1g02hlS2op,1AO1O2S2pQ2gQ1KQ1KQ1~g02jLS2qQ2Ig02jiS2rQ2@O2S2sQ2rO2S2tQ2GQ1<g02lBS2uQ1=Q1=f0O3O2S2vO2i212ivpB0121S2wf0O3S2xO2O2O2S2yO2i222rxpB0122O2i231lpB0123g02l_S2zQ10Q10Q1~Q2Ug02nAS2{Q26g002mS2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q16O1O1S2}O1S2~O1O1O1O1O1O1O1O1O1S30O2p,4VTOPO2S31Q1~p,4VTOPQ2GQ1<p,5mbaseO2S32O2S33O2S34Q11Q1_Q2;p,4VTOPQ2@O2S35Q1iO3S36O2S37Q10Q34Q36Q2eQ1LQ1LQ10Q11Q1LQ1QQ2fO3Q2yO2pB0122S38O2S39f0Q34Q10Q31Q33Q36Q39pB1000f0Q31Q33Q36g02o=S3:Q10Q10Q1~Q2{Q32O2S3;Q1~Q32g030]O2S3<O2S3=Q11Q1_Q2;Q32g031YS3>O2S3?Q1iO3S3@O2S3AQ10Q3=Q3@Q39f0Q3=Q10Q3;Q3<Q3@Q39pB1000f0Q3;Q3<Q3@g032Qp,4segsp,1Ap,2php,3IMGO4Q10Q2jg00ofS3BQ3Bg010ES3CO1O1S3DQ2lp,1AO1O2S3EQ2jQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3BQ3DO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1O1O1O1O1O1O1S3Qg033kS3Rp,1AO1O2S3SO2Q10Q3EQ3SQ39f0Q3EQ3Sg035GS3TQ1~Q26Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2|Q15Q16O1O1S3UO1S3VO1S3WO1O1O1O1O1O1O1O1O1O1O1O1O1S3XQ2op,1AO1O2S3Yg036lS3ZQ1LQ38p,4RESXg037FS3[Q11Q1LQ1QQ1QO3Q10Q2gQ1KQ2hp,1AO1p,4RESXO3S3\Q10Q2jQ2kQ1Kp,4RESXO2S3]Q2lp,1AO1O2S3^Q10Q1~Q2np,4RESXO1Q2op,1AO1O2S3_Q2gQ1KQ2wp,4RESXO3S3`O2S3aO2S3bO2Q2]Q1LQ1QO2Q3[Q3\Q3bQ2_Q1Lg01N@S3cQ1Kg037aS3dQ1=Q1=g00_:S3eQ1<Q2Up,4VTOPQ26Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2|Q16O1O1S3fO1S3gO1S3hO1O1O1O1O1O1O1O1O1O1O1S3iO2S3jO2S3kQ3eQ1<Q26Q15Q15Q2?O1S3lO1S3mO1S3nO2S3oO4S3pQ3cQ1KQ3dQ1=Q1=Q3eQ1<Q2IQ3jQ3nO2S3qO2S3rQ3eQ1<Q26Q3lO1S3sO2S3tO4S3uQ1UO3S3vO3S3wQ1LQ2ii244RESXpB0124g038AS3xQ1KQ2hp,1AO1Q3pQ3vQ3[Q2NQ1iQ2GQ1<g038bS3yQ1=Q1=Q3pO3O2S3zO2Q10Q11Q1_Q2;Q2GQ1<Q2uQ1=Q1=Q3pO3O2S3{Q2@O2Q1iO3S3|Q10Q11Q1_Q2;Q3zQ2@O2Q1iO3S3}Q10Q1~Q22p,1AO1Q3{O2S3~Q10Q1~Q2sQ3{O2S40Q1~Q2IQ3{Q3zO2Q25Q27Q26Q2|Q2|Q2|Q3UO1S41O1S42O1S43O1S44O2S45O2S46O2S47O2S48O2S49O2Q2]g01>`g01?FO2S4:Q3[Q3|Q49Q2_Q1_Q3jQ1_Q11Q1_Q2;f0Q2@O2Q1iO3S4;i251zpB0125S4<Q2]Q1_g039?g03:?Q32Q2UQ2GQ1<p,2spO2S4=g03:\O2S4>O2S4?O1S4@O2Q11Q1_p,4VTOPQ4@O3S4AeS4BQ4AQ2]Q1_Q2IQ2Ip,3uspp,5CHEADO2p,1WO2S4CO2Q11Q1_p,4STR0Q4CO3S4DeS4EQ4DQ2]Q1_g00jUS4Fg00k5p,4rseqp,2spp,3topp,4argvp,4envpp,6execfnO6S4GO1S4HO2Q11Q1_p,1WQ4HO3S4IeS4JQ4IQ2]Q1_Q4Fg00l7p,4argvp,4envpp,6execfnO3S4KO1S4LO2Q11Q1_p,4LSTRQ4LO3S4MeS4NQ4MQ2]Q1_Q4Fg00m?p,4rseqp,4argvp,4envpO3S4OO1S4PO2Q11Q1_p,5CHEADQ4PO3S4QeS4RQ4QQ2]Q1_Q4Fg00nCS4Sg00nfp,4argvp,4envpO2S4TQ3DO2S4UO1S4VO2Q11Q1_p,1GQ4VO3S4WeS4XQ4WQ2]Q1_Q4FQ2kQ13Q14Q18O1S4YO1S4Zg011DS4[Q1DQ4ZO1S4\Q3BQ3CO1p,4argvQ1TQ4ZO1S4]O4O2S4^O1S4_O2Q11Q1_p,2L1Q4_O3S4`eS4aQ4`Q2]Q1_Q4FQ2kQ4ZQ4[Q4\Q3Cp,4argvQ4]O4O2S4bO1S4cO2Q11Q1_p,2L0Q4cO3S4deS4eQ4dQ2]Q1_Q4FQ2kQ4\p,4envpO2S4fO1S4gO2Q11Q1_p,4envcQ4gO3S4heS4iQ4hQ2]Q1_Q4FQ2kQ4\p,4argvO2S4jO1S4kO2Q11Q1_p,4argcQ4kO3S4leS4mQ4lQ2]Q1_Q2GQ1<p,3topO2S4nO2Q11Q1_p,4utopQ4nO3S4oeS4pQ4oQ2]Q1_Q4=O2S4qQ11Q1_p,3uspQ4=O3S4reS4sQ4rQ2]Q1_g012`S4tp,4rseqO1O2Q11Q1_p,2RZQ4tp,4rseqO1O3S4ueS4vQ4ug014<S4wQ4WQ11Q1_p,1GQ2;Q4FQ4TO1S4xQ27O2S4yO3S4zg014cS4{Q1_Q1_Q11Q1_O1Q1_f0i261xpB0126Q11Q1_O1Q1_Q1_g015HQ11Q1_f1f0O3O1i271ypB0127pB0126p,1Gp,1GQ2]Q1_p,1GO2Q4VQ1_f0pB0126Q4yO1g015fg016KS4|Q1_Q1_Q1_Q4FQ4FQ1_f0pB0126Q1_f0pB0126Q4|Q2]Q1_Q4Ff0O1O2pB0126Q4UQ4yg016jQ4|Q4|Q4|Q1_Q1_Q1_Q4SQ4FQ4FQ4FQ2;g017PQ4TQ4xQ2]Q1_Q4xO2Q3DQ27Q2]Q1_Q27O2S4}OBO<O<f7O4S4~Q4zQ4wQ3SQ1~Q26Q3WO1S50Q4FQ3Rp,1AO1O1S51O2S52Q4{Q4|Q1_Q2jQ4FQ1~g03;YS53Q3QQ50Q2]Q1_Q50O2Q3Rp,1AO1Q51Q2]Q1_Q51O2O<S54f?O4S55Q52Q4wQ3EQ1~Q27Q4FQ2lp,1AO1O1S56O2S57Q4{Q4|Q1_Q2jQ4FQ1~Q53Q3DQ27Q4}Q2lp,1AO1Q56Q2]Q1_Q56O2S58O<S59fAO4S5:Q57g0183S5;Q4^O1S5<Q1~Q1iQ4_O2S5=g018XS5>p,3apcO1Q1~Q1ig019;p,3apcO1O2S5?Q5;Q4GO1S5@Q1~Q1iQ4HO2S5AQ5;Q4bO1S5BQ1~Q1iQ4cO2S5CQ5;Q3Rp,1AO1O1S5DQ1~Q1iQ51O2S5EQ5;Q4KO1S5FQ1~Q1iQ4LO2S5GQ5;Q4OO1S5HQ1~Q1iQ4PO2S5IQ5;Q2lp,1AO1O1S5JQ1~Q1iQ56O2S5KQ5;Q4jO1S5LQ1~Q1iQ4kO2S5MQ5;Q4fO1S5NQ1~Q1iQ4gO2S5OQ5;Q4TO1S5PQ1~Q1iQ4xO2S5Qg03<;Q32Q4>O2S5Rg03<]S5SQ10Q2NQ32Q4>O2Q11Q1_Q4?Q32O3O2Q10Q1~Q4>Q32O2Q11Q1_Q4?Q4>O3O2O2S5TQ4?Q1_g019YS5UQ20p,1AO1Q2@O2S5VQ21Q1~Q1iQ2@O2S5WQ1~Q1iQ2AO2S5XpB1000pB1000S5YQ5UQ2HQ2@flO3S5ZQ5WQ1~Q1iQ2KO2S5[pB1000S5\g01;;S5]Q27Q28O2S5^Q2NQ1iQ27O2S5_Q1~Q1iQ28O2Q2NQ1iQ29O2pB1000pB1000S5`Q1~Q1iQ27O2S5ag01<?S5bg01<[S5cQ27Q28f1O3pB0000i282HapB0128S5dQ5aQ5bQ1~Q1iQ29O2pB1000pB1128S5eQ5UQ22p,1AO1Q2@O2S5fQ1~Q1iQ22p,1AO1O2Q5WQ1~Q1iQ2CO2S5gpB1000pB1000S5hQ5UQ4xQ27f7O3S5iQ5aQ1~Q1iQ4yO2S5jpB1000S5kQ5Up,4VTOPQ2@O2S5lQ1~Q1ip,4VTOPO2Q5WQ1~Q1iQ35O2S5mpB1000pB1000S5nQ5]Q27Q2OO2S5oQ5_Q1~Q1iQ2OO2Q2NQ1iQ2PO2pB1000pB1000S5pQ5aQ5bQ5cQ27Q2Of1O3pB0000pB0128S5qQ5aQ5bQ1~Q1iQ2PO2pB1000pB1128S5rQ5UQ32Q3>O2S5sQ1~Q1iQ32O2Q1~Q1iQ3>O2Q1~Q1iQ3?O2S5tpB1000pB1000S5uQ5UQ3jQ2@O2S5vQ1~Q1iQ3jO2S5wQ5WQ1~Q1iQ2;Q3jQ2@O2S5xO2S5ypB1000pB1000S5zg01=?S5{Q3jQ2@O2S5|g01=`S5}Q11Q1_Q2@Q1iO3S5~O1S60Q11Q1_Q3jQ2Ig00_`S61Q2@g00CiS62Q3jQ2@O2S63O2Q5xO2O3pB1000S64g01>9S65Q3jQ2@Q4:Q2NQ1iQ2@O2eS66O3S67Q10Q5yQ2NQ5xQ2@O2O2S68g01?lS69g01@HS6:Q3jQ2@O2S6;eS6<Q6;Q5{Q32Q3>O2S6=Q5}Q11Q1_Q3>Q1iO3O1Q11Q1_Q32Q2IQ61Q3>Q62Q32Q3>O2O2Q3?O2O3pB1000S6>Q65Q32Q3>Q4:Q2NQ1iQ3>O2eO3S6?Q10Q5tQ2NQ3?Q3>O2O2S6@Q69Q6:Q32Q3>O2S6AeS6BQ6AQ5{p,4VTOPQ2@O2S6CQ60Q11Q1_p,4VTOPQ2IQ61Q2@Q62p,4VTOPQ2@O2S6DO2Q35O2O3pB1000S6EQ65p,4VTOPQ2@Q66O3S6FQ10Q5mQ2NQ35Q2@O2O2S6GQ69Q6:p,4VTOPQ2@O2S6HeS6IQ6HQ5{Q4xQ27O2S6JQ5}Q11Q1_Q27Q1iO3O1Q11Q1_Q4xQ2IQ61Q27Q62Q4xQ27O2O2Q4yO2O3pB1000S6KQ65Q4xQ27Q4:Q5_eO3S6LQ10Q5jQ2NQ4yQ27O2O2S6MQ69Q6:Q4xQ27O2S6NeS6OQ6NQ5{Q22p,1AO1Q2@O2S6PQ60Q11Q1_Q22p,1AO1Q2IQ61Q2@Q62Q22p,1AO1Q2@O2S6QO2Q2CO2O3pB1000S6RQ65Q22p,1AO1Q2@Q66O3S6SQ10Q5gQ2NQ2CQ2@O2O2S6TQ69Q6:Q22p,1AO1Q2@O2S6UeS6VQ6UQ5{Q2HQ2@O2S6WQ60Q11Q1_Q2HQ2IQ61Q2@Q62Q2HQ2@O2S6XO2S6YQ2KO2O3pB1000S6ZQ65Q2HQ2@Q66O3S6[Q10Q5[Q2NQ2KQ2@O2O2S6\Q69Q6:Q2HQ2@O2S6]eS6^Q6]Q5{Q20p,1AO1Q2@O2S6_Q60Q11Q1_Q20p,1AO1Q2IQ61Q2@Q62Q20p,1AO1Q2@O2O2Q2AO2O3pB1000S6`Q65Q20p,1AO1Q2@Q66O3S6aQ10Q5XQ2NQ2AQ2@O2O2S6bQ69Q6:Q20p,1AO1Q2@O2S6ceS6dQ6cp-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cg01AeS6eg01N`S6fg01OLS6gQ1_g01R\S6hQ1_g01SES6iQ1_g01SfS6jQ16O1O2S6kg01P5S6lQ1_Q3OO2O3Q6gQ1_Q6lQ1_Q3MO2S6mQ6gQ1_Q6lQ1_Q3LO2S6nQ6hQ1_Q6kQ6lQ1_Q3HO2S6oO3S6pO3O3O3Q6fQ6gQ1_Q6lQ1_Q3PO2Q6gQ1_Q6hQ1_Q6kQ6mO3S6qQ6gQ1_Q6lQ1_Q3IO2S6rQ6lQ1_Q3BQ3CO1O2S6sO3O3O3g01P^S6tQ6gQ1_Q6sQ6lQ1_Q3CO2S6uO3S6vg01TDS6wO2S6xO2O2Q1TQ6eO1O3S6yQ1DQ6eO1g01U0S6zQ1_Q6zQ1_Q6zQ1_g01UNS6{Q1_f2O2S6|f<Q6zQ1_Q6zQ1_g01BQS6}Q1_O1f7Q6{Q1_f9O2S6~O4f<Q6}Q1_O1O4O4f<Q6zQ1_Q6zQ1_Q6{Q1_f5O2S70f<Q6}Q1_O1O4f<Q6}Q1_O1O4O4f1Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f3Q6zQ1_Q6}Q1_O1f<Q6{Q1_f<O2O4O4f<Q6zQ1_Q6zQ1_Q6}Q1_O1f8Q6{Q1_f:O2S71O4f<Q6}Q1_O1O4O4f<Q6zQ1_Q6zQ1_Q6{Q1_f6O2S72f4Q6}Q1_O1O4S73f<Q6zQ1_Q6zQ1_Q6}Q1_O1f<Q6{Q1_f;O2S74O4f<Q6}Q1_O1O4O4O4O4S75g01BoS76Q1_O1g01UlS77g01D1S78Q1_O1g01D\S79g01E;S7:Q7:g01E[S7;Q77Q78Q1_O1Q79Q7:Q7:Q7;g01WUQ78Q1_O1Q79Q7:Q7:Q7;g01F;S7<Q78Q1_O1Q79Q7:Q7:Q7;g01F_S7=Q1_g01GJS7>Q1_Q2@O2S7?g01X9S7@Q7>Q1_Q1iO2S7AO4g01HTS7BO7O6S7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_g01VPS7DQ1_Q2|Q17O1S7EO2S7FQ7@g01YCS7GQ1_g01X`S7HQ1_Q7?Q7DQ1_Q2|Q15Q15Q2}O1S7IO1S7JO1O2O3Q7DQ1_Q41O2S7KO3O4Q7BO7O8S7LQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q15Q7EO1O2S7MQ7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q2|Q2|Q2|Q3fO1S7NO1S7OO1O2O3S7PQ7DQ1_Q3WO2S7QO3O4Q7BO7O8S7RQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;g01CMS7SQ78Q1_O1Q79Q7:Q7:Q7;g01YfS7TQ78Q1_O1Q79Q7:Q7:Q7;f>O6Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q2|Q3VO1S7UO2S7Vg01I4S7WQ7DQ1_Q15Q15Q7NO1S7XO1O2S7YO4Q7BO7O7S7ZQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7TQ78Q1_O1Q79Q7:Q7:Q7;f?O6Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q16O2S7[Q7WQ7?O4Q7BO7S7\O7S7]Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_g03=7S7^Q1_Q7MQ7>Q1_Q3iO2S7_O3S7`Q7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q2|Q7XO1O2O3S7aQ7[O3S7bO4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7Ag01GmS7cQ7`O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7?O4Q7BO7S7dQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7[O4Q7BO7S7eO8S7fO8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7VQ7@Q7AO4Q7BO7S7gQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7>Q1_Q26Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2|Q2|Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q2|Q15Q15Q15Q2|Q15Q7UO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7hO2S7iQ7cQ7DQ1_Q2|Q7EO1O2S7jO4Q7BO7S7kQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7QQ7@Q7AO4Q7BO7S7lQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7^Q1_Q7iQ7>Q1_Q30O2O3S7mQ7cQ7MO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7KQ7@Q7AO4Q7BO7S7nQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7DQ1_Q18O2S7oO4Q7BO7S7pQ7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7oQ7cQ7FO4Q7BO7O7S7qQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q7AO4Q7BO7O8O8S7rO8O8O8O8S7sO8O8O8O8O8O8g01J>Q78Q1_O1Q7;O2S7tg01J`f0f2Q2]Q2bg01L2S7uO2S7vQ11Q2bg01LRf0f2O2Q7uO3dg01M>Q1_Q1if1O3O4S7wi294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<i2=4__x2pB012=i2>4__x3pB012>i2?4__x4pB012?i2@4__x5pB012@i2A4__x6pB012Ai2B4__x7pB012Bi2C4__x8pB012Ci2D4__x9pB012Di2E5__x10pB012Ei2F5__x11pB012Fi2G5__x12pB012Gi2H4__p1pB012Hi2I4__p2pB012Ip-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q5~g01ZJS7xpB1000S7yQ11Q1_f3Q2IQ61Q2@f<O2S7zf4O2O3pB1000S7{Q7yQ11Q1_f6Q2IQ7zf8O2O3pB1000S7|Q10f>Q2Nf9f:O2O2S7}Q10f@Q2Nf3Q2@O2S7~O2S80Q7yQ11Q1_Q2Uf9Q3iO2S81Q2IQ61Q2@f>O2f5O2S82O3pB1000Q1~Q1iQ81O2Q5WQ1~Q1if7O2S83pB1000S84pB1000Q11Q1_f=Q1iO3S85Q1~Q7hf<O2Q11Q1_f>Q1iO3Q1~Q2UQ7hQ30O2S86f=O2Q85Q10Q1~Q1if<O2Q1~f<f=O2O2Q11Q1_f<Q1iO3pB1000pB1000pB1000pB1000pB1000pB1000S87pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112HpB112If0Q5yQ5tQ6QQ6DQ63Q3>Q3?Q35Q32p,4VTOPQ2CQ22p,1AO1Q20p,1AO1Q5xf9f?fAfDfEfFftfvf}p+01@p+01Vp+01_OJi2J7__arithpB212JQ11Q1_Q5xQ1iO3S88ei2K3H21pB212Ki2L3H20pB212Li2M3H19pB212Mi2N3H18pB212Ni2O3H17pB212Oi2P3H16pB212Pi2Q3H15pB212Qi2R3H13pB212Ri2S3H12pB212Si2T3H11pB212Ti2U3H10pB212Ui2V2H9pB212Vi2W2H8pB212Wi2X2H7pB212Xi2Y2H6pB212Yi2Z2H5pB212Zi2[2H4pB212[i2\2H3pB212\i2]2H2pB212]i2^2H1pB212^i2_2H0pB212_i2`7__sat15pB212`i2a7__sat16pB212ai2b7__sat17pB212bi2c7__sat18pB212ci2d7__sat19pB212di2e7__sat20pB212ei2f7__sat21pB212fi2g7__sat22pB212gi2h7__sat23pB212hi2i7__sat24pB212ii2j7__sat25pB212ji2k3z14pB212ki2l3H14pB212li2m5cstr9pB212mi2n5cstr8pB212ni2o5cstr7pB212oi2p5cstr6pB212pi2q5cstr5pB212qi2r5cstr4pB212ri2s5cstr3pB212si2t5cstr2pB212ti2u5cstr1pB212ui2v5cstr0pB212vi2w4cstrpB212wi2x3RX0pB212xpB212xi2y6heq_G0pB212yi2z6heq_RZpB212zi2{7heq_usppB212{i2|8heq_utoppB212|i2}8heq_argcpB212}i2~8heq_envcpB212~i306heq_L0pB2130i316heq_L1pB2131i325heq_GpB2132i339heq_CHEADpB2133i348heq_LSTRpB2134i355heq_WpB2135i368heq_STR0pB2136i378heq_VTOPpB2137Q88eQ2GQ1<Q3kO2S89g00haS8:Q3jQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q6oQ6gQ1_Q6lQ1_Q3FO2S8;Q6uO3S8<O3Q6wO2Q1TQ6eO1O3S8=Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6|f3Q6}Q1_O1O4f3Q6zQ1_Q6zQ1_Q6{Q1_f3O2S8>f3Q6}Q1_O1O4f3Q6}Q1_O1O4O4f1Q6}Q1_O1O4S8?Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7MQ7cQ7^Q1_Q7>Q1_Q26Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q3mO1S8@O1O1O1O1O1O1O1O1S8AO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8BO2Q7HQ1_Q7HQ1_Q7>Q1_Q26Q2<O1S8CO2Q7>Q1_Q26Q2>O1S8DO2S8EO3Q8EO3O3O4Q7BO7S8FQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7iQ7cQ7MO4Q7BO7S8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ7MO4Q7BO7S8HQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7mQ7cQ7[O4Q7BO7S8IQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7pQ7TQ78Q1_O1Q79Q7:Q7:Q7;f5O6O7S8JQ1AQ7:O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7^Q1_Q7[Q7_O3S8KO4Q7BO7Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8KQ7Wg01I[S8LQ1_Q7>Q1_Q27O2S8MQ1<O3S8NO4Q7BO7O7O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012HS8Op-0Q1_Q1_Q1_Q1~f2Q2UQ8BQ61Q61Q8CQ8DO2Q8DO2O2S8PO2S8QQ1~Q7hf3O2S8RQ1~f2f4O2S8SQ1~Q86f3O2S8TQ10Q1~Q1if5O2f7O2S8UQ10Q1~Q1iQ2Uf5Q3iO2S8VO2Q2NQ8VQ2PO2O2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112HS8Wf0Q23Q32Q20p,1AO1p,4VTOPfqfrfzf{p+01[O9S8XpB212JQ10Q5wQ2NQ3jQ2PO2O2S8YepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q8YeO2S8ZO6Q3|eQ3[Q3}Q48Q2]Q1_Q1iO2S8[Q3[Q3~Q47Q2_Q1_Q3jQ1_Q1~Q22p,1AO1f0O2pB0125S8\Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6fQ6gQ1_Q6lQ1_Q3KO2S8]Q6gQ1_Q6hQ1_Q6kQ6lQ1_Q3JO2S8^O3S8_Q6gQ1_Q6pQ8<O3O3O3Q6fQ6gQ1_Q8]Q6gQ1_Q6rQ6oO3S8`O3Q6tQ6gQ1_g01QJS8aQ1_g01R3S8bQ1_Q2@O2S8cQ6sO3Q6gQ1_Q8aQ1_Q8cQ6uO3S8dQ6gQ1_Q6qQ6gQ1_Q6pQ6lQ1_Q3GO2S8eO3O3O3O3Q6wO2O2O2Q1TQ6eO1O3S8fQ1DQ6eO1Q6zQ1_Q6zQ1_Q6}Q1_O1f2Q6zQ1_Q6zQ1_Q70f8Q6}Q1_O1O4f8Q6}Q1_O1O4O4f1Q6zQ1_Q6zQ1_Q8>f8Q6zQ1_Q6zQ1_Q6}Q1_O1f8Q6{Q1_f7O2S8gO4f8Q6}Q1_O1O4S8hO4f8Q6zQ1_Q73f8Q6zQ1_Q6zQ1_Q6}Q1_O1f8Q6{Q1_f8O2S8iO4S8jf8Q6}Q1_O1O4O4O4O4S8kQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q7GQ1_Q7PQ7KO3O4Q7BO7O8S8lQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q15Q16O1O2S8mQ7@Q7GQ1_Q7aQ7jO3S8nO4Q7BO7O8S8oQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7jQ7@Q7AO4Q7BO7S8pQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7mQ7cQ8mO4Q7BO7S8qQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7nQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ8LQ1_Q8MQ14Q1:O1O3S8rO4Q7BO7S8sQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7FO4Q7BO7S8tQ7TQ78Q1_O1Q79Q7:Q7:Q7;f:O6S8uO7S8vQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ7^Q1_Q8mQ7_O3S8wO4Q7BO7O8S8xO8O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012Hp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f1Q2IQ61Q2@f8O2S8yf4O2S8zO3pB1000S8{Q7yQ11Q1_f3Q2IQ8yf7O2O3pB1000S8|Q1~Q7hf6O2S8}Q11Q1_f8Q1iO3S8~Q1~Q86f5O2S90Q8~Q1~f6Q29O2S91Q10Q1~Q1if9O2S92f?O2S93Q1~f8Q81O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Hf0Q23Q6QQ6DQ35Q32Q2CQ20p,1AO1p,4VTOPQ22p,1AO1f9f?frfyf{p+01Rp+01Wp+01[OAS94pB212JQ1~Q22p,1AO1Q3jO2S95epB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q95eQ89Q8ZO6Q3~eQ3[Q40Q46Q2_Q1_Q3jQ1_Q1~Q2sf0O2pB0125S96Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q6{Q1_f1O2S97Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8IQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7>Q1_Q26Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q2|Q3lO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S98O2S99Q7?O3S9:Q7cQ8KO4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q1~Q86f0O2S9;Q1~Q2IQ98Q2@O2S9<Q2Uf1Q3iO2S9=O2pB1000pB112<f0p,4VTOPf{O2S9>pB212JQ1~Q9<Q3jO2epB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1~Q2sQ3jO2eQ89Q8ZO6Q40eQ2_Q1_Q3jQ1_Q1~Q2If0Q2GQ1<Q3oO2S9?O2Q45O2pB0125Q2_Q1_Q3nQ1_Q1~Q2IQ3jf0O2Q45O2pB0125Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5]Q27Q44O2S9@Q5_Q1~Q1iQ44O2Q2NQ1iQ45O2pB1000pB1000S9AQ5aQ5bQ5cQ27Q44f1O3pB0000pB0128S9BQ5aQ5bQ1~Q1iQ45O2pB1000pB1128S9CQ5^Q5`Q5dQ5eQ5fQ5hQ5UQ4xQ27f9O3S9DQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6fQ6gQ1_Q6rQ8<O3Q6tQ6gQ1_Q8dQ6gQ1_Q8_Q6gQ1_Q6rQ6gQ1_Q6hQ1_Q6kQ8eO3S9EQ8;O3O3O3O3Q6wO2O2Q1TQ6eO1O3S9FQ1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6|f5Q6}Q1_O1O4f5Q6zQ1_Q6zQ1_Q8>f5Q6}Q1_O1O4f5Q6}Q1_O1O4O4f1Q6zQ1_Q6zQ1_Q6}Q1_O1f5Q6zQ1_Q6zQ1_Q6}Q1_O1f5Q70O4f5Q6}Q1_O1O4O4f5Q6zQ1_Q6zQ1_Q6{Q1_f4O2S9Gf5Q6}Q1_O1O4f5Q6}Q1_O1O4O4O4S9HQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q8nO4Q7BO7O8S9IQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8FQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8pQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8HQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7pQ7TQ78Q1_O1Q79Q7:Q7:Q7;f7O6S9JO7S9KQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q8KQ7>Q1_Q3nO2S9LO3S9MQ7cQ8LQ1_Q8MQ14Q43O1O3S9NO4Q7BO7O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012Hp-0Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f1Q2IQ61Q2@f5O2f4O2O3pB1000S9OQ1~f3Q8PO2S9PQ1~Q7hf4O2S9QQ11Q1_f6Q1iO3S9RQ1~f4f6O2S9SQ10Q1~Q1if6O2S9Tf:O2S9UQ1~Q2IQ2Uf6Q3iO2Q3nO2S9VQ45O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112Hf0Q23Q6DQ35Q32Q20p,1AO1p,4VTOPf?fsftf{f|p+01]O<S9WpB212JQ1~Q3qQ45O2S9XepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212ji387__sat26pB2138pB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9XeQ9?Q8:Q3nQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1TQ6eO1Q1DQ6eO1Q6}Q1_O1Q76Q1_O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ9LO4Q7BO7Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q9LQ7WQ8NO4Q7BO7O7Q7tQ7wpB2129pB212:pB212;Q10Q1~Q1iQ3nO2Q2NQ3nQ2PO2O2S9Yf0pB212JQ9YepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9YeO2O6Q89Q8ZO6Q46eO4O4O4O4O4Q3xQ1KQ2hp,1AO1Q3uQ1UQ3[Q2NQ1iQ2GQ1<Q3yQ1=Q1=Q3uO3O2S9ZO2Q10Q11Q1_Q2;Q2GQ1<Q2uQ1=Q1=Q3uO3O2S9[Q2@O2Q1iO3S9\Q10Q11Q1_Q2;Q9ZQ2@O2Q1iO3S9]Q10Q1~Q22p,1AO1Q9[O2S9^Q10Q1~Q2sQ9[O2S9_Q1~Q2IQ9[Q9ZO2Q45O2S9`O2S9aO2S9bO2S9cO2Q4:Q3[Q9\Q9cQ2_Q1_Q3qQ4<Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ5UQ3qQ2@O2Q1~Q1iQ3qO2S9dQ5WQ1~Q1iQ2;Q3qQ2@O2S9eO2S9fpB1000pB1000Q5{Q3qQ2@O2Q60Q11Q1_Q3qQ2IQ61Q2@Q62Q3qQ2@O2S9gO2Q9eO2O3pB1000Q65Q3qQ2@Q66O3Q10Q9fQ2NQ9eQ2@O2O2Q69Q6:Q3qQ2@O2S9heQ9hQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q6yQ1DQ6eO1Q75Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7LQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7RQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7ZQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7]Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7`Q9LO3S9iQ7@Q7bO4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ9iO4Q7BO7Q1AQ7:O1Q7fO8Q1AQ7:O1Q7sO8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012HpB012Ip-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7{Q7|Q7}Q80Q7yQ11Q1_Q2IQ81Q3nO2S9jQ82O3pB1000Q1~Q1iQ9jO2Q84pB1000Q87pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112HpB112If0Q9fQ5tQ6QQ6DQ9gQ3>Q3?Q35Q32p,4VTOPQ2CQ22p,1AO1Q20p,1AO1Q9ef9f?fAfDfEfFftfvf}p+01@p+01Vp+01_OJpB212JQ11Q1_Q9eQ1iO3S9kepB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9keQ2GQ1<Q3rO2S9lQ8:Q3qQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q8=Q1DQ6eO1Q8?Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8FQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8HQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8IQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8JQ1AQ7:O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ9MO4Q7BO7Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q9MQ7WQ8NO4Q7BO7O7O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012HS9mp-0Q1_Q1_Q1_Q8QQ8RQ8SQ8TQ8UQ10Q1~Q1iQ2IQ8VQ3nO2S9nO2Q2NQ9nQ2PO2O2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112HS9oQ8XpB212JQ10Q9dQ2NQ3qQ2PO2O2S9pepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9peO2S9qO6Q9\eQ3[Q9]Q9bQ8[Q3[Q9^Q9aQ2_Q1_Q3qQ8\Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q8fQ1DQ6eO1Q8kQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8lQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8oQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8pQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8qQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7nQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8sQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8vQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ7GQ1_Q8wQ9LO3O4Q7BO7O8S9rO8O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012Hp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q8{Q8|Q8}Q8~Q90Q8~Q91Q93Q1~f8Q9jO2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112HQ94pB212JQ1~Q22p,1AO1Q3qO2S9sepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9seQ9lQ9qO6Q9^eQ3[Q9_Q9`Q2_Q1_Q3qQ96Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8IQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q9:Q7cQ9MO4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q9;Q1~Q9<Q2IQ9=Q3nO2O2pB1000pB112<Q9>pB212JQ1~Q9<Q3qO2epB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1~Q2sQ3qO2eQ9lQ9qO6Q9_eQ2_Q1_Q3qQ1_Q1~Q2If0Q2GQ1<Q3tO2S9tO2Q45O2pB0125Q2_Q1_Q3sQ1_Q1~Q2IQ3qf0O2Q45O2pB0125Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q9@Q9AQ9BQ9CQ5^Q5`Q5dQ5eQ5fQ5hQ9DQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q9FQ1DQ6eO1Q9HQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q9IQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8FQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8GQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8pQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8HQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q9KQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q9MQ7>Q1_Q3sO2S9uO3Q7cQ9NO4Q7BO7O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012Hp-0Q1_Q1_Q1_Q1_Q1_Q9OQ9PQ9QQ9RQ9SQ9UQ1~Q2IQ9VQ3sO2Q45O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112HQ9WpB212JQ1~Q2IQ3qQ3sO2Q45O2S9vepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB2138pB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9veQ9tQ8:Q3sQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1TQ6eO1Q1DQ6eO1Q6}Q1_O1Q76Q1_O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ9uO4Q7BO7Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q9uQ7WQ8NO4Q7BO7O7Q7tQ7wpB2129pB212:pB212;Q10Q1~Q1iQ3sO2Q2NQ3sQ2PO2O2S9wf0pB212JQ9wepB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9weO2O6Q9lQ9qO6Q9`eO4O4O4O4O4g03=ZS9xQ1KQ2hp,1AO1O2O6O6p,4RESXg03>;S9yO6Q3[Q3^Q3ag03?ZQ2jQ3]Q3DO2S9zQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4ug03A:Q3^Q1~Q4FQ3]O1S9{Q56O2S9|Q4{Q4|Q1_Q2jQ4FQ1~Q53Q3]Q9{Q2]Q1_Q9{O2S9}Q2lp,1AO1Q56Q58O<Q4~Q4zQ4wQ9zQ1~Q9{Q27O2S9~Q4{Q4|Q1_Q2jQ4FQ1~Q53Q3]Q9{Q9}Q3DQ27Q4}O<f>O4Q9~Q4wQ3SQ52Q54fAO4Q52Q4wQ3EQ57Q59fCO4Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5;Q3]O1Q1~Q1iQ9{O2Q5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@foO3Q5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q6rQ6gQ1_Q6oQ6uO3O3Q6wO2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f8Q72O4f8Q70O4f2Q6zQ1_Q6zQ1_Q6}Q1_O1f4Q8jO4f8Q8hO4O4f1Q6zQ1_Q6zQ1_Q8>f8Q6}Q1_O1O4f8Q6}Q1_O1O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q3VO2S:0Q7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q15Q2|Q7IO1O1O2O3Q7DQ1_Q3gO2S:1O3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q8uQ7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q3hO2S:2Q7WQ7DQ1_Q15Q7OO1O2S:3O4Q7BO7O7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8MQ7cQ8mO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ8MO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:2Q7@Q7AO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:1Q7@Q7AO4Q7BO7S:4Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q8tQ7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7FQ7cQ:0O4Q7BO7O7S:5Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ8mO4Q7BO7S:6O8O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012Hp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f4Q2IQ8yf5O2O3pB1000Q10f9Q2Nf6f7O2O2Q1~Q27f3O2Q1~f3Q27O2Q11Q1_f9Q1iO3S:7Q:7Q10Q1~Q1if8O2S:8Q1~f8f9O2O2S:9Q1~f7f8O2S::pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Hf0Q5tQ6QQ3>Q3?Q2CQ22p,1AO1Q20p,1AO1Q56Q9{f9fAf[f]fsp+01Up+01^O@pB212JQ9|epB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212li396cstr10pB2139pB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212^pB212yO4pB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137pB212_Q3[Q3_Q3`Q2_Q1_Q3iQ1_Q1~f0Q2op,1AO1O2pB0125Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5ZQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7>Q1_Q3XO2S:;Q7cQ7[O4Q7BO7Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7_Q7cQ7[O4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q1~Q3Xf0O2Q1~Q3if1O2pB1000pB112<f0Q2op,1AO1fjO2pB212JQ1~Q3iQ2op,1AO1O2epB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q2np,4RESXO1g03AeS:<O6Q2_Q1LQ3wQ1LQ2xpB0124Q3xQ1KQ2wQ3pQ3vQ2_Q1_Q3jQ1_Q1~Q2tf0O2pB0125S:=Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5Qg03CEQ9<Q98O2S:>Q5SQ10Q2NQ9<Q98O2S:?Q11Q1_Q2qQ9<Q98O2S:@Q98O3O2Q10Q1~Q98Q9<O2S:AQ11Q1_Q:@Q9<O3O2O2S:BQ:@Q1_Q5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fnO3S:CQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ9DQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0p-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6fQ6gQ1_Q6hQ1_Q6kQ6rO3Q6gQ1_Q6oQ6gQ1_Q6hQ1_Q6kQ8;O3S:DQ6uO3O3O3Q6fQ6gQ1_Q8^Q6gQ1_Q8eQ8;O3O3Q6xO2O2Q1TQ6eO1O3S:EQ1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f6Q6zQ1_Q70f6Q6}Q1_O1O4O4S:Ff2Q6zQ1_Q6}Q1_O1f6Q6zQ1_Q6zQ1_Q6}Q1_O1f6Q72O4f6Q6}Q1_O1O4O4O4f1Q6zQ1_Q6zQ1_Q8>f6Q6}Q1_O1O4f6Q6zQ1_Q6zQ1_Q9Gf6Q6}Q1_O1O4f6Q6}Q1_O1O4S:GO4O4S:HQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8mQ7@Q7GQ1_Q7HQ1_Q7?Q:3O3S:IQ7QO3O4Q7BO7O8S:JQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;g03CgQ78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q9:Q7WQ99O4Q7BO7Q7TQ78Q1_O1Q79Q7:Q7:Q7;f8O6S:KO7Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7TQ78Q1_O1Q79Q7:Q7:Q7;f9O6Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q9:O4Q7BO7O7O7S:LQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7kQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7lQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8qQ1AQ7:O1Q8xO8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012HpB012Ii3:4__p3pB013:p-0p-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f2Q2IQ61Q2@f6O2S:Mf5O2O3pB1000S:NQ5SQ10Q:?f7O2Q10f8Q11Q1_f1Q9<O3O2O2S:OQ1~Q7hf5O2S:PQ11Q1_f7Q1iO3S:QQ90Q10Q83f=O2S:RQ1~f6Q2Uf7Q3iO2S:SO2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112HpB112IpB113:f0Q23Q:AQ11Q1_fOQ98O3Q6DQ35Q32Q20p,1AO1p,4VTOPfOf?fPftf{f}p+01]O?S:TpB212JQ1~fNQ3jO2epB212MpB212NpB212OpB212PpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212ji3;3z15pB213;pB212QpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1~Q2tQ3jO2eQ89Q8ZO6Q1~Q2tQ3{O2eQ3xQ1KQ2wQ3uQ1UQ2_Q1_Q3qQ:=Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ55Q52Q5:Q57Q5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ:>Q:BQ:@Q1_Q5RQ5TQ4?Q1_Q5VQ5YQ:CQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ9DQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0p-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q:EQ1DQ6eO1Q:HQ76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q:JQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q:LQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7kQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7lQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8qQ1AQ7:O1Q9rO8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012HpB012IpB013:p-0p-0p-0Q1_Q1_Q1_Q1_Q1_Q1_Q:NQ:OQ:PQ:QQ90Q:RQ1~f6Q2IQ:SQ3nO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112HpB112IpB113:Q:TpB212JQ1~fNQ3qO2epB212MpB212NpB212OpB212PpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB213;pB212QpB212kpB212lpB212mpB212npB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1~Q2tQ3qO2eQ9lQ9qO6Q1~Q2tQ9[O2eQ9xQ1KQ2wO2O6O6p,4RESXQ9yO6O4O4O4O4O4i3<1HpB213<i3=3RX2pB013=i3>3RX1pB013>f1f0O2n2001000010121000000pB213<i3?2Y3pB013?i3@2Y2pB013@i3A2Y1pB013Af1f0O2n2001000010121000000pB013<f1f0O2n2001000010121000000pB213<i3B2T3pB013Bi3C2T2pB013Ci3D2T1pB013Df1f0O2n2001000010121000000pB013<f1f0O2n2001000010121000000pB213<Q1NfmO6Q2eQ1LQ1LQ10Q11Q1LQ1NQ2fO3Q10Q2iQ10Q2mQ10Q2pQ2gQ1KQ1KQ1~Q2qQ2sg03DKS:Up,3cs0O1O2Q2vO2pB0121f0O3O2O2O2O2pB0122O2eQ2_Q1_p,3limQ1_Q1~Q1wf0O2pB0125p,4HlimQ1`fYO6Q1~Q1wQ1`O2eQ2_Q1LQ1UQ1Lg03EfS:VQ1zQ1Tg03GLS:WO1f0O3pB0123Q2]Q1LQ1UO2Q1SfiO6Q:VQ1zg03HhS:Xp,3cs0O1Q1SO3eQ2_Q1LQ1QQ1LQ2gQ:Wg03JDS:YQ1zQ2rQ1OQ1Kf0Q1SO3S:ZO3Q1TQ:WO1O3pB0123Q2_Q1LQ1UQ1LQ2gQ:WQ:YQ1zQ2rQ1OQ1KQ1Qf0O3S:[O3Q1TQ:WO1O3pB0123Q9xQ:WQ:YQ1zQ2rQ1OQ1KQ1QQ1UO3S:\O3O2Q1SfiO6Q1NfmO6Q2gQ:WQ:YQ1zQ:Up,3cs0O1Q1OQ1KQ1NQ1SO3S:]O3Q:Xp,3cs0O1O3eQ2_Q1LQ1UQ1Lg03KgS:^f0O1pB0123g03MIQ1SfiO6Q:^Q1SO1eQ2_Q1LQ1UQ1LQ10g03NkS:_f0O1Q10Q:_Q1WO1Q10Q:_Q1YQ1@O1O1g03PJQ1MQ1@O1O1S:`O2S:aO2O2pB0123Q2_Q1LQ1UQ1LQ10Q:_Q1UO1S:bQ10Q:_f0O1Q:aO2O2pB0123Q2_Q1LQ1UQ1LQ10Q:bQ10Q:bQ10Q:_f0O1Q:`O2O2O2pB0123Q3[Q:bQ10Q:bQ10Q:bQ:`O2S:cO2Q1Kg03QgS:dQ1Kf0Q1UO3Q7xg03R>f2O1f0n010000000pB013<i3E1qpB013EQ:beS:eQ3[Q:bQ:cQ:eQ3[Q:bQ:`Q:eg03S\Q1Pp,4segsO1p,4brk0p,5mbasep,2spp,3limg03UDS:fp,3HspO7O4O4O4Q1YQ1@O1faO6Q1WfeO6Q1SfiO6g03V_S:gQ1@O1eQ:gQ1@O1eQ2_Q1LQ1UQ1LQ2gQ1KQ1KQ10Q2NQ1iQ2GQ1<Q3yQ1=Q1=f0O3O2S:hO2S:iQ10Q11Q1_Q2;Q2vQ2@O2Q1iO3S:jQ10Q11Q1_Q2;Q:hQ2@O2Q1iO3S:kQ10Q2NQ1iQ2vO2Q10Q5SQ1~Q2IQ2vQ:hO2S:lQ20p,1AO1O2Q1~Q22p,1AO1Q2vO2S:mO2Q1~Q:lg03XDQ1MQ1@O1O1S:nO2S:oO2O2O2O2O2pB0121S:pf0O3pB0123Q9xQ1KQ:pO2Q1SfiO6Q2gQ1KQ:pQ1SO3eQ2_Q1LQ1UQ1LQ2gQ1KQ1KQ10Q:mQ:oO2pB0121S:qf0O3pB0123Q9xQ1KQ:qO2Q1YQ1@O1faO6Q2gQ1KQ:qQ1YQ1@O1O3eQ2_Q1LQ1UQ1LQ1_Q11Q2bg03Y<S:rf0Q1WO2Q7uO3S:sQ11Q2bQ:rf1f2O2Q7uO3pB1000pB1125pB0123Q2_Q1LQ1UQ1LQ1_Q11Q2bQ:rf0f1O2Q7uO3Q11Q2bQ:rf1Q1UO2Q7uO3pB1000pB1125pB0123Q1_Q11Q2bQ:rf0Q1UO2Q7uO3f0i3F2HzpB013FpB0125Q1WfeO6Q1SfiO6Q1_Q:sQ11Q2bQ:rf1Q1SO2Q7uO3pB1000pB1125eQ2_Q1LQ1UQ1LQ2gQ:WQ:WQ5SQ11g03Z^S:tg03\;S:uf0O1g03]XO3Q11Q:tQ:uf0O1g03_5O3O2S:vQ:dQ1Kg03`RQ1zf1O2S:wf2O3pB1000i3G1mpB013GQ1TQ:WO1O3pB0123Q9xQ:WQ:WQ:vQ:dQ1KQ:wQ1UO3pB1000pB013GO2Q1WfeO6Q2gQ:WQ:WQ:vQ:dQ1KQ:wQ1WO3pB1000pB013GQ:Xp,3cs0O1O3eQ2_Q1LQ1UQ1LQ2gQ:WQ:WQ11Q:tQ:uf0O1g03b6O3S:xQ1=Q10Q1~Q2GQ1<g00WkS:yQ1zg03cSf2O1O2O2S:zQ2GQ1<f0O2S:{O2Q2NQ:{Q2IQ:zQ2GQ1<Q:yQ1zg03e0f2O1O2O2O2O2O2S:|Q10Q11Q2bQ:rQ2GQ1<f1O2S:}f4O2Q2cO3Q11Q2bg03fLS:~g03gIS;0f1O1Q1YQ1@O1O2Q7uO3S;1O2pB1000i3H1apB113HpB1000pB013GQ1TQ:WO1O3pB0123Q2_Q1LQ1UQ1LQ2gQ:WQ:WQ:xQ1=Q:|Q10Q11Q2bQ:rQ:}Q1UO2S;2Q2cO3S;3Q11Q2bQ:~Q;0f1O1f4O2Q7uO3O2pB1000pB113HpB1000pB013GQ1TQ:WO1O3pB0123Q9xQ:WQ:WQ:xQ1=Q:|Q10Q;3Q11Q2bQ:~Q;0f1O1Q1UO2Q7uO3O2pB1000pB113HpB1000pB013GO2Q1YQ1@O1faO6Q1WfeO6Q2gQ:WQ:WQ:xQ1=Q:|Q10Q11Q2bQ:rQ:}Q1WO2Q2cO3Q;1O2pB1000pB113HpB1000pB013GQ:Xp,3cs0O1O3eQ2_Q1LQ1QQ1LQ1~Q2nQ:ZO1Q2IQ2VQ2op,1AO1O2S;4O2pB0123Q2_Q1LQ1UQ1LQ1~Q2nQ:[O1Q;4O2pB0123Q2_Q1LQ1QQ1LQ1~Q2nf0O1Q;4O2pB0123Q2_Q1_Q2IQ2nQ1Pp,4segsO1O1S;5Q2np,4RESXO1O2Q1_Q1~f0Q;4O2pB0125Q2_Q1_Q2VQ1_Q1~Q2If0Q2np,4RESXO1O2Q;4O2pB0125Q2_Q1_Q3iQ1_Q1~Q2IQ2Vf0O2Q;4O2pB0125Q3TQ3YQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fQO3S;6Q5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1_Q1_Q1TQ6eO1Q1DQ6eO1Q6zQ1_Q6|f1Q8>O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:;Q7cQ7DQ1_Q2|Q16O1O2S;7O4Q7BO7Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7^Q1_Q7[Q8mO3S;8Q7_O3Q7cQ7GQ1_Q;8Q;7O3O4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>Q1_Q1_Q1_Q1~Q3Xf2O2Q1~Q2IQ2Uf1f2O2S;9Q3iO2Q2IQ;9f3O2O2pB1000pB112<pB112=pB112>f0Q2op,1AO1Q20p,1AO1Q22p,1AO1f^O4pB212JQ1~Q2IQ2VQ3iO2Q;4O2epB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137pB213<Q2np,4RESXO1Q:<O6Q;5g03hAp,4segsp,1Ap,2php,3IMGO4O6Q2nQ1QO1g03i\Q1Pp,4segsO1p,4RESXO2O6Q:\g03kAQ1KQ1QO2S;:O6Q1SfiO6Q1NfmO6Q1~Q2nQ:]O1g03k_p,3cs0O1O2eQ2_Q1LQ1QQ1LQ2eQ1_Q1_Q10Q1~Q2rf0O2S;;Q10Q4;Q10Q1~f0Q2GQ1<Q1fO2O2S;<g03m<S;=Q1OQ1Kf1Q1SO3g03n`S;>f0O3O2O2O2i3I1YpB013IO2pB0123Q2_Q1LQ1UQ1LQ2eQ1_Q1_Q10Q;;Q10Q4;Q10Q;<Q;=Q1OQ1KQ1Qf1O3Q;>f0O3O2O2O2pB013IO2pB0123Q2_Q1=p,5mbaseQ1=Q2eQ1_Q1_Q10Q;;Q10Q4;Q10Q1~f0Q:}O2Q;=Q:\Q;>f0O3S;?O2O2O2pB013IO2i3J1bpB013JQ2zQ37Q10Q34Q36Q2eQ1_Q1_Q10Q;;Q10Q4;Q10Q1~f0Q32O2Q;?O2O2O2pB013IS;@O2S;Af0Q34Q10Q31Q33Q36Q;ApB1000f0Q31Q33Q36Q3:Q3AQ10Q3=Q3@Q;Af0Q3=Q10Q3;Q3<Q3@Q;ApB1000f0Q3;Q3<Q3@Q3ZQ1_Q;@Q3jQ3[Q1~Q2rQ3jO2S;BQ10Q88Q10Q1~Q3jQ32O2S;CQ;=Q:\Q;>Q3jO3S;DO2S;EO2Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fbO3S;FQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q8IQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q99Q7cQ8KO4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q9;Q1~Q98Q9=O2pB1000pB112<f0p,4VTOPfqO2pB212JQ1~Q98Q3jO2epB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q;BeQ3[Q88Q;EQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ;FQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ5vQ5zQ5|Q64Q67Q68Q6<Q6;Q6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6fQ6gQ1_Q6qQ6gQ1_Q8^Q6gQ1_Q6rQ9EO3S;GO3O3Q6fQ6gQ1_Q6lQ1_Q3NO2Q6gQ1_Q8_Q6gQ1_Q6oQ6sO3O3O3Q6xO2O2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f2Q6zQ1_Q6}Q1_O1f;Q74O4O4f;Q6zQ1_Q6zQ1_Q6}Q1_O1f;Q6~O4f;Q6}Q1_O1O4O4f;Q6zQ1_Q6}Q1_O1f;Q6zQ1_Q6zQ1_Q6}Q1_O1f;Q71O4f;Q6}Q1_O1O4O4O4f1Q6zQ1_Q6zQ1_Q8>f;Q6zQ1_Q72f;Q6}Q1_O1O4O4f;Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f5Q8iO4f4Q6}Q1_O1O4f;Q6zQ1_Q8gf;Q6}Q1_O1O4O4O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7FQ7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q15Q7JO1O2O3Q7KO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7jQ7@Q7GQ1_Q:IQ7VO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7TQ78Q1_O1Q79Q7:Q7:Q7;f=O6Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7DQ1_Q42O2S;HQ7WQ7DQ1_Q2|Q2|Q3gO1O1O2O4Q7BO7O7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7eQ7\O7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7^Q1_Q7jQ7_O3Q7@Q7GQ1_Q7HQ1_Q7?Q7YO3Q7[O3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q;HQ7@Q7AO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7gQ1AQ7:O1Q7rO8O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012Hp-0Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f3Q2IQ61Q2@f;O2S;If4O2O3pB1000Q7yQ11Q1_f6Q2IQ;If7O2O3pB1000Q10f=Q2Nf8f9O2O2Q10Q1~Q1if3O2Q7~O2Q7yQ11Q1_Q81Q2IQ61Q2@f=O2f5O2O3pB1000Q11Q1_f;Q1iO3S;JQ;JQ11Q1_f:Q1iO3S;KQ10Q92Q1~f9f:O2O2Q:7pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112Hf0Q5tQ6QQ6DQ63Q3>Q3?Q35p,4VTOPQ2CQ22p,1AO1Q20p,1AO1Q5xf9f?fAfDfEfjfsp+01Lp+01UOEpB212JQ88epB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212jpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q3[Q;CQ;DQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ;FQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1_Q1TQ6eO1Q1DQ6eO1Q6zQ1_Q6|f1Q6}Q1_O1O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q:6Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8KQ7cQ8mO4Q7BO7O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=Q1_Q1_Q1~f0f1O2Q1~Q9=f2O2pB1000pB112<pB112=f0Q32p,4VTOPfpO3pB212JQ;CepB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q2_Q1LQ1QQ1LQ;=f0Q;>Q3jO3pB0123Q2_Q1LQ3wQ1LQ;=Q2fQ;>Q3jO3pB0124Q1=Q1=Q:dQ1KQ3dQ1=Q1=f1f0O4Q1OQ1KQ1Pp,4segsO1Q3wO3S;LO3g040CQ1KQ1Pp,4segsO1Q3wQ3dQ1=Q1=f2f1O4S;Mf0O5Q5SQ:dQ1KQ;MQ1Pp,4segsO1O3Q:dQ1KQ;MQ3wO3O2Q5SQ:dQ1KQ3dQ1=Q1=f3f2O4S;NQ1Pp,4segsO1O3Q:dQ1KQ;NQ3wO3Q5SQ1~Q2IQ2GQ1<f4O2S;OQ2GQ1<f3O2S;PO2Q;>O2Q1~Q3jQ;OO2O2f0Q:dQ1KQ3dQ1=Q1=f4f3O4S;QQ1Pp,4segsO1O3g040aQ2gQ1KQ1KQ10Q1~Q20p,1AO1Q2vO2Q1~Q:lQ22p,1AO1O2O2pB0121S;RQ1Pp,4segsO1O3S;SQ1KQ:dQ1Kf0Q1Pp,4segsO1O3Q;Rf1O1pB1000pB1126S;TpB1000Q;TQ;SpB1000g041<Q1KQ;RQ1Pp,4segsO1O3g041^p,4segsp,1Ap,2php,3IMGO4Q3dQ1=Q1=f5f4O4S;Uf0O6Q;RQ;UO1Q10Q1~Q20p,1AO1Q2GQ1<Q2uQ1=Q1=Q3dQ1=Q1=f6f5O4S;VO3O2S;WO2Q1~Q2IQ;WQ2GQ1<Q3yQ1=Q1=Q;VO3O2O2Q22p,1AO1O2Q5SQ1~Q2IQ2GQ1<f7O2S;XQ2GQ1<f6O2S;YO2Q;>O2Q1~Q3jQ;XO2O2f0Q1~Q20p,1AO1Q2GQ1<Q2uQ1=Q1=Q3dQ1=Q1=f8f7O4S;ZO3O2O2Q1~Q2IQ2GQ1<Q2uQ1=Q1=Q3dQ1=Q1=f9f8O4S;[O3O2Q2GQ1<Q3yQ1=Q1=Q;[O3O2O2Q22p,1AO1O2g0437Q1~Q2IQ2GQ1<f:O2S;\Q2GQ1<f9O2S;]O2Q;>O2S;^Q1~Q3jQ;\O2S;_Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fmO3Q5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q8;Q6gQ1_Q6lQ1_Q3DO2Q6uO3S;`O3Q6wO2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6}Q1_O1f2Q6zQ1_Q9Gf4Q6}Q1_O1O4S;aO4f1Q6zQ1_Q6zQ1_Q8>f4Q6}Q1_O1O4S;bf4Q6}Q1_O1O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7[Q8mO3S;cQ7cQ:0O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:0Q7cQ8rO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q8tQ7TQ78Q1_O1Q79Q7:Q7:Q7;f6O6S;dO7Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q;cQ7cQ99O4Q7BO7O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012Hp-0Q1_Q1_Q1_Q1_Q1~Q2If0f1O2f3O2Q1~f4Q29O2Q10Q1~Q1if4O2S;ef6O2Q1~Q2If3f4O2Q98O2pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112Hf0Q23Q22p,1AO1Q20p,1AO1Q2GQ1<foO2S;fQ2GQ1<fpO2ffp+01Xp+01\O8pB212JQ1~Q2IQ;fQ2GQ1<fnO2O2Q98O2epB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q;^eO3i3K2R2pB013Ki3L2R1pB013Lf1f0O2n2111000010121000000pB213<i3M3HinpB013Mf0O1Q:dQ1KQ;QQ3wO3g043QQ1~Q2IQ2GQ1<f5O2S;gQ;OO2Q;>O2Q1~Q3jQ;gO2Q5SQ11Q1KQ3pQ;UO3Q:dQ1KQ;UQ3vO3Q1~Q3jQ;YO2f0Q11Q1KQ3pQ;VO3Q11Q1KQ3pQ11Q1Kf1Q;[O3Q;_pB1000f0Q11Q1KQ3pQ3dQ1=Q1=f7f6O4S;hO3Q11Q1KQ3pQ;ZO3g043kS;iQ1KQ1=Q1KQ1EQ1=Q1=Q1=f0f0i3N1pn200113N00012013J13Ji3O1epB013OS;jQ3pQ;[f0O6Q11Q1=Q3of8O3Q;iQ1KQ1=Q1KQ1EQ1=Q1=Q1=f0f1n200113N00012013J13JpB013OS;kQ3pQ3dQ1=Q1=f:f9O4S;lf1O6Q11Q1=Q3kf:O3Q11Q1=Q3kf;O3f0Q11Q1=Q3kf<O3g00`=S;mQ1=Q3kQ1=Q11Q1=Q3of=O3S;nQ1~Q3jQ:}O2S;opB1000pB013JQ11Q1=Q3of<O3f0Q;nQ;mQ1=Q3oQ1=Q1~Q3jQ89O2S;ppB013JQ;mQ1=Q3kQ1=Q11Q1KQ3pQ3dQ1=Q1=f0f?O4O3Q;pi3P2HepB113PpB013JQ11Q1KQ3pQ3dQ1=Q1=Q3kf>O4O3Q;mQ1=Q3oQ1=Q11Q1KQ3pQ3dQ1=Q1=Q3kf0O4O3Q;ppB113Pi3Q2szpB013QQ11Q1KQ3pQ3pO3Q2_Q1_Q3jQ1_Q1~Q3jf0O2pB0125S;qQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@ftO3S;rQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8KQ7cQ8KO4Q7BO7Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q1~Q2Uf0Q3iO2S;sQ;sO2pB112<f0p,4VTOPO1pB212JQ1~Q3jQ3jO2epB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q89Q8:Q3jQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ;rQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ8OQ8Wf0Q23Q32Q20p,1AO1p,4VTOPfyfzp+01Cp+01Dp+01cO9pB212JQ8YepB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q8YeO2O6pB013Pf?f2f0O7pB013Pf?f3f8O7f>f0O6pB212]pB012^f=f0O6pB212^pB012_f0O1pB212_f0O1pB212_pB013<f0O1pB013<n201213N000010101Q1KQ11Q1Kf0Q;ZO3Q1~Q3jQ;]O2pB1000pB013NQ;hO1f0Q2]Q1KQ;ZO2O1pB213<pB013Pf0O1Q:dQ1KQ;VQ3vO3Q5SQ11Q1KQ3uQ;hO3Q:dQ1KQ;hQ1UO3Q1~Q3jQ2GQ1<f8O2S;tO2f0Q11Q1KQ3uQ;ZO3Q11Q1KQ3uQ11Q1Kf1Q3dQ1=Q1=f;f:O4S;uO3Q1~Q3jQ2GQ1<f<O2S;vO2pB1000f0Q11Q1KQ3uQ;[O3Q11Q1KQ3uQ;lO3Q;iQ1KQ1=Q;jQ3uQ;uf0O6Q11Q1=Q3tf:O3Q;iQ1KQ1=Q;kQ3uQ3dQ1=Q1=f<f;O4f1O6Q11Q1=Q3rf<O3Q11Q1=Q3rf=O3f0Q11Q1=Q3rf>O3Q;mQ1=Q3rQ1=Q11Q1=Q3tf?O3S;wQ;opB1000pB013JQ11Q1=Q3tf>O3f0Q;wQ;mQ1=Q3tQ1=Q1~Q3jQ9lO2S;xpB013JQ;mQ1=Q3rQ1=Q11Q1KQ3uQ3dQ1=Q1=f0fAO4O3Q;xpB113PpB013JQ11Q1KQ3uQ3dQ1=Q1=Q3rf@O4O3Q;mQ1=Q3tQ1=Q11Q1KQ3uQ3dQ1=Q1=Q3rf0O4O3Q;xpB113PpB013QQ11Q1KQ3uQ3uO3Q2_Q1_Q3qQ;qQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fvO3S;yQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q8KQ7cQ9MO4Q7BO7Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q1~Q;sQ2IQ;sQ3nO2O2pB112<f0p,4VTOPO1pB212JQ1~Q3jQ3qO2epB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9lQ8:Q3qQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ;yQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5lQ5nQ5oQ5pQ5qQ5rQ5sQ5uQ6=Q6>Q6?Q6@Q6BQ6AQ6CQ6EQ6FQ6GQ6IQ6HQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ9mQ9of0Q23Q32Q20p,1AO1p,4VTOPf{f|p+01Ep+01Fp+01eO9pB212JQ9pepB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212ipB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q9peO2O6pB013PfAf2f0O7pB013PfAf3f8O7f@f0O6pB212]pB012^f?f0O6pB212^pB012_f0O1pB212_f0O1pB212_pB013<f0O1pB013<n201213N000010101Q1KQ11Q1Kf0Q;lO3Q1~Q3jQ2GQ1<f;O2O2pB1000pB013NQ;[O1f0Q2]Q1KQ;lO2O1pB213<pB013Pf0O1Q:dQ1KQ;ZQ1UO3Q7xQ;_f0n010000000pB013<f0O1n211100000021100011000pB013<f0O1n211100000021100011000O3pB013Mf0O1n211100001021100011000pB213MpB013MpB013QpB013JQ;=Q;LQ;>Q3jO3ep,4RESXQ9yO6Q:\Q;:O6O4O4O4O4pB013?pB013@pB013Af1f0O2n2001000010121000000pB013<f1f0O2n2001000010121000000pB213<pB013BpB013CpB013Df1f0O2n2001000010121000000pB013<f1f0O2n2001000010121000000pB213<Q1ffMO6Q1SfiO6Q1NfmO6Q2eQ1_Q1_Q10Q1~Q:Up,3cs0O1f0O2Q10Q4;Q10Q;<Q;=Q:]Q;>f0O3O2O2O2pB013IO2eQ2_Q1=p,4brk0Q1=Q11Q1=f0Q:yQ1zg00T:Q2@g00A0S;zg00KkS;{O1O2O2S;|O3pB013JQ2_Q1=g00^PS;}Q1<g00\ES;~Q:yQ1zg00]1Q2@O1S<0O2Q:yQ1zQ;zQ;{O1O2O4S<1Q1=Q11Q1=p,4brk0f0O3pB013Jg044HS<2Q13f0O1Q13f1O1Q10Q11Q13f2O1f1f0O3Q11Q1_Q2Gf3f2O2Q2Gf3f1O2O3S<3pB1000Q11Q1_Q2Gf2f1O2Q2Gf2f0O2O3Q11Q13f3O1f2f1O3pB1000S<4Q<3Q11Q13f4O1f3f2O3pB1000g044ff2f1f0O3f0n2001000000120000000i3R2b2pB013Ri3S2b1pB013Si3T1npB013TQ<2Q13f0O1Q13f1O1Q<4pB113RpB113SpB113Tf0Q1<p,4brk0Q;}Q1<Q;~Q3eQ1<Q2@O2S<5g045JS<6Q1zQ;{O2S<7O4S<8Q2_Q1_Q2;Q61Q2GQ1<Q<5O2S<9Q2GQ1<Q<7O2S<:O2Q2PO2Q1_Q11Q1_Q2Hf0O3pB0125S<;Q2_Q1_Q2@Q1_Q11Q1_Q2HQ2;Q61f0Q<:O2Q2PO2O3pB0125g00;eQ10Q11Q1_g00>8S<<Q1zQ;zg00BOO1O2Q62p,3uspQ26Q8@O1S<=O2O3S<>Q10Q11Q1_Q<<Q1zQ;zg00DFO1O2Q62Q2;p,3uspQ<=O2Q26Q19O1S<?O2O3S<@Q10Q11Q1_Q<<Q1zQ;zg00F@O1O2p,4argcO3S<AQ10Q11Q1_Q<<Q1zQ;zg00G\O1O2p,4envcO3S<BQ10Q11Q1_Q<<Q1zQ;zg00I8O1O2p,2L0O3S<CQ10Q11Q1_Q<<Q1zQ;zg00JRO1O2p,1WO3S<DQ10Q11Q1_Q<<Q1zQ;zQ;{O1O2Q6XO3S<EQ11Q1_Q<<Q1zQ;zg00NNO1O2p,1GO3S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2Q10Q<>Q<LQ11Q1_Q2HQ2;Q61Q2@Q<:O2Q2PO2O3S<Mf0Q<>Q<LQ10Q<@Q<KQ<Mf0Q<@Q<KQ10Q<AQ<JQ<Mf0Q<AQ<JQ10Q<BQ<IQ<Mf0Q<BQ<IQ10Q<CQ<HQ<Mf0Q<CQ<HQ10Q<DQ<GQ<Mf0Q<DQ<GQ10Q<EQ<FQ<Mf0Q<EQ<FQ2_Q1_Q6XQ1_Q11Q1_Q2HQ2;Q61Q2@f0O2Q2PO2O3pB0125Q2_Q1_Q6YQ<;Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ:CQ5\g01:JQ2HQ2@foO3S<NQ5WQ1~Q1iQ6XO2pB1000S<OQ5^Q5`Q5dQ5eQ5fQ5hQ5UQ4xQ27f8O3S<PQ5kQ5oQ5pQ5qQ5rQ6WQ6ZQ6[Q6\Q6^Q6]Q6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6_Q6`Q6aQ6bQ6dQ6cQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q6oQ6gQ1_Q8eQ6uO3O3Q6wO2Q3cQ6eQ6tQ6gQ1_Q6pQ6gQ1_Q9EQ6uO3O3Q6wO2Q1TQ6eO1O3O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f7Q70O4f2Q6zQ1_Q9Gf7Q72O4O4f1Q6zQ1_Q6zQ1_Q6zQ1_Q6zQ1_Q6}Q1_O1f7Q8gO4f3Q6}Q1_O1O4f7Q6}Q1_O1O4f7Q6}Q1_O1O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:0Q7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q2|Q3hO1O2O3S<QQ:1O3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q7GQ1_Q7HQ1_Q7?Q8mO3S<RQ7DQ1_Q7IO2S<SO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q<SQ7@Q7AO4Q7BO7S<TQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q:4Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q:5Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7@Q<RO4Q7BO7O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f4Q2IQ61Q2@f7O2f5O2O3pB1000Q7yQ11Q1_f2Q2IQ61Q2@f3O2f7O2O3pB1000Q:QQ:QQ10Q9TQ1~f6f7O2O2Q11Q1_f5Q:MO3pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112Bf0Q6QQ2KQ2CQ22p,1AO1Q20p,1AO1Q6XQ2Hf6f<p+01Hp+01Mp+01VO<pB212JQ11Q1_Q2HQ6YO3epB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q2;Q6YQ2PO2g01M]Q6YQ2PQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ:CQ5\Q<NQ<OQ5^Q5`Q5dQ5eQ5fQ5hQ<PQ5kQ5oQ5pQ5qQ5rQ6WQ6ZQ6[Q6\Q6^Q6]Q6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6_Q6`Q6aQ6bQ6dQ6cQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6fQ6uQ6tQ6gQ1_Q8dQ6gQ1_Q6nQ8`O3O3Q6wO2O2Q3cQ6eQ6fQ6gQ1_Q6hQ1_Q6kQ8]O3Q6gQ1_Q8aQ1_Q8cQ8^O3Q;GO3O3Q6tQ6gQ1_Q8dQ6gQ1_Q6hQ1_Q6iQ1_Q6jQ2?O1O2Q8]O3Q6sO3O3Q6wO2O2Q1TQ6eO1O3O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6|f8Q70O4f8Q6zQ1_Q6zQ1_Q8gf8Q6}Q1_O1O4f8Q72O4O4f1Q6zQ1_Q6zQ1_Q6zQ1_Q8jf3Q6}Q1_O1O4f8Q6}Q1_O1O4f8Q6zQ1_Q9Gf8Q6}Q1_O1O4O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7FQ7@Q7GQ1_Q<QQ7KO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:1Q7@Q7GQ1_Q7HQ1_Q7?Q7[O3S<UQ<SO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7MQ7@Q7[O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q:1Q7WQ8NO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ:1O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q<TQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7nQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7qQ1AQ7:O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ<UO4Q7BO7Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q<UQ7WQ8NO4Q7BO7O7O8O8O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f3Q8zO3pB1000Q7yQ11Q1_f6Q2IQ61Q2@f2O2f7O2O3pB1000Q11Q1_f8f2O3Q2Nf7Q2PO2Q:8Q;KQ:7Q:9Q10Q1~Q1iQ8yO2Q2NQ8yQ2PO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112Cf0Q6QQ<:Q2KQ2HQ2CQ22p,1AO1Q20p,1AO1Q6Xf6f<f`p+01Cp+01Dp+01Hp+01Mp+01VO@pB212JQ10Q1~Q1iQ6YO2Q2NQ6YQ2PO2O2epB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212hpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137O3O6Q<:f1O6i3U3_H5pB013Ui3V2U7pB013Vf1f0O2n2001000010121000000pB013<i3W3_H4pB013Wf1f0O2n2011000010121000000pB013<i3X3_H3pB013Xf1f0O2n2011000010121000000pB013<i3Y3_H2pB013Yf1f0O2n2011000010121000000pB013<i3Z3_H1pB013Zf1f0O2n2011000010121000000pB013<i3[3_H0pB013[f1f0O2n2011000010121000000pB013<i3\2_HpB013\f1f0O2n2011000010121000000pB213HQ<9Q8:Q2@Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ;6Q5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1TQ6eO1Q1DQ6eO1Q6}Q1_O1Q76Q1_O1Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7dQ7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7?Q7WQ8NO4Q7BO7O7Q7tQ7wpB2129pB212:pB212;Q10Q5WQ2NQ2@Q2PO2O2S<Vf0pB212JQ<VepB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137O2O6Q2GQ1<Q<8O2g00g;Q<5Q<7O2O6O4pB213<Q11Q1=p,4brk0Q<1O3eQ:yQ1zg00ZhQ;~Q<0Q;zQ;{O1O3O2g00bCQ1zQ;~Q<0Q;zQ;{O1O4O6Q11Q1=p,4brk0Q;|O3eQ1bfUO6Q11Q1=Q1bQ:yQ1zg046ep,3cs0O1O2O3eQ2_Q1=p,4brk0Q1=Q1~Q2GQ1<Q1dO2S<WQ:{O2pB013JQ2_Q1=p,4brk0Q1=Q1~Q:{Q2HO2pB013JQ4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@fPO3S<XQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1TQ6eO1Q1DQ6eO1Q97Q76Q1_O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ7[O4Q7BO7Q7tQ7wpB2129pB212:pB212;pB012<Q1_Q1~f0f0O2pB112<f0Q2HO1pB212JQ1~Q2HQ2HO2epB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1dfQO6Q1bfUO6Q1~Q<WQ2GQ1<Q1bO2O2eQ2_Q1_Q1iQ1_Q1~f0Q1iO2pB0125Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ<XQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1TQ6eO1Q1DQ6eO1Q6}Q1_O1Q76Q1_O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7AO4Q7BO7Q7tQ7wpB2129pB212:pB212;Q1~Q1iQ1iO2S<Yf0pB212JQ<YepB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1hQ1@O1fLO6Q1~Q1hQ1@O1g048@p,3cs0O1O2ef1Q1~Q2Sg049]p,3cs0O1O2eg04;;Q2RQ1@Q2_Q1[Q1]Q1[g04<TQ1=f0O2pB0123g04=0Q1=O1Q1\Q1@O1f]O6Q2_Q1[Q1]Q1[Q1=Q:dQ1=f0f1O3S<ZQ11Q1_Q2;Q:}Q3>O2Q1iO3pB1000pB113NpB0123Q1=Q:dQ1=f0Q1]O3S<[Q7xQ11Q1_Q2;Q2GQ1<f2O2S<\Q3>O2Q1iO3f0n010000000pB013<pB013NQ1\Q1@O1f]O6Q2_Q1[Q1]Q1[Q1=Q<ZQ11Q2bg04=LS<]Q2Rf1O2Q7uO3pB1000pB113NpB0123Q1=Q<[Q7xQ11Q2bQ<]Q2Rf2O2Q7uO3f0n010000000pB013<pB013NQ1\Q1@O1f]O6Q2_Q1[Q1]Q1[Q1=Q<ZQ11Q2bQ:~f1Q1YQ1@O1O2Q7uO3pB1000pB113NpB0123Q1=Q<[Q7xQ11Q2bQ:~f2Q1YQ1@O1O2Q7uO3f0n010000000pB013<pB013NQ1\Q1@O1f]O6Q2_Q1_p,3limQ1_Q1~Q2IQ1hQ1@O1Q2SO2f0O2pB0125Q2_Q1_Q1iQ1_Q1~Q2If0Q2SO2p,3limO2pB0125Q4BQ4AQ4EQ4DQ4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ<XQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q6rQ6gQ1_Q6oQ6vO3O3Q6wO2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q6zQ1_Q6zQ1_Q8if4Q6}Q1_O1O4f9Q6}Q1_O1O4f2Q6}Q1_O1O4f1Q6zQ1_Q6zQ1_Q70f3Q6}Q1_O1O4f9Q6zQ1_Q72f9Q6zQ1_Q6}Q1_O1f7Q6zQ1_Q6~f9Q6}Q1_O1O4O4O4O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7CQ1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7FQ7@Q7GQ1_Q7HQ1_Q7?Q7DQ1_Q43O2O3Q7KO3O4Q7BO7O8Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7DQ1_Q2~O2Q7DQ1_Q19O2O3S<^Q7cQ7DQ1_Q3UO2S<_O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7[Q7cQ<^O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7nQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7qQ1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q<_Q7cQ8mO4Q7BO7Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7AQ7[O3Q7cQ8mO4Q7BO7O8O8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DQ1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q1_Q7yQ11Q1_f5Q2IQ61Q2@f9O2f6O2O3pB1000Q1~Q2If7f8O2f3O2Q1~f2Q2If8f9O2O2Q8~Q10Q83Q::O2Q1~f7f6O2Q1~Q2IQ1if6O2f7O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0Q6QQ2TQ2XO1Q2WQ2CQ22p,1AO1Q20p,1AO1Q1wp,3limQ2Sf9f^f_fmfvp,4HlimO?pB212JQ1~Q2IQ1iQ2SO2p,3limO2epB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212_pB213<pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1hQ1@O1fLO6Q1`fYO6O7g04>lQ2RQ1@O2eQ2_Q1LQ1UQ1LQ1=Q11Q2bg04@Ep,1AQ1yQ1zp,3cs0Q1@f0O6Q7uO3S<`Q11Q2bQ:rQ:}f2O2Q7uO3Q11Q2bQ:rQ<\Q1WO2Q2cO3Q11Q2bQ:~Q;0f3O1Q1YQ1@O1O2Q7uO3Q5SQ11Q2bg04AdS<aQ1zp,3cs0Q;OO3Q2cO3Q11Q2bg04CHS<bQ;OO1Q7uO3O2Q11Q12Q4ZO1S<cQ1|f5O1g04DiQ4ZQ3eQ4YQ1iO2O2S<dO3pB1000S<epB1000S<fpB1000S<gpB1000pB1000pB113HpB0123Q2_Q1LQ1UQ1LQ1=Q<`Q11Q2bQ;2Q7uO3S<hQ11Q2bQ:rQ<\f3O2Q2cO3Q<fpB1000pB1000pB1000pB113HpB0123Q2_Q1LQ1UQ1LQ1=Q<`Q<hQ11Q2bQ:rQ<\Q1UO2S<iQ2cO3Q11Q2bQ:~Q;0f3O1f4O2Q7uO3Q<epB1000pB1000pB1000pB1000pB113HpB0123Q1=Q<`Q<hQ;mQ2bQ<iQ2bQ2bp-0f0Q7xQ5bn0113J00020000pB013OQ69Q7uf0O6Q7xg04EKQ11Q2bQ:rQ;PQ1UO2Q2cO3Q11Q2bQ:~Q;0f4O1Q1UO2Q7uO3Q5SQ11Q2bQ<aQ1zp,3cs0Q;gO3Q2cO3Q11Q2bQ<bQ;gO1Q7uO3O2Q11Q<cQ1|f6O1Q<dO3pB1000pB1000pB1000f0O2pB213<i3]2HmpB013]pB013\pB013HQ1YQ1@O1faO6Q1WfeO6Q1SfiO6Q1=Q<`Q11Q2bQ:rQ:}Q1SO2Q7uO3Q<gpB1000pB1000pB113HeQ3[Q4|g04Ejf0Q1vO2S<jQ11Q1=Q<6Q1zf1O2S<kQ<kO3pB1000pB113TQ1=Q11Q2bQ1yQ1zf0O2Q7uO3S<lQ11Q<cQ1|f1O1g04FBQ:fp,5mbasep,2php,6entrywp,2spp,5rdrawf1O7S<mO3pB1000pB113HQ4|Q<jQ2]Q1=Q<kO2pB0000pB013TQ1=Q<lQ2]Q<cQ<mO2pB0000pB013HO4Q1xQ1zQ1|O2eg04G]S<ng04I;Q1vQ1zf0O3S<oQ3[Q11Q1_Q4=Q<<f1g04JXS<pO2S<qO3S<rQ1~Q4=g04L3S<sO2S<tQ;mQ1=Q:yQ1zQ<pO2S<uQ1=Q11Q1_Q4=Q:{O3pB013JS<vQ2_Q1=p,2spQ<vQ4qQ<ug04LnO6Q:yf1Q<pO2g04NRQ1vQ1zf1Q<pf0Q7vO6O6Q<rep,3HspQ10Q1~g04P;Q4=O2S<wQ10Q<tQ11Q1_Q2;Q4=Q<?O2Q1iO3S<xO2S<yO2Q10Q<wQ<yQ<tf0Q<wQ<yQ10Q<tQ<xQ<tf0Q<tQ<xf1pB013[i3^3HhipB013^f1f0O2n2001000000120000000pB013<pB013\f1f0O2n2001000000121000000i3_1vpB213_O4i3`3HagpB013`i3a2E'pB013aQ<nQ<oQ10Q11Q1_Q2GQ1<g04Q6Q1MQ1@O1O1O2S<zQ<qO3Q1~Q<zQ<sO2O2pB1000pB113aeQ1=Q<lQ2_Q1_Q2Up,3uspQ26Q8AO1S<{O2S<|Q1_Q1~f0Q<\O2pB0125g006OQ10Q1~Q26Q16O1p,4argcO2Q1~p,4argcQ8DO2O2g008HQ10Q1~Q1ip,4envcO2Q1~p,4envcQ26Q2=O1O2O2g04Qog04RKS<}g04RiS<~Q2IQ2Ip,3uspQ61Q26Q18O1S=0p,4argcO2O2S=1Q<?O2S=2Q;PO2g04SFS=3Q;PQ2IQ2IQ=1Q61Q=0p,4envcO2O2Q26Q3hO1O2S=4O2O2S=5Q<}Q<~p,4STR0Q;PO2Q=3Q;Pp,4utopO2O2S=6f2O3Q5SQ11Q2bQ=5Q7uO3Q11Q2bQ=6Q7uO3O2Q5SQ11Q2bQ<}Q<~Q=2Q;OO2Q=3Q;OQ=4O2O2Q7uO3Q11Q2bQ<}Q<~p,4STR0Q;OO2Q=3Q;Op,4utopO2O2Q7uO3Q1~Q<|Q;gO2f0Q11Q2bQ<}Q<~Q=2Q;gO2Q=3Q;gQ=4O2O2Q7uO3g04ScS=7Q<~Q=2Q;YO2S=8Q=3Q;YQ=4O2S=9f0O3Q10Q11Q2bQ=8Q7uO3Q11Q2bQ=9Q7uO3O2Q10Q11Q2bQ<~Q=2Q;XO2Q7uO3Q11Q2bQ=3Q;XQ=4O2Q7uO3Q1~Q<|Q;tO2S=:f0Q11Q2bQ<~Q=2Q;]O2Q7uO3Q11Q2bQ=3Q;\Q=4O2Q7uO3Q1_Q1_Q10Q11Q2bQ<~f1f0O2Q7uO3Q1~f2f1O2pB1000S=;Q1~f1f0O2Q11Q2bQ<~f2f1O2Q7uO3S=<pB1000Q=<Q1~f3f2O2pB1000g04TFf1f0O2f1n2001000000120000000pB013GpB013TS==Q1_Q1_Q=;pB113GpB113TS=>f0Q=2Q;vf2O3Q1~Q=2Q;vO2Q4BQ4AQ2]Q1_Q2IQ2IQ4=Q4PO2Q4HO2S=?O2Q11Q1_p,4STR0Q=?O3S=@eS=AQ=@Q4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ5UQ2HQ2@f^O3S=BQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0p-0Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q8aQ1_Q8bQ1_Q=0O2Q8;O3Q;`O3Q6wO2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6|f1Q6zQ1_Q;bf4Q6zQ1_Q;af4Q6}Q1_O1O4O4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7>Q1_Q26Q16O1O2Q7cQ7jO4Q7BO7Q;dO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7GQ1_Q7[Q7HQ1_Q7>Q1_Q=0O2Q7jO3O3Q7>Q1_Q<?O2O3Q7cQ8mO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q8tQ9JO7Q1AQ7:O1Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7^Q1_Q7[Q7>Q1_Q<{O2O3Q7cQ8mO4Q7BO7S=CO8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012HpB012Ip-0p-0Q1_Q1_Q1_Q1_Q10Q1~Q26Q16O1f3O2f4O2Q1~Q2IQ2If1Q61Q=0f4O2O2Q<?O2f2O2Q10Q;ef7O2Q1~Q2Uf3Q<{O2f4O2pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112HpB112If0Q23Q1~Q4kQ8DO2Q4kQ20p,1AO1Q2GQ1<fkO2S=DQ4=fif^p+01EO9pB212JQ1~Q2UQ4=Q<{O2Q2GQ1<fjO2O2S=EepB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q1~Q<|Q2GQ1<f=O2O2S=FepB2128pB212^pB013\pB0128f1f0O2n2011000010121000000pB2128pB0128f0O1Q11Q2bQ<}Q<~p,4STR0Q;gO2Q=3Q;gp,4utopO2O2Q7uO3Q=7Q<~p,4STR0Q;YO2S=GQ=3Q;Yp,4utopO2S=Hf0O3Q10Q11Q2bQ=GQ7uO3Q11Q2bQ=HQ7uO3O2Q10Q11Q2bQ<~p,4STR0Q;XO2Q7uO3Q11Q2bQ=3Q;Xp,4utopO2Q7uO3Q=:f0Q11Q2bQ<~p,4STR0Q;]O2Q7uO3Q11Q2bQ=3Q;\p,4utopO2Q7uO3Q==Q=>f0p,4STR0Q;vf2O3Q1~p,4STR0Q;vO2Q4BQ4AQ=AQ=@Q4JQ4IQ4NQ4MQ4RQ4QQ4XQ4WQ4aQ4`Q4eQ4dQ4iQ4hQ4mQ4lQ4pQ4oQ4sQ4rQ4vQ4uQ4~Q4zQ5<Q5=Q5>p,3apcO1Q5?Q5@Q5AQ5BQ5CQ5FQ5GQ5HQ5IQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5TQ4?Q1_Q5VQ5YQ=BQ5\Q5^Q5`Q5dQ5eQ5fQ5hQ5iQ5kQ5oQ5pQ5qQ5rQ6JQ6KQ6LQ6MQ6OQ6NQ6PQ6RQ6SQ6TQ6VQ6UQ6WQ6ZQ6[Q6\Q6^Q6]Q6_Q6`Q6aQ6bQ6dQ6cp-0Q1_Q1_Q1_Q1_Q1_Q1_Q3cQ6eQ6tQ6gQ1_Q6oQ6gQ1_Q8eQ6gQ1_Q:DQ;`O3O3O3Q6wO2Q1TQ6eO1O3Q1DQ6eO1Q6zQ1_Q6zQ1_Q:Ff2Q6}Q1_O1O4f1Q6zQ1_Q6zQ1_Q8>f6Q6zQ1_Q72f6Q6}Q1_O1O4O4f6Q:GO4O4Q76Q1_O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7QO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7AQ7cQ7VO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7jQ7@Q7[O4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7<Q78Q1_O1Q79Q7:Q7:Q7;Q7=Q1_Q7GQ1_Q7GQ1_Q7jQ7QO3Q7VO3Q7cQ8mO4Q7BO7Q1AQ7:O1Q77Q78Q1_O1Q79Q7:Q7:Q7;Q7SQ78Q1_O1Q79Q7:Q7:Q7;Q8tQ:KO7Q1AQ7:O1Q=CO8O8O8O8O8Q7tQ7wpB2129pB212:pB212;pB012<pB012=pB012>pB012?pB012@pB012ApB012Hp-0Q1_Q1_Q1_Q1_Q1_Q1_Q;eQ9TQ11Q1_f5f2O3Q1~Q2IQ2If6f7O2f8O2f4O2Q9UQ1~Q2Uf5Q<{O2f6O2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112ApB112Hf0Q23Q4HQ4Pp,3uspQ20p,1AO1Q=DQ4=fJfMfRf^p+01EO<pB212JQ=EepB212SpB212TpB212UpB212VpB212WpB212XpB212YpB212ZpB212[pB212\pB212]pB212^pB212`pB212apB212bpB212cpB212dpB212epB212fpB212gpB212kpB212lpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137Q=FepB2128pB212^pB013\pB0128f1f0O2n2001000010121000000pB2128pB0128f0O1n210100001021100011000pB2128pB212_pB213<Q:ng04TfO6pB0128pB013HQ1=Q<lQ1~Q:nQ:}O2pB1000pB113HeQ1KQ:dQ1Kf0Q1YQ1@O1O3Q2NQ1iQ2GQ1<Q3yQ1=Q1=f1O3O2O2Q;mQ1LQ1YQ1@O1Q1LQ:dQ1Kf3f0O3pB0123f1Q1UfdO6Q:dQ1Kf2Q1UO3Q7xQ2eQ1KQ1KQ10Q:dQ1Kf0Q1SO3Q10Q1~Q2vQ2GQ1<Q2uQ1=Q1=f5O3O2S=IO2Q1~Q2IQ=IQ2GQ1<Q3yQ1=Q1=f5O3O2O2Q:lO2O2O2pB013OO2f0n010000100i3b3HivpB213bpB013\pB013bpB0121g04VCS=JQ1@O1eQ=JQ1@O1eQ2_Q1LQ1UQ1LQ2gQ1KQ1KQ10Q:jQ10Q:kQ:iO2O2pB0121S=Kf0O3pB0123Q9xQ1KQ=KO2Q1WfeO6Q2gQ1KQ=KQ1WO3eQ2_Q1LQ1QQ1LQ2gQ1KQ1KQ2gQ1Kg04WkS=Lf0O1f1O3pB0121Q1SO3pB0123Q2_Q1LQ1UQ1LQ2gQ1KQ1KQ2gQ1KQ=Lf0O1Q1QO3pB0121S=Mf0O3pB0123Q9xQ1KQ=MO2Q1SfiO6Q1NfmO6Q2gQ1KQ1KQ2gQ1KQ=Lf0O1Q1NO3pB0121Q1SO3eQ2_Q1LQ1QQ1Lg04YRS=NQ1Kg04YkS=Og04ZgS=PQ1@O1g04[^Q1MQ1@O1O1S=QO2S=Rf0O3pB0123Q2]g04\US=SQ=PQ1@O1O2Q11Q=Sg04]QS=TQ:fO1Q=PQ1@O1O3Q;mQ=SQ=TQ:fO1Q=SQ=NQ1KQ=Of0Q=QO2Q1QO3i3c1kpB013cg04^IQ1_Q=Qp,4VTOPg04^eQ1Pp,4segsO1p,4brk0p,5mbasep,2spp,3limQ:fO6O4Q11Q1_p,4VTOPQ=QO3Q;mQ1_p,4VTOPQ1_Q=NQ1KQ=OQ=TQ:fO1f0O2Q1QO3pB0125g04_gQ1KQ=OQ=TQ:fO1p,4VTOPO2Q1Pp,4segsO1p,4RESXg04`EQ1Kp,4RESXO2O5Q=Qf0O6pB213<Q=PQ1@O1f0O6pB213<Q1NfmO6Q=NQ1KQ=RQ1NO3eQ7vQ11Q2bg04`cQ1@O1Q7uO3eO^i3d3AB2pB013di3e3AB1pB013ef1f0O2n2001000000121000000pB213Hi3f2B4pB013fi3g2B3pB013gf1f0O2n2001000000121000000pB213<i3h2B2pB013hi3i2B1pB013if1f0O2n2001000000121000000pB213<i3j2I4pB013ji3k2I3pB013kf1f0O2n2001000000121000000pB013<i3l2I2pB013lf1f0O2n2011000000121000000pB013<i3m2I1pB013mf1f0O2n2011000000121000000pB213<i3n3M13pB013ni3o3M12pB013of1f0O2n2001000000121000000pB013<i3p3M11pB013pf1f0O2n2001000000121000000pB013<i3q3M10pB013qf1f0O2n2001000000121000000pB013<i3r2M9pB013rf1f0O2n2011000000121000000pB013<i3s2M8pB013sf1f0O2n2011000000121000000pB013<i3t2M7pB013tf1f0O2n2111000000121000000pB013<i3u2M6pB013uf1f0O2n2111000000121000000pB013<i3v2M5pB013vf1f0O2n2111000000121000000pB013<i3w2M4pB013wf1f0O2n2111000000121000000pB013<i3x2M3pB013xf1f0O2n2011000000121000000pB013<i3y2M2pB013yf1f0O2n2011000000121000000pB013<i3z2M1pB013zf1f0O2n2011000000121000000pB213Ho").
Qed.

  Theorem init_cfg_eq :
    init_config segs apc ph sp brk0 mbase rdraw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.
    unfold init_config, cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.

  (* the run's list is segs ++ vsegs (Run.run_segments).  A tail that reserves
     nothing (the vDSO pair: TopLevel.run_segments_reserved) leaves the launch's model as it is over segs alone *)
  Variable vsegs : list Segment.
  Hypothesis VRES : segments_reserved vsegs = [].

  Theorem init_cfg_eq_run :
    init_config (segs ++ vsegs) apc ph sp brk0 mbase rdraw lim inp = cfg_of (segs ++ vsegs) R0 (a_entry A) FULL0 model0.
  Proof.
    assert (Hr : segments_reserved (segs ++ vsegs) = segments_reserved segs).
    { pose proof VRES as V. unfold segments_reserved in V |- *.
      rewrite list_basics.list.filter_app, map_app, V, app_nil_r. reflexivity. }
    unfold init_config. rewrite Hr. unfold cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.
End Init.
