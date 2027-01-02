(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RASlot_W4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 1315 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)





From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocModel_B.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocModel_B.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W5 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W6 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocModel_B.F_ntf_C. 
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_mm_syscalls.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RASlot_W4 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01C47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_availK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP<RMallocKit_BArmeta_slot_boundsI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4concC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7Ceiling=alloc_ceilingI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z2geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free3sxvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep:RSSP_GUARDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep4RCTXC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep6RMLOCKK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep@rmrep_meta_chunkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep:meta_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<get_meta_recC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free9sxv_rangeC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_stepC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem4sx32K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K47Corelib4Init5Logic2eq01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState:interp_effC4ELinuxProcessSemantics5Riscv3Sem4execK4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize03K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC45stdpp9bitvector;definitions9bv_signedI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv3Sem4core00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions6bv_addI47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@range_meets_vvarK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells6cbytesK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@rw_cells_read_atK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5oconcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6m_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6m_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5m_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_freedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep9meta_wordK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells7cell_atI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC56Stdlib6ZArith6BinInt1Z6of_natC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState8step_genC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep;wz_unsignedC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free8sxv_zeroC56Stdlib6ZArith6BinInt1Z7eqb_neqK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTC4ELinuxProcessSemantics5Riscv3Sem5alu64C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free;sx32_wz_sxvC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP9RASlot_W4<WithCeiling02T18rt1_regsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2pwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_load_goalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflK4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad2K46Stdlib9micromega6VarMap1t01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep5rmrepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:set_activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep;rregions_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep9rmrep_ctxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep=rmrep_globalsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep;rmrep_areasC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep<rmrep_groupsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep<rmrep_shadowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep?rctx_head_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr6u64arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep7activesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep6usagesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep:unmap_seqsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep8bouncessC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep>ctx_tail_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr?u64arr_store_okC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp>actives_lengthC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>store_bytes_8'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP:RMallocRep@rmrep_set_activeC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes9Morphisms:respectfulC47Corelib4Init5Logic3iffC47Corelib7Classes9Morphisms<PER_morphismC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Program6Basics4implC47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9MorphismsDiff_impl_subrelationC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem:length_le8C47Corelib7Classes9MorphismsFtrans_co_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;munch_writeC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame6insideI47Corelib4Init5Logic5False00C46Stdlib9micromega;ZifyClasses8or_morphK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem=mem_inv_storeK47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc8ASlot_W08ASlot_W69full_skipC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B3?meta_word_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B35mw_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_last_idxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_freeableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_sizeclassC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8m_maplenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A3?mask_upto_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9mask_uptoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landK4ELinuxProcessSemantics5Riscv5Instr5aluop0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge6zr_litK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_sllwC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z6shiftlC4ELinuxProcessSemantics5Riscv3Sem5alu32K4ELinuxProcessSemantics5Riscv5Instr5aluop03C4ELinuxProcessSemantics5Riscv3Sem5low32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6w_sllwK4ELinuxProcessSemantics5Riscv5Instr5instr0=C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7v_addiwK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C56Stdlib6ZArith6BinInt1Z3subK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A37sxv_injC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z8eqb_reflK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free=addiw_m1_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A3?meta_word_mod32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free:sllw2_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B3Bmeta_word_freeableC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit7MallocP9RASlot_W4<WithCeiling08rt1_regsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep9meta_slotC47Corelib4Init9Datatypes9andb_propC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B3Dmeta_slot_set_activeI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B3>rec_set_activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_B3?conc_set_active".

Module RMallocKit_A2.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_free MallocTree MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Export MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RMallocKit_B RMallocKit_B2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RMallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp.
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
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hctx : ctx st' = ctx st.
Hypothesis Hmetas : s_metas st' = s_metas st.

Lemma rpw_extP p : optr_in P p -> pw st' p = pw st p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct p as [q|]; cbn; intros H; unfold pw, oconc; [rewrite Hconc by exact H|]; reflexivity. Qed.

Lemma rget_meta_rec_extP g : get_meta_rec st' g = get_meta_rec st g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold get_meta_rec. rewrite Hmetas. reflexivity. Qed.

Lemma rmeta_cells_extP g : meta_cells st' (get_meta_rec st g) = meta_cells st (get_meta_rec st g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & _). destruct (H8 g) as (X1 & X2 & X3).
  unfold meta_cells. rewrite !rpw_extP by assumption. reflexivity.
Qed.

Lemma rmrep_ctx_extP m : rmrep_ctx st m -> rmrep_ctx st' m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct HP as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
  assert (E1 : rctx_head_cells st' = rctx_head_cells st).
  { unfold rctx_head_cells. rewrite Hctx. rewrite !rpw_extP by assumption. reflexivity. }
  assert (E2 : actives st' = actives st).
  { unfold actives. apply map_ext. intros a. unfold active. rewrite Hctx. apply rpw_extP. apply (H6 (Z.of_nat a)). }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hctx. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hctx. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hctx. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st).
  { unfold ctx_tail_cells, brk_word. rewrite Hctx. destruct (c_brk (ctx st)) as [| |rid off]; try reflexivity.
    rewrite (Hconc (rid, off)) by exact H7. reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_extP m a ar : (s_areas st) !! a = Some ar -> rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha (A1 & A2 & A3). destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & H9 & _).
  destruct (H9 a ar Ha) as [Pa Pn].
  unfold rarea_rep. rewrite (Hconc a Pa). rewrite (rpw_extP _ Pn). split; [exact A1|]. split; [|exact A3].
  intros k Hk. rewrite rget_meta_rec_extP, rmeta_cells_extP. apply A2. exact Hk.
Qed.

Lemma rgroup_rep_extP m b gh : (s_groups st) !! b = Some gh -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hb (w8 & R & Hw8). destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H10).
  destruct (H10 b gh Hb) as [Pb Pg]. exists w8. rewrite (Hconc b Pb), (rpw_extP _ Pg). auto.
Qed.
End PEXT.

Lemma rbytes_at_agree m m' A bs : bytes_at psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rwr_at_agree m m' A n : wr_at psegs m A n -> agree_on m m' A n -> wr_at psegs m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold wview. rewrite (AG (A + i)) by lia. apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree m m' A cs : rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree m m' A ws : u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr psegs m' A ws.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree m m' A bs : u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.


Lemma rmrep_agree : forall st m m',
  rmrep st m ->
  agree_on m m' RMLOCK 4 -> agree_on m m' RLIBC 0x418 -> agree_on m m' RGOT_SSP 8 -> agree_on m m' RSSP_GUARD 8 ->
  (forall a ar, (s_areas st) !! a = Some ar -> agree_on m m' (conc st a) 4096) ->
  (forall b gh, (s_groups st) !! b = Some gh -> agree_on m m' (conc st b) 9) ->
  (forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> agree_on m m' (r_base r) (round_up_pg (r_len r))) ->
  rmrep st m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' (WF & CX & GL & AR & GR & SH) AGL AGC AGS1 AGS2 AGA AGG AGR.
  split; [exact WF|]. split; [|split; [|split; [|split]]].
  - destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. eapply agree_on_sub; [exact AGL| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G2|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G3|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G4|]. eapply agree_on_sub; [exact AGS1| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G5|]. eapply agree_on_sub; [exact AGS2| lia| cbn; lia].
  - intros a ar Ha. destruct (AR a ar Ha) as (A1 & A2 & A3). pose proof (AGA a ar Ha) as AG.
    split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
    + intros k Hk. eapply rrw_cells_agree; [apply A2; exact Hk|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AG| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
  - intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. cbn. exact (AGG b gh Hb).
  - intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB]. pose proof (AGR rid r Hr Hk) as AG. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Section NEWREGION.
Variables (st : mstate) (m m' : mem) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let L := round_up_pg len.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).

Hypothesis MR : rmrep st m.
Hypothesis PT : ptrs_in (fun r => r <> rid) st.
Hypothesis FRr : (s_regions st) !! rid = None.
Hypothesis FRs : (s_shadow st) !! rid = None.
Hypothesis X0 : 0 < x.
Hypothesis XA : x mod 4096 = 0.
Hypothesis LEN : 0 <= len.
Hypothesis XC : x + L <= alloc_ceiling.
Hypothesis RF : ranges_free (live_ranges st) x L = true.

Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < x \/ x + L <= a) -> m' (wa a) = m (wa a).
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).

Lemma rnr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rnr_lookup_new : (s_regions st') !! rid = Some r0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite rnr_regions. apply lookup_insert_eq. Qed.
Lemma rnr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite rnr_regions. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma rnr_lookup_inv q r : (s_regions st') !! q = Some r -> (q = rid /\ r = r0) \/ (q <> rid /\ (s_regions st) !! q = Some r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (N.eq_dec q rid) as [->|NE].
  - left. rewrite rnr_lookup_new in H. inversion H. auto.
  - right. rewrite rnr_lookup_old in H by exact NE. auto.
Qed.
Lemma rnr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold conc, get_region. rewrite rnr_lookup_old by assumption. reflexivity. Qed.
Lemma rnr_conc_new off : conc st' (rid, off) = x + off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. cbn [fst snd]. rewrite rnr_lookup_new. reflexivity. Qed.
Lemma rnr_shadow q : get_shadow st' q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rnr_lr_lo_new : x <= lr_lo r0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold lr_lo, r0. cbn. destruct k; lia. Qed.


Lemma rnr_old_disjoint q r : (s_regions st) !! q = Some r ->
  x + L <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hr. pose proof (In_live_ranges st q r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.

Lemma rnr_regions_wf : rregions_wf st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RFimg : ranges_free ref_reserved x L = true).
  { apply ranges_free_intro. intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite RS. exact HI. }
  split; [exact RS|]. split; [|split; [|split]].
  - intros q r Hq. destruct (rnr_lookup_inv q r Hq) as [[-> ->]|[NE H]].
    + unfold r0. cbn. fold L. repeat split; try lia. exact RFimg.
    + exact (WR q r H).
  - intros q1 r1 q2 r2 H1 H2 NE.
    destruct (rnr_lookup_inv q1 r1 H1) as [[-> ->]|[NE1 H1']]; destruct (rnr_lookup_inv q2 r2 H2) as [[-> ->]|[NE2 H2']].
    + congruence.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q2 r2 H2'). pose proof rnr_lr_lo_new. lia.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q1 r1 H1'). pose proof rnr_lr_lo_new. lia.
    + exact (DJ q1 r1 q2 r2 H1' H2' NE).
  - intros a ar Ha. destruct (WA a ar Ha) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
    exists r. rewrite rnr_lookup_old by exact Pa. auto.
  - intros b gh Hb. destruct (WG b gh Hb) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
    exists r. rewrite rnr_lookup_old by exact Pb. auto.
Qed.

Lemma rmrep_new_region : rmrep st' m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RI : forall b n, In (b, n) ref_reserved -> x + L <= b \/ b + n <= x).
  { intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite RS. exact HI. }
  pose proof (RI _ _ ltac:(left; reflexivity)) as RI1. pose proof (RI _ _ ltac:(right; right; left; reflexivity)) as RI2.
  pose proof (RI _ _ ltac:(right; right; right; left; reflexivity)) as RI3.
  pose proof (round_up_pg_ge len) as LG. fold L in LG. unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in XC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  assert (MR1 : rmrep st m').
  { eapply rmrep_agree; [exact MR| | | | | | |].
    - intros a Ha. apply AG; unfold RMLOCK in *; lia.
    - intros a Ha. apply AG; unfold RLIBC in *; lia.
    - intros a Ha. apply AG; unfold RGOT_SSP in *; lia.
    - intros a Ha. apply AG; unfold RSSP_GUARD in *; lia.
    - intros a ar Ha a0 Ha0.
      destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
      pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rnr_old_disjoint _ _ Hra).
      unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. apply AG; lia.
    - intros b gh Hb a0 Ha0.
      destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
      pose proof (lr_lo_group rb Kb). pose proof (rnr_old_disjoint _ _ Hrb). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. apply AG; lia.
    - intros q r Hq Hk a0 Ha0. destruct (WR q r Hq) as (B0 & _ & _ & BC & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
      pose proof (lr_lo_group r Hk). pose proof (rnr_old_disjoint _ _ Hq). apply AG; lia. }
  pose proof MR1 as (_ & CX1 & GL1 & AR1 & GR1 & SH1).
  assert (Hconc : forall q, (fun r => r <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rnr_conc; exact Hq).
  split; [exact rnr_regions_wf|]. split; [|split; [exact GL1|split; [|split]]].
  - eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl). exact CX1.
  - intros a ar Ha. eapply (rarea_rep_extP st st' _ PT Hconc eq_refl); [exact Ha|]. exact (AR1 a ar Ha).
  - intros b gh Hb. eapply (rgroup_rep_extP st st' _ PT Hconc); [exact Hb|]. exact (GR1 b gh Hb).
  - intros q r Hq Hk. destruct (rnr_lookup_inv q r Hq) as [[-> ->]|[NE H]].
    + 
      cbn [r_kind r0] in Hk. unfold rshadow_rep. cbn [r_base r_len r0]. fold L.
      split.
      * split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite (ZF Hk) by lia. discriminate.
      * intros o v Ho Hc. rewrite rnr_shadow in Hc. unfold get_shadow in Hc. fold rid in Hc. rewrite FRs in Hc. cbn [default from_option id] in Hc.
        rewrite cell_read_shadow0 in Hc. inversion Hc; subst v. split; [|lia].
        split; [lia|]. split; [cbn; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia]. cbn [nth_error].
        unfold mrd. rewrite Z.add_0_r. rewrite (ZF Hk) by lia. reflexivity.
    + eapply rshadow_rep_ext; [apply rnr_shadow|]. exact (SH1 q r H Hk).
Qed.

Lemma rticks_ok_new_region : ticks_ok st -> ticks_ok st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact H. Qed.

Lemma rptrs_in_new_region (P : N -> Prop) : ptrs_in P st -> ptrs_in P st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact H. Qed.
End NEWREGION.



Section DROPREGION.
Variables (st : mstate) (m m' : mem) (rid : N) (r : region).
Let st' := drop_region rid st.
Hypothesis MR : rmrep st m.
Hypothesis Hr : (s_regions st) !! rid = Some r.
Hypothesis PT : ptrs_in (fun q => q <> rid) st.
Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < lr_lo r \/ r_base r + round_up_pg (r_len r) <= a) ->
  (RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x418 \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8
   \/ exists q rq, (s_regions st) !! q = Some rq /\ lr_lo rq <= a < r_base rq + round_up_pg (r_len rq)) ->
  m' (wa a) = m (wa a).

Lemma rdr_regions : s_regions st' = delete rid (s_regions st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rdr_lookup_inv q rq : (s_regions st') !! q = Some rq -> q <> rid /\ (s_regions st) !! q = Some rq.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. rewrite rdr_regions in H. destruct (N.eq_dec q rid) as [->|NE].
  - rewrite lookup_delete_eq in H. discriminate.
  - rewrite lookup_delete_ne in H by congruence. auto.
Qed.
Lemma rdr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite rdr_regions. rewrite lookup_delete_ne by congruence. reflexivity. Qed.
Lemma rdr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold conc, get_region. rewrite rdr_lookup_old by assumption. reflexivity. Qed.
Lemma rdr_shadow q : q <> rid -> get_shadow st' q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold get_shadow. unfold st', drop_region. cbn [s_shadow set_shadow set_regions]. rewrite lookup_delete_ne by congruence. reflexivity. Qed.

Lemma rmrep_drop_region : rmrep st' m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (Hconc : forall q, (fun q => q <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rdr_conc; exact Hq).
  destruct (WR rid r Hr) as (B0 & _ & RL0 & BC & RFr). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (OTHER : forall q rq, (s_regions st) !! q = Some rq -> q <> rid ->
            r_base rq + round_up_pg (r_len rq) <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= lr_lo rq)
    by (intros q rq Hq NE; exact (DJ q rq rid r Hq Hr NE)).
  split; [|split; [|split; [|split; [|split]]]].
  - 
    split; [exact RS|]. split; [|split; [|split]].
    + intros q rq Hq. destruct (rdr_lookup_inv q rq Hq) as [_ H]. exact (WR q rq H).
    + intros q1 r1 q2 r2 H1 H2 NE. destruct (rdr_lookup_inv _ _ H1) as [_ H1']. destruct (rdr_lookup_inv _ _ H2) as [_ H2']. exact (DJ _ _ _ _ H1' H2' NE).
    + intros a ar Ha. destruct (WA a ar Ha) as (ra & Hra & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
      exists ra. rewrite rdr_lookup_old by exact Pa. auto.
    + intros b gh Hb. destruct (WG b gh Hb) as (rb & Hrb & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
      exists rb. rewrite rdr_lookup_old by exact Pb. auto.
  - 
    eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl).
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x28000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x28000 \/ 0x5b000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    assert (AGC : agree_on m m' RLIBC 0x418).
    { intros a Ha. unfold RLIBC in Ha. apply AG; [lia| lia| right; left; unfold RLIBC; lia]. }
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x28000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x28000 \/ 0x5b000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|left; lia].
    + eapply rrw_cells_agree; [exact G2|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G3|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G4|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; left; lia].
    + eapply rrw_cells_agree; [exact G5|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; right; left; lia].
  - intros a ar Ha. cbn [s_areas drop_region set_shadow set_regions] in Ha.
    eapply (rarea_rep_extP st st' _ PT Hconc eq_refl); [exact Ha|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    assert (NE : fst a <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _); exact (proj1 (P9 a ar Ha))).
    pose proof (OTHER _ _ Hra NE). pose proof (lr_lo_ge r). pose proof (lr_lo_ge ra).
    assert (AGA : agree_on m m' (conc st a) 4096).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists (fst a), ra. split; [exact Hra|]. lia. }
    destruct (AR a ar Ha) as (A1 & A2 & A3). split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
    + intros k0 Hk0. eapply rrw_cells_agree; [apply A2; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AGA| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
  - intros b gh Hb. cbn [s_groups drop_region set_shadow set_regions] in Hb.
    eapply (rgroup_rep_extP st st' _ PT Hconc); [exact Hb|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    assert (NE : fst b <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10); exact (proj1 (P10 b gh Hb))).
    pose proof (OTHER _ _ Hrb NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rb Kb). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. intros a0 Ha0. cbn in Ha0. apply AG; [lia| lia|].
    right; right; right; right. exists (fst b), rb. split; [exact Hrb|]. lia.
  - intros q rq Hq Hk. destruct (rdr_lookup_inv q rq Hq) as [NE H].
    eapply rshadow_rep_ext; [apply rdr_shadow; exact NE|].
    destruct (WR q rq H) as (Bq & _ & _ & BCq & _). unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in BCq; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (OTHER _ _ H NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rq Hk).
    assert (AGR : agree_on m m' (r_base rq) (round_up_pg (r_len rq))).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists q, rq. split; [exact H|]. lia. }
    destruct (SH q rq H Hk) as [HWr HB]. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AGR| lia| lia].
Qed.

Lemma rticks_ok_drop_region : ticks_ok st -> ticks_ok st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [T1 T2]. split.
  - intros q sh u hl ch Hq Hu Hin. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T1 q sh u hl ch Hq Hu Hin).
  - intros q sh pg t Hq Hp. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T2 q sh pg t Hq Hp).
Qed.
End DROPREGION.



Lemma rmrep_put_group_new : forall st m b g ai r (w8 : byte),
  rmrep st m -> (s_groups st) !! b = None ->
  (s_regions st) !! (fst b) = Some r -> r_kind r = RKGroup -> 0 <= snd b -> snd b + 16 <= round_up_pg (r_len r) -> snd b mod 16 = 0 ->
  rw_cells psegs m (conc st b) [C8 (pw st (Some g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b g ai r w8 (WF & CX & GL & AR & GR & SH) Hb Hr Hk B0 B16 BA R Hw8.
  pose proof WF as (RS & WR & DJ & WA & WG).
  split; [|split; [exact CX|split; [exact GL|split; [exact AR|split; [|exact SH]]]]].
  - split; [exact RS|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists r. auto.
    + rewrite lookup_insert_ne in Hb' by congruence. exact (WG b' gh Hb').
  - intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists w8. cbn [g_meta g_active_idx]. split; [exact R| exact Hw8].
    + rewrite lookup_insert_ne in Hb' by congruence. exact (GR b' gh Hb').
Qed.




Lemma rmrep_set_mmap_counter : forall st m v,
  rmrep st m -> 0 <= v < 2^32 ->
  rmrep (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (RCTX + 12)) (le4 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m v MR Hv. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le4 (wz v)) as L4.
  pose proof (munch_write [(RCTX + 12, RCTX + 16)] m m (RCTX + 12) (le4 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L4; unfold RCTX; lia) ltac:(rewrite L4; cbn [inside]; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 12)) (le4 (wz v)) (wmono_refl psegs m)) as WM.
  eapply (rmrep_ctx_frameW st (upd_ctx (set_mmap_counter v) st) m _ _ MR MU WM); try reflexivity.
  - intros lo hi [E|[]]; inversion E; subst. unfold RCTX. lia.
  - left.
    pose proof (rw_cells_write psegs m RCTX (rctx_head_cells st) 12 (C4 (wz (c_mmap_counter (ctx st)))) (C4 (wz v)) X1 eq_refl eq_refl I) as W.
    replace (RCTX + Z.of_nat 12) with (RCTX + 12) in W by reflexivity.
    unfold rctx_head_cells, ctx in *. cbn [s_ctx upd_ctx set_mmap_counter c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
      c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
    cbn [cell_upd csize Nat.eqb Nat.sub cbytes] in W. exact W.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold actives, active, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_active]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold usages, usage, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_usage]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold unmap_seqs, unmap_seq, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_unmap_seq]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold bouncess, bounces, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_bounces]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_seq c_brk]. reflexivity.
Qed.
End WithCeiling0.
End RMallocKit_A2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.

Module RASlot_I.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RAllocSlot_iface.
Import ListNotations.
Local Open Scope Z_scope.

Notation RAREACH := (AREACH_from ref_reserved).
Notation RISTF := (@ISTF_g ref_reserved).
Notation RAMP_AS := (AMP_AS_g ref_reserved).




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
Lemma rimplT_steq {R} o (t1 t2 : Malloc.M R) s Q ms :
  steq t1 t2 -> rimplT o t1 s Q ms -> rimplT o t2 s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hs H. unfold rimplT, mrun, prun in *. eapply rimplM_membed_steq; [|exact H]. apply eruns_steq. exact Hs.
Qed.

Lemma rimplT_nat2 {X Y R} o (P : forall R', (X -> Y -> Malloc.M R') -> Malloc.M R' -> Malloc.M R')
      (k : X -> Y -> Malloc.M R) bail s (QS : option (X * Y) -> PState -> machine_state -> Prop) Q ms :
  steq (P R k bail) (sbind (P _ kS bS) (KF k bail)) ->
  rimplT o (P _ kS bS) s QS ms ->
  (forall x y s' ms', QS (Some (x, y)) s' ms' -> leaf_of o (P _ kS bS) (Some (x, y)) -> rimplT o (k x y) s' Q ms') ->
  (forall s' ms', QS None s' ms' -> leaf_of o (P _ kS bS) None -> rimplT o bail s' Q ms') ->
  rimplT o (P R k bail) s Q ms.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NAT H HK HB. eapply rimplT_steq; [apply steq_sym; exact NAT|].
  eapply rimplT_bind; [eapply rimplT_reach; exact H|].
  intros [[x y]|] s' ms' [HQ HL]; cbn [KF]; eauto.
Qed.

Definition ras_pre2 (st0 st : mstate) (sc req : Z) (fuel : nat) : Prop :=
  (exists LB, RAREACH st0 LB /\ IST st0 st) /\ ENTRY_REL st0 st /\ ALLC st
  /\ 0 <= sc < 48 /\ 0 <= req < 2^32 /\ req + 4 <= 16 * size_class sc.



Definition ras_post2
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
    /\ as_inv2 st0 st st1 sc idx
    /\ 0 <= c_mmap_counter (ctx st1) < 2^32
    /\ (idx = -1
        \/ (0 <= idx /\ exists g b r, active st1 sc = Some g /\ slot_ok st1 g b r idx req
              /\ (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx - 4 <= a
                           < r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx + get_stride (get_meta_rec st1 g) - 4 ->
                    rmalloc_fp st0 st1 lo (bv_unsigned sp) a)
              /\ (s_regions st0 = ∅ -> rdv pans_mem o st1 (fst b, snd b + (16 + get_stride (get_meta_rec st1 g) * idx) + -3) = 0))).

Lemma ras_post2_post : ras_post2 = ras_post as_inv2.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Definition ralloc_slot_stmt2 (fuel : nat) : Prop :=
  forall (R : Type) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st0 st : mstate) (lo sc req : Z) (errv : word),
  ras_pre2 st0 st sc req fuel ->
  rmrep st m -> ticks_ok st -> unk_agree st o m -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RAS_STACK sc ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  tp = Z_to_bv 64 RATP ->
  a0 = Z_to_bv 64 sc -> a1 = Z_to_bv 64 req ->
  (forall st1 idx s' ms',
     ras_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc o m st0 st s lo sc req st1 idx s' ms' ->
     rimplT o (k st1 idx) s' Q ms') ->
  rimplT o (alloc_slot full_lay fuel st sc req k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).

Lemma ralloc_slot_stmt2_all : (forall fuel, ralloc_slot_stmt2 fuel) -> ralloc_slot_stmt ras_pre2 as_inv2.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact H. Qed.


Lemma ralloc_slot_stmtL (fuel : nat) : ralloc_slot_stmt2 fuel ->
  forall (R : Type) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st0 st : mstate) (lo sc req : Z) (errv : word),
  ras_pre2 st0 st sc req fuel ->
  rmrep st m -> ticks_ok st -> unk_agree st o m -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RAS_STACK sc ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  tp = Z_to_bv 64 RATP ->
  a0 = Z_to_bv 64 sc -> a1 = Z_to_bv 64 req ->
  (forall st1 idx s' ms',
     ras_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc o m st0 st s lo sc req st1 idx s' ms' ->
     leaf_of o (alloc_slot full_lay fuel st sc req kS bS) (Some (st1, idx)) ->
     rimplT o (k st1 idx) s' Q ms') ->
  rimplT o (alloc_slot full_lay fuel st sc req k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros AS. intros until errv. intros PRE MR TK UA BL AUX ST CLO LO ER MI TP A0 A1 K.
  eapply (rimplT_nat2 o (fun R' k' b' => @alloc_slot R' full_lay fuel st sc req k' b') k bail s
            (fun r s' ms' => match r with
                             | Some (st1, idx) => ras_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc o m st0 st s lo sc req st1 idx s' ms'
                             | None => False end)).
  - apply alloc_slot_nat.
  - eapply AS; try eassumption. intros st1 idx s' ms' HP. apply rimplT_ret. apply evt_done. exact HP.
  - intros x y s' ms' HP HL. exact (K x y s' ms' HP HL).
  - intros s' ms' [].
Qed.


Lemma ralloc_meta_stmtL (am_pre : mstate -> Prop) : ralloc_meta_stmt am_pre ->
  forall (R : Type) (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : mstate) (lo : Z) (errv : word),
  am_pre st -> rmrep st m -> ticks_ok st -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RAM_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  tp = Z_to_bv 64 0x3a490 ->
  (forall st1 mo s' ms',
     ram_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m st1 mo s' ms' ->
     brk_link_ps st1 s' ->
     leaf_of o (alloc_meta st kS bS) (Some (st1, mo)) ->
     rimplT o (k st1 mo) s' Q ms') ->
  rimplT o (alloc_meta st k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros AM. intros until errv. intros PRE MR TK BL AUX ST CLO LO ER MI TP K.
  eapply (rimplT_nat2 o (fun R' k' b' => @alloc_meta R' st k' b') k bail s
            (fun r s' ms' => match r with
                             | Some (st1, mo) => ram_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m st1 mo s' ms' /\ brk_link_ps st1 s'
                             | None => False end)).
  - apply alloc_meta_nat.
  - eapply AM; try eassumption. intros st1 mo s' ms' HP HB. apply rimplT_ret. apply evt_done. split; assumption.
  - intros x y s' ms' [HP HB] HL. exact (K x y s' ms' HP HB HL).
  - intros s' ms' [].
Qed.
End WithCeiling0.
End RASlot_I.


Module RMallocKit_A3.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_free F_malloc_fast MallocTree MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2 MallocKit_A3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RMallocKit_B.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RMallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RMallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp.
Import ListNotations.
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
Lemma rmrep_set_bounce : forall st m i v,
  rmrep st m -> 0 <= i < 32 ->
  rmrep (set_bounce i v st) (write_to_mem m (wa (RCTX + 880 + i)) [b8 v]).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m i v MR Hi. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (munch_write [(RCTX + 880 + i, RCTX + 880 + i + 1)] m m (RCTX + 880 + i) [b8 v] (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(cbn; unfold RCTX; lia) ltac:(cbn; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 880 + i)) [b8 v] (wmono_refl psegs m)) as WM.
  eapply (rmrep_ctx_frameW st _ m _ _ MR MU WM); try reflexivity.
  - rctx_same.
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - right. split; [reflexivity| rctx_same].
  - left. rewrite bouncess_set by lia. replace (RCTX + 880 + i) with ((RCTX + 880) + i) by lia.
    apply (u8arr_write psegs m (RCTX + 880) (bouncess st) i (b8 v)); [exact X5| rewrite bouncess_length; lia].
  - right. split; [| rctx_same].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx c_seq c_brk set_bounces_map]. reflexivity.
Qed.



End WithCeiling0.
Ltac rraw_store_finish A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa, RCTX; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame psegs mX _ _ A bs') in FR; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold RCTX; cbn [cells_size csize Nat.add]; lia];
    apply (stk_write psegs mX _ _ A bs') in ST; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia];
    apply (munch_write _ _ mX A bs') in MU; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold RCTX; cbn [inside]; lia];
    apply (wmono_write psegs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv psegs mX |- _ =>
      apply (mem_inv_store psegs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa, RCTX; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.


Ltac rraw_store_finish0 A bs' MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa, RCTX; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (munch_write _ _ mX A bs') in MU; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold RCTX; cbn [inside]; lia];
    apply (wmono_write psegs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv psegs mX |- _ =>
      apply (mem_inv_store psegs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa, RCTX; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.



Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rconc_meta_inj : forall st m g q, rmrep st m -> meta_slot st g -> meta_slot st q ->
  conc st q = conc st g -> q = g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g q MR (a & ar & k & Ha & Hk & Eg) (a' & ar' & k' & Ha' & Hk' & Eqq) E.
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DJ & _).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & _).
  destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  assert (HQ : conc st q = conc st a' + (AREA_HDR + META_SIZE * k')) by (rewrite Eqq, conc_aadd by (rewrite Hra'; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  destruct (N.eq_dec (fst a') (fst a)) as [Ef|NEf].
  - rewrite Ef, Hra in Hra'. inversion Hra'; subst ra'.
    assert (snd a' = snd a /\ k' = k) as [E1 E2] by (Z.div_mod_to_equations; nia).
    rewrite Eqq, Eg. unfold aadd. rewrite Ef, E1, E2. reflexivity.
  - exfalso. pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra'). destruct (DJ (fst a') ra' (fst a) ra Hra' Hra NEf); lia.
Qed.

End WithCeiling1.
Ltac rmeta_close2 MRold MSq MUq WMq CH st' MRnew E1 E2 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : rmrep st' mX)
      by (eapply rmrep_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH];
          [ unfold meta_cells; unfold pw; cbn [oconc m_prev m_next m_mem m_avail m_freed meta_word m_last_idx m_freeable m_sizeclass m_maplen m_set_prev m_set_next];
            unfold wz; rewrite ?E1, ?E2; cbn [oconc]; reflexivity
          | reflexivity | first [ cbn [cells_wf cell_wf meta_cells ctx_head_cells ctx_tail_cells rctx_head_cells]; solve [repeat split] | cbn; tauto ]]);
    clear MUq WMq CH end.


Ltac rmchunk MR MSq CH :=
  pose proof (rmrep_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed] in CH;
  unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.

Section WithCeiling2. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rmrep_regroup : forall st m m' b gh g ai (w8' : byte),
  rmrep st m -> (s_groups st) !! b = Some gh ->
  (forall o, 0 <= o < 9 -> exists h, cell_read (get_shadow st (fst b)) (snd b + o) = Unknown h) ->
  munch [(conc st b, conc st b + 9)]%Z m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st b) [C8 (pw st (Some g)); C1 w8'] -> Z.land (bv_unsigned w8') 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' b gh g ai w8' MR Hb UNK MU WM RC Hw8.
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  destruct (rgroup_conc st b gh WF Hb) as (r & Hr & Cb & Kr & B0 & B16 & BA & RB0 & RC0).
  pose proof (rmrep_del_group st m b MR) as MR1.
  assert (MR2 : rmrep (del_group b st) m').
  { eapply (rmrep_transport_unowned _ _ _ _ MR1 MU WM). apply ivs_avoid_cons; [|apply ivs_avoid_nil].
    intros a Ha RF. destruct (WR (fst b) r Hr) as (_ & _ & _ & _ & RFr). destruct (rreserved_disjoint _ _ RFr) as (I1 & _ & I23 & I2).
    pose proof (round_up_pg_ge (r_len r)).
    destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b2 & gh2 & Hb2 & Rb2)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]].
    - unfold RCTX in R1. lia.
    - unfold RMLOCK in R2. lia.
    - unfold RNEED_LOCKS in R3. lia.
    - unfold RPAGE_SIZE in R4. lia.
    - change (s_areas (del_group b st)) with (s_areas st) in Hak. change (conc (del_group b st) ak) with (conc st ak) in Rak.
      destruct (rarea_conc st ak ar WF Hak) as (rga & Hra & Ca & Sa0 & Sa1 & _ & NK & _).
      assert (NE : fst ak <> fst b) by (intros E; rewrite E, Hr in Hra; inversion Hra; subst; congruence).
      pose proof (rarea_lr_lo st ak ar rga WF Hak Hra). destruct (DJ _ _ _ _ Hra Hr NE) as [D|D]; rewrite ?(lr_lo_group r Kr) in D; lia.
    - unfold del_group in Hb2. cbn [s_groups set_groups] in Hb2. change (conc (del_group b st) b2) with (conc st b2) in Rb2.
      destruct (decide (b2 = b)) as [->|NE2]; [rewrite lookup_delete_eq in Hb2; discriminate|].
      rewrite lookup_delete_ne in Hb2 by congruence.
      destruct (rgroup_conc st b2 gh2 WF Hb2) as (r2 & Hr2 & Cb2 & Kr2 & B20 & B216 & B2A & _).
      destruct (N.eq_dec (fst b2) (fst b)) as [E|NE].
      + rewrite E, Hr in Hr2. inversion Hr2; subst r2.
        assert (snd b2 <> snd b) by (intros E2; apply NE2; destruct b, b2; cbn in *; congruence).
        assert (snd b2 + 16 <= snd b \/ snd b + 16 <= snd b2) by (Z.div_mod_to_equations; lia). lia.
      + destruct (DJ _ _ _ _ Hr2 Hr NE) as [D|D]; rewrite ?(lr_lo_group r Kr), ?(lr_lo_group r2 Kr2) in D; lia.
    - change (s_regions (del_group b st)) with (s_regions st) in Hq. change (get_shadow (del_group b st) q) with (get_shadow st q) in Cq.
      destruct (N.eq_dec q (fst b)) as [->|NE].
      + rewrite Hr in Hq. inversion Hq; subst rq.
        destruct (UNK (a - r_base r - snd b) ltac:(lia)) as [h Hh]. replace (snd b + (a - r_base r - snd b)) with (a - r_base r) in Hh by lia.
        rewrite Hh in Cq. discriminate.
      + pose proof (lr_lo_group rq Kq). destruct (DJ _ _ _ _ Hq Hr NE) as [D|D]; rewrite ?(lr_lo_group r Kr) in D; lia.
    - unfold RGOT_SSP in R8. lia.
    - unfold RSSP_GUARD in R9. lia. }
  rewrite <- put_group_del.
  eapply (rmrep_put_group_new _ _ b _ ai r w8' MR2); [ | exact Hr | exact Kr | exact B0 | exact B16 | exact BA | exact RC | exact Hw8].
  unfold del_group. cbn [s_groups set_groups]. apply lookup_delete_eq.
Qed.

Lemma rmrep_set_group_ai : forall st m m' b g ai0 ai (w8' : byte),
  rmrep st m -> (s_groups st) !! b = Some (mkGhdr (Some g) ai0) ->
  (forall o, 0 <= o < 9 -> exists h, cell_read (get_shadow st (fst b)) (snd b + o) = Unknown h) ->
  munch [(conc st b, conc st b + 9)]%Z m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st b) [C8 (pw st (Some g)); C1 w8'] -> Z.land (bv_unsigned w8') 31 = Z.land ai 31 ->
  rmrep (set_group_active_idx b ai st) m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' b g ai0 ai w8' MR Hb UNK MU WM RC Hw8. rewrite (set_group_ai_eq st b _ ai Hb), put_group_del. cbn [g_meta].
  eapply rmrep_regroup; eauto.
Qed.


Lemma rmrep_ctr_byte_read : forall st m, rmrep st m -> 0 <= c_mmap_counter (ctx st) < 2^32 ->
  ov_read_bytes psegs m (wa (RCTX + 12)) 1 = Some [b8 (c_mmap_counter (ctx st) mod 256)].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m (_ & (HD & _) & _) CR.
  destruct HD as [[_ HB] _]. unfold rctx_head_cells in HB. cbn [cells_bytes cbytes app] in HB.
  rewrite (bytes_at_read psegs m RCTX _ 12 1 HB).
  all: try (rewrite ?app_length, ?length_le8, ?length_le4; change (Z.to_nat 12) with 12%nat; cbn; lia); try lia.
  change (Z.to_nat 12) with 12%nat.
  unfold le8, le4, word_to_le_bytes. cbn [Z_to_le_bytes app drop take].
  rewrite wz_unsigned by lia. apply (f_equal Some). apply (f_equal (fun x => [x])). unfold b8. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.
End WithCeiling2.
End RMallocKit_A3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_get_meta OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RMallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_mm_syscalls OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RMallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RF_ntf_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RAllocSlot_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RMallocKit_A3.

Module RASlot_W2.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocModel_B.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocModel_B.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W5 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0.ASlot_W6 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocModel_B.F_ntf_C. 
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_mm_syscalls.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_ntf_C.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require RF_malloc_small.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_get_meta OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RMallocKit_B2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RMallocKit_B3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_mm_syscalls OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RMallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RMalloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RF_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C.RF_ntf_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_ntf_C OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RF_malloc_small.RAllocSlot_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RMallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.  
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition rta_frame (junk : list byte) (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) : list cell :=
  [CB 48 junk; C8 rr_guard; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].  



Lemma ras_ret : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc (m0 m : word -> option byte) (W : list (Z * Z)) (junk : list byte) (st' : mstate) (lo : Z),
  rmrep st' m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk psegs m lo (bv_unsigned sp + -144) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 144 ->
  munch ((bv_unsigned sp - 144, bv_unsigned sp) :: W)%Z m0 m -> wmono psegs m0 m ->
  evt psegs (fun ms' => exists (a1' a2' : word) m',
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v a0 a1' a2' a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3 t4 t5 t6)
              F (ret_pc rav) fc None m' (seg_rom psegs)
      /\ munch ((bv_unsigned sp - 144, bv_unsigned sp) :: W)%Z m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp) /\ rmrep st' m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 RSSP_GUARD) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21cf0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until lo. intros MR' MI FR ST LO LOLE MU WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR' as (_ & _ & (_ & _ & _ & _ & GUARD) & _).
  unfold RSSP_GUARD, rta_frame, OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl psegs m) as WMs.
  
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  
  st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st' mX)
      by (eapply rmrep_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst; unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia]) end.
  clear MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. exact MR2.
Qed.



Section FIN.
Variables (st : mstate) (m : mem) (g : aptr) (mask : Z) (lo : Z).
Let G := conc st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis MASK : 0 < mask < 2^32.
Hypothesis CLO : alloc_ceiling <= lo.

Lemma rfin_walk :
  forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 gw : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc junk,
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned sp + -144) (rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk psegs m lo (bv_unsigned sp + -144) -> lo <= bv_unsigned sp - 144 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' a3' : word) m' k,
      0 <= k < 32 /\ lowbit mask = 2 ^ k /\
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz k) a1' a2' a3' a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3 t4 t5 t6)
              F (ret_pc rav) fc None m' (seg_rom psegs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ rmrep (upd_meta g (m_set_avail (mask - lowbit mask)) st) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 gw (wz (sxv mask)) a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 RSSP_GUARD) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21630) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until junk. intros HG FR ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_chunk_facts st m g MR MSL) as (CH & Gpos & GC & GI1 & GI2 & _). fold G in CH, Gpos, GC, GI1, GI2.
  unfold meta_cells in CH. rewrite <- HG in CH.
  destruct (lowbit_facts mask ltac:(lia)) as (k & Hk & LB).
  assert (P2 : 0 < 2 ^ k <= mask).
  { destruct (lowbit_nonzero mask ltac:(lia)) as (k' & Hk' & E & L). rewrite LB in E.
    apply Z.pow_inj_r in E; [|lia|lia|lia]. subst k'. split; [apply Z.pow_pos_nonneg; lia| exact L]. }
  assert (P32 : 2 ^ k < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  pose proof (sxv_range mask) as RA. pose proof (sxv_range (2 ^ k)) as RK.
  unfold rta_frame, RSSP_GUARD, OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  step. step. rewrite (Z.land_comm (bv_unsigned (wz (sxv mask)))). rewrite (negw_and_lowbit mask) by lia. rewrite LB.
  
  step. rewrite (wz_unsigned (sxv mask)), (wz_unsigned (sxv (2 ^ k))) by assumption. rewrite (swrap_word (sxv mask - sxv (2 ^ k))).
  
  pose proof (munch_refl [(G, G + 40)]%Z m) as MUg. pose proof (wmono_refl psegs m) as WMg.
  step.
  lazymatch goal with H : rw_cells psegs ?mc (bv_unsigned gw) ?cs |- _ =>
    apply (rw_cells_congr psegs mc (bv_unsigned gw) cs
             (meta_cells st (m_set_avail (mask - lowbit mask) (get_meta_rec st g)))) in H;
    [| unfold meta_cells; cbn [cells_bytes cbytes m_prev m_next m_mem m_avail m_freed m_set_avail]; rewrite LB, (le4_avail_sub mask (2 ^ k)) by lia; reflexivity
     | reflexivity | cbn; tauto ];
    rewrite HG in H;
    pose proof (rmrep_put_meta_frame st m mc g _ MR MSL MUg WMg H) as MR1; rewrite <- upd_meta_put in MR1; clear H MUg WMg
  end.
  
  step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?wz_unsigned in K0 by assumption. pose proof (proj1 (sxv_zero (2 ^ k) ltac:(lia)) K0). lia. }
  clear K0.
  
  step. step. rewrite (Z.land_comm (bv_unsigned (wz (sxv mask)))). rewrite (negw_and_lowbit mask) by lia. rewrite LB.
  step. step. change 125613361 with rDB32.
  step. step. step. rewrite (mul_srliw27_sxv k) by lia.
  pose proof (rdbi_range k) as DR.
  step. step. rewrite ?(unsigned_lit (rdbi k)) by lia.
  lazymatch goal with HI : mem_inv psegs ?mc |- _ => pose proof (rdebruijn_read mc k HI ltac:(lia)) as DBR; unfold RDEBRUIJN in DBR end.
  step. rewrite ?zxb_b8, ?(wz_unsigned k) by lia. clear DBR.
  
  step.
  rewrite ?LB in MR1.
  eapply evt_mono.
  { eapply (ras_ret sp gp tp t0 t1 t2 s0 s1 _ _ _ _ a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav F fc m _ _ junk _ lo);
      [exact MR1 | assumption | exact FR | exact ST | unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia | lia | exact MU | exact WM]. }
  cbv beta. intros ms' (a1' & a2' & m' & -> & MU' & WM' & MI' & ST' & MR').
  do 4 eexists. exists k. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.
End FIN.
End WithCeiling0.
End RASlot_W2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP.RASlot_W4.RASlot_W2.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.  
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section ENTRY.
Variables (st : mstate) (m : mem) (sc : Z) (lo : Z).
Hypothesis MR : rmrep st m.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis AMS : forall g, active st sc = Some g -> meta_slot st g.

Lemma ras_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  a0 = Z_to_bv 64 sc ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' : word) m' junk,
      ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 rr_guard a1' (pw st (active st sc)) a3 a4 a5 a6 a7
                   a1 s3 (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX + 80 + 8 * sc)) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (match active st sc with None => 0x21670 | Some _ => 0x214f4 end)) fc None m' (seg_rom psegs)
      /\ rw_cells psegs m' (bv_unsigned sp + -144) (rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ stk psegs m' lo (bv_unsigned sp + -144)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep st m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until fc. intros HA ST LO MI. subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR as (_ & _ & (_ & _ & _ & G4 & G5) & _). unfold wz in G4.
  unfold ralloc_slot_entry, RCTX, RMLOCK, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  
  step. carve_frame 144%nat ST. step. step. step. step. step. step. step. step. step. step. step.
  
  step. step. step. step. step. step. step. step. step. step.
  rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8.
  
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR1 : rmrep st mX) by (eapply (rmrep_transport_high st m mX); [exact MR| exact MU| exact WM| intros lo' hi' [E|[]]; inversion E; unfold OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia]) end.
  pose proof (rmrep_active_read st _ sc (wa (370576 + 80 + 8 * sc)) MR1 SC eq_refl) as RDA.
  step. clear RDA.
  
  step.
  replace (370568 + sc * 8 + 88) with (370576 + 80 + 8 * sc) by lia.
  replace (370568 + sc * 8) with (370568 + 8 * sc) by lia.
  lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -144) (CB 48 ?j :: _) |- _ => set (junk48 := j) in H; clearbody junk48; rename H into FR end.
  
  step. if_cases K; zify_cond K.
  - destruct (active st sc) as [g|] eqn:HA.
    { exfalso. pose proof (rmeta_slot_bounds st m g MR (AMS g eq_refl)) as (Gpos & GC & _).
      unfold pw, wz in K; cbn [oconc] in K. rewrite ?unsigned_lit in K by lia. lia. }
    apply evt_done. do 3 eexists. split; [reflexivity|]. split; [exact FR|].
    repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
  - destruct (active st sc) as [g|] eqn:HA.
    2:{ exfalso. apply K. reflexivity. }
    apply evt_done. do 3 eexists. split; [reflexivity|]. split; [exact FR|].
    repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
Qed.
End ENTRY.



Section T1.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis AVR : 0 <= m_avail mr < 2^32.
Hypothesis FRR : 0 <= m_freed mr < 2^32.


Definition rt1_regs (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX + 80 + 8 * sc))
      (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6.


Lemma rt1_fin_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr <> 0 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) (wz (sxv (m_avail mr))) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21630) fc None m (seg_rom psegs))
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x214f4) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RASlot_W4 ()) [] "p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2S1>Q10Q11Q17O1S1?O1S1@g006RS1Ag006kS1Bg007ES1Cg007cS1Dp,2mrO1g009<S1EO3S1FO1g009Zg00:oS1Gp,1mO2g00<Dp,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00>0S1Hg00>KS1IQ1Eg00>gp,2stp,1gO2S1JO2S1KQ1Hg00@=S1Lg00@YS1MQ1Jg00A6S1NQ12Q12Q12Q1<O1S1OO1O1S1PO1O2S1Qg00ATp,4CE__O1O2S1RQ1Hg00C3Q1LQ1QQ1NQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1O1O1S1SO1O1O1O1O1O2Q1LQ1NQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1<O1S1TO1S1UO1S1VO1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1JO2O2S1WQ1HQ1BQ1Cg00CMS1XQ1JQ1NQ14O1S1YO2Q1EO3S1Zg00CmQ1XQ1JQ1NQ1SO1O2Q1NQ12Q12Q12Q1;Q13O1O1S1[O1S1\O1S1]O1S1^O2S1_O2S1`O2S1aO2S1bO2Q1HQ1KQ1bg00DIS1cQ1Gg00E[S1dQ1BQ1df0g00FbS1eg00H5S1ffOfNfMfLfKfJfIg00IHS1gQ19p,2scO2S1hfHQ1gQ19p,1GO2S1ig00InS1jg00KGQ1Dp,2mrO1O1S1kO1S1lQ1ifEfDfCfBfAf@f?Q1gQ19g00LeO2S1mQ1gQ19Q1MQ1Mg00NHQ1NQ12Q1PO1O1S1nO2g00OeQ1NQ15O1p,2scO2S1oO2O2S1pQ1gQ19g00PBS1qO2S1rQ1gQ19Q1MQ1qQ1oO2O2S1sf>f=f<f;f:f9f8f7OOf6Q1gQ19Q1NQ12Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q1;Q12Q1;Q16O1O1O1S1tO1O1O1O1O1O1O1O1O1O1O1S1uO2S1vf5g00QaS1wQ1:O1S1xp,1mg00RCS1yQ1GO1O7O3i203ms'pB0120Q1eQ1ffNfMfLfKfJfIfHQ1hfGfFfEQ1ifDfCfBfAf@f?f>Q1mQ1pQ1rQ1sf=f<f;f:f9f8f7f6OOf5Q1gQ19Q1NQ12Q12Q1;Q12Q1;Q1;Q1;Q1;Q12Q12Q1tO1S1zO1O1O1O1O1S1{O1O1O1O1O1O2S1|f4Q1xp,1mQ1yQ1GO1O7O3f0Q1KQ1bQ1HQ1RQ1aQ1cQ1GQ1dQ1BQ1df0Q1eQ1ffSfRfQfPfOfNfMQ1hfLQ1iQ1lQ1ifIfHfGfFfEfDfCQ1mQ1pQ1rQ1sfBfAf@f?f>f=f<f;OOf:Q1vf9Q1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ1ffRfQfPfOfNfMfLQ1hfKfJfIQ1ifHfGfFfEfDfCfBQ1mQ1pQ1rQ1sfAf@f?f>f=f<f;f:OOf9Q1|f8Q1xp,1mQ1yQ1GO1O7O3f0Q1RQ1aQ1HQ1WQ1`Q1cQ1GQ1dQ1BQ1df0Q1eQ1ffWfVfUfTfSfRfQQ1hfPQ1iQ1lQ1ifMfLfKfJfIfHfGQ1mQ1pQ1rQ1sfFfEfDfCfBfAf@f?OOf>Q1vf=Q1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ1ffVfUfTfSfRfQfPQ1hfOfNfMQ1ifLfKfJfIfHfGfFQ1mQ1pQ1rQ1sfEfDfCfBfAf@f?f>OOf=Q1|f<Q1xp,1mQ1yQ1GO1O7O3f0Q1WQ1`Q1HQ1ZQ1_Q1cQ1GQ1dQ1BQ1df0Q1eQ1ff[fZfYfXfWfVfUQ1hfTQ1iQ1lQ1ifQfPfOfNfMfLfKQ1mQ1pQ1rQ1sfJfIfHfGfFfEfDfCOOfBQ1vfAQ1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ1ffZfYfXfWfVfUfTQ1hfSfRfQQ1ifPfOfNfMfLfKfJQ1mQ1pQ1rQ1sfIfHfGfFfEfDfCfBOOfAQ1|f@Q1xp,1mQ1yQ1GO1O7O3f0Q1ZQ1_g00S`p,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00UIQ1Gp,1mQ1Jg00V`p,2stg00XAp,2stp,1gO2O2O4g00Y_p,4CE__Q1Dp,2mrO1O2Q1HQ1LQ1EQ1kO2Q1IQ1kg00[CS1}Q1NQ12Q13O1O1S1~Q1NQ18O1S20O2S21O2O2g00[`Q1GQ1dQ1BQ1df0Q1eQ1ff`f_f^f]f\f[fZQ1hfYQ1iQ1lQ1ifVfUfTfSfRfQfPQ1gQ19Q1NQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1VO1O1O1O1S22O1O1O1O1O1O1O1O1O1O1O2S23Q1gQ19Q1MQ1MQ1NQ12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q22O1O1S24O1O1S25O1O1O1O1O1O1Q1nO2Q1oO2O2S26Q1gQ19Q1NQ12Q12Q12Q1;Q12Q25O1O1O1O1O1O1S27O2S28Q1gQ19Q1MQ27Q1oO2O2S29fOfNfMfLfKfJfIfHOOfGQ1vfFQ1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ1ff_f^f]f\f[fZfYQ1hfXfWfVQ1ifUfTfSfRfQfPfOQ23Q26Q28Q29fNfMfLfKfJfIfHfGOOS2:fFQ1|fEQ1xp,1mQ1yQ1GO1O7S2;Q1eg00]7S2<Q1=Q1:g00]gS2=Q1=Q1NQ1TO1S2>g00^JS2?Q1=Q1NQ1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q12Q1]O1S2@O1O1O1O1S2AO1O1O1O1O1O1O1O1S2BO1O2O3S2Cg00_=S2DQ1gQ19Q1Dp,2mrO1O2S2EO1S2Fg00`OS2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:g00a<Q1:O1S2Hg00aiS2IQ1:fGO2Q2HO4Q2IQ1:fSO2S2JQ2HO4Q2IQ1:fYO2S2KQ2GQ1:Q2HQ2IQ1:Q29O2Q2HO4S2LO4S2MQ2IQ1:f]O2S2NQ2GQ1:Q2GQ1:Q2HQ2IQ1:fOO2Q2HO4S2OQ2IQ1:fVO2S2PQ2GQ1:Q2HQ2IQ1:fKO2Q2HO4S2QO4O4Q2IQ1:f_O2S2RQ2GQ1:Q2GQ1:Q2GQ1:Q2HQ2IQ1:fQO2Q2HO4S2SQ2IQ1:fXO2S2TQ2GQ1:Q2HQ2IQ1:fMO2Q2HO4S2UO4S2VQ2IQ1:f[O2S2WQ2GQ1:Q2GQ1:Q2HQ2IQ1:Q1gQ19Q1MQ1NQ12Q12Q12Q12Q12Q1;Q1;Q24O1O1O1O1O1O1O1O1Q1oO2O2O2Q2HO4S2XQ2IQ1:fUO2S2YQ2GQ1:Q2HQ2IQ1:fIO2Q2HO4S2ZO4O4S2[O4Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2IQ1:fRO2Q2HO4S2\Q2IQ1:Q1hO2S2]Q2GQ1:Q2HQ2IQ1:fNO2Q2HO4S2^O4Q2IQ1:f\O2S2_Q2GQ1:Q2GQ1:Q2HQ2IQ1:Q23O2Q2HO4S2`Q2IQ1:Q1iO2S2aQ2GQ1:Q2HQ2IQ1:fJO2Q2HO4S2bO4O4Q2IQ1:f^O2S2cQ2GQ1:Q2GQ1:Q2GQ1:Q2HQ2IQ1:fPO2Q2HO4S2dQ2IQ1:fWO2S2eQ2GQ1:Q2HQ2IQ1:fLO2Q2HO4S2fO4S2gQ2IQ1:fZO2S2hQ2GQ1:Q2GQ1:Q2HQ2IQ1:Q28O2Q2HO4S2iQ2IQ1:fTO2S2jQ2GQ1:Q2HQ2IQ1:fHO2Q2HO4S2kO4O4O4S2lO4O5fFQ1gQ19Q1NQ12Q12Q12Q1;Q1{O1S2mO1O1O1O1S2nO2S2ofEQ1xp,1mQ1yQ1GO1O7S2pg00bKQ1Bg00bfS2qQ1:O1S2rg00cHQ2;O1Q1xO3Q1Bg00dNS2sQ1dO1g00eVQ1GQ2;O2S2tg00fRS2uQ1dQ2pO2S2vO3g00gZS2wQ2rQ1xO2g00h4S2xQ2sQ1dO1g00hRQ1yQ1GO1g00inQ1Gg00kIQ1gQ19Q1YO2S2yg00l0g00l\g00mHS2zQ2CQ2=Q1=Q1NQ1\O1S2{Q2?Q1=Q1NQ2AO1O2O3Q2=Q11Q1\O1S2|Q1^Q2?Q2|Q1^O2O3S2}O5S2~g00mhS30Q2:fFQ1|fEQ1xO5O3p,1mO3O2Q2sQ1dO1Q1BQ2sQ1dO1f0Q2uQ1dQ1eQ2<Q1=Q1:Q2CQ2FQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2kQ2jQ2HO4Q2hQ2LO4S31Q2cQ2gO4Q2IQ1:f`O2S32Q2GQ1:Q2GQ1:Q2\Q2KQ2^O4S33Q2_Q2GQ1:Q2XQ2PQ2bO4O4S34O4Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2JQ2HO4S35Q2]Q2OO4Q2NQ2GQ1:Q2`Q2aQ2QO4O4S36Q2RQ2GQ1:Q2VQ2WQ2GQ1:Q2iQ2YQ2ZO4S37O4O4S38O4S39O5fGQ2ofFQ1xp,1mQ1yQ1GO1O7O2S3:O3i211mpB0121Q2xQ1:g00nQQ1ig00omQ2|Q2}O2S3;O2Q1:Q1BQ2sQ1dO1Q2sg010US3<g0115S3=Q1:Q2qQ10Q11Q15O1O1S3>O1pB1000S3?O2S3@Q2sQ1dO1Q2qg011^S3AQ3>O1S3BQ2sQ3@O1S3Cg012>S3DQ1Gp,1mf0g013CS3EQ3EQ3EQ3Eg013bO1O1O1O1S3FO4S3GQ2uQ3@g014AS3HQ3=Q3?Q30Q2<Q1=Q1:Q2Cg014aS3IQ1?Q19g015LS3JQ19g0165S3KQ1?g016SS3Lf0O1O4O3S3MQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2ZQ2YQ2HO4Q2WQ2LO4S3NQ2RQ2VO4S3OQ2IQ1:faO2S3PQ2GQ1:Q2GQ1:Q35Q2hQ2OO4S3QQ2NQ2GQ1:Q2GQ1:Q2HQ2IQ1:Q26O2Q2HO4Q2eQ2QO4O4O4Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2jQ2HO4S3RQ2]Q2dO4Q2cQ2GQ1:Q2`Q2aQ2fO4O4S3SQ32Q2GQ1:Q33Q2_Q2GQ1:Q2iQ2PQ2bO4S3TO4O4S3UO4O5S3VfHg017SS3WQ19Q1|Q2yO3fGQ1xO5p,1mO4O2g0188S3XQ3Cg018XS3YQ1Gf0Q3FO3g019`S3ZQ3@O1S3[g01:hS3\Q3@O1S3]n0100000020000S3^i221xi232bsn10112200021112301Q3<Q3=Q3?Q2sQ1dO1f0Q2uQ1dQ1eQ3=Q1>f1f4i241ci256c_regsi267c_fregsi274c_pci286c_fcsri296c_resvn01124000150125126127128129Q3=Q1>f1f3n01124000150125126127128129Q3=Q1:f1f2n01124000150125126127128129Q3=Q1@f1f1n01124000150125126127128129Q3=Q2rf1f0n01124000150125126127128129f0Q1yQ1GO1O7O2i2:6resulti2;2m'n200112:00012112412;S3_Q3\Q1dO1Q3ZQ1dO1i2<1rn10112<00031112:0000Q3:O3i2=1bpB012=Q2xQ1:Q1gQ19Q1Mp,1GQ3;O2O2Q1:Q1BQ2sQ1dO1Q2sQ3@Q2sQ1dO1Q2qQ3BQ3CQ3GQ2uQ3@Q3HQ3=Q3?Q30Q3VfHQ2ofGQ1xO5p,1mO4O2Q3^n10112200021112301Q3_Q3\Q1dO1Q3ZQ1dO1n10112<00031112:0000Q3:O3pB012=Q2xQ2qQ3BO1S3`Q2IQ3Bg01<0g01=FS3aQ2EO1S3bO1O2Q3`Q1BQ2sQ1dO1Q2sQ3@Q2sQ1dO1Q2qQ3BQ3Cf0Q2uQ3@Q3HQ3=Q3?Q30Q2<Q1=Q1:Q2CQ3MQ2GQ1:Q2GQ1:Q3OQ3PQ2GQ1:Q3QQ2NQ2GQ1:Q2XQ2eQ2QO4O4S3cO4Q1xQ3UO4O5fHQ2ofGQ1xO5p,1mO4O2Q3XQ3CQ3YQ1GQ1gQ19Q1Mp,1GQ1^O2O2S3dQ3FO3Q3[Q3]n0100000020000n10112200021112301Q3_Q3\Q1dO1Q3ZQ1dO1n10112<00031112:0000Q3:O3i2>1opB012>Q2xQ1:Q2FQ1:Q1BQ2sQ1dO1Q2uQ1dQ1eQ2<Q1=Q1:Q2Cf0Q39O5fGQ2ofFQ1xp,1mQ1yQ1GO1O7O2Q3:O3pB012=Q2wQ2sQ1dO1Q2vO2Q3IQ1?Q19Q3JQ19Q3KQ1?Q3Lg01>\Q2EO1O1O4O3g01?mQ2EO1O6Q3DQ1Gp,1mQ3dQ3FO4g01AKQ1Gp,1mp,1Gg01BjS3eg01CJS3fg01D`S3gQ1gQ19g01F6S3hp,2stg01GMp,2mrO1O2O2O1Q3eQ3fQ3gQ1gQ19Q3hp,2stg01Hep,2mrO1O2O2O1Q3eQ3fQ3gQ1gQ19Q3hp,2stg01J=p,2mrO1O2O2O1Q3eQ3fQ3bQ3eQ3fQ3aQ1gQ19g01KTp,2mrO1O2O1Q3eQ3fQ3gQ1gQ19g01Lmp,2mrO1O2O1g01NMS3iQ3fO1O3O3O3O3O3O3S3jQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3EQ3FO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3kQ3bQ3FQ3df1Q2wQ2qQ3fO1Q2IQ3fQ3bO2S3lO2Q1BQ2qQ3fO1g01NmQ3jQ3kO2Q3lO3eQ2wg01PDS3mQ3FO2Q1BQ3mQ3Fg01PcQ3bO1O3eQ2wQ1:g01R8Q1Mp,1Gg01SHQ3kO1O2O1S3nO2Q1BQ1:Q3dQ3nO3eO<O6Q1gQ19Q1Mg01ShS3oQ19Q1iO2S3pQ3;O2O2g01TRS3qp,1GQ3;O2O6Q3WQ19Q1iQ3IQ2|Q19Q2}O3O3g01V5Q1iQ2|Q2}O3O6Q2tg01WTQ1GQ2:fFQ1|fEQ1xp,1mQ1yQ1GO1Q2=Q1?Q1NQ1;Q1;Q12Q12Q12Q12Q12Q2BO1O1O1O1O1O1O1O1S3rQ2?Q1?Q3rO2O3S3sQ2~Q1YQ2wQ2qQ1@O1S3tQ2IQ1@Q3sO2S3uO2Q1BQ3tg01XmS3vQ1GQ1|O2Q3uO3dQ2wQ3Xg01YoS3wO2S3xQ1BQ3Xg01ZOS3yQ3sO1Q3wO3dQ2wQ2qQ3<g01[OS3zQ1CO2S3{O1S3|Q2IQ3{Q3HQ3zQ1CQ2~Q1YO4O2S3}O2Q1BQ3|g01\;S3~Q3sO1Q3}O3dO>O6O4Q2xQ1:Q1lQ1:Q1cQ1GQ1dQ1BQ1df0Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q3NQ2RQ2GQ1:Q2SQ2IQ1:Q1lO2S40Q2UO4O4Q3PQ3cO4Q1xQ2GQ1:Q3SQ32Q2GQ1:Q2GQ1:Q2\Q2aQ2^O4Q2_Q3TO4O4O4fHQ1vfGQ1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q31Q2cQ2GQ1:Q2dQ2IQ1:f0O2S41Q2fO4O4Q32Q34O4Q1xQ38O4fGQ2ofFQ1xp,1mQ1yQ1GO1O7O3pB012=g01\lS42Q1GQ1dQ1BQ1df0Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q31Q2cQ2GQ1:Q2dQ40Q2fO4O4Q32Q34O4S43Q1xQ2GQ1:Q36Q2RQ2GQ1:Q2GQ1:Q2SQ2aQ2UO4Q2WQ37O4O4O4fGQ1vfFQ1xp,1mQ1yQ1GO1O7O3pB0120Q2GQ1:Q2GQ1:Q2GQ1:Q2MQ2NQ2GQ1:Q2OQ40Q2QO4O4Q2RQ2[O4Q1xQ2lO4S44fFQ2ofEQ1xp,1mQ1yQ1GO1Q2=Q1?Q1NQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1UO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S45Q2?Q1?Q45O2O3S46g01^Jg01_6Q2=Q1=Q2>Q2?Q1=Q2>O2O3Q2=Q1=Q1EQ2?Q1=Q1EO2O3Q2=Q11Q1;Q1[O1O1S47Q2{Q2?Q47Q2{O2O3S48O4S49Q1YQ1eQ44fFQ3XQ1:g01_hS4:Q19Q1lQ1gQ19Q1EO2S4;O3S4<Q1gQ19Q1NQ12Q12Q1;Q12Q12Q12Q12Q12Q1;Q1zO1O1O1O1O1O1S4=O1O1O1O1S4>O2S4?Q1gQ19Q1NQ12Q12Q1;Q2mO1O1O1O1S4@O2S4An0100000020000S4BfEQ1xp,1mQ1yQ1GO1O7Q2wQ3tQ2IQ1@Q46O2S4CO2Q1BQ3tQ3vQ1GQ2oO2Q4CO3dQ3xQ1BQ3XQ3yQ46O1Q3wO3dQ2wQ3|Q2IQ3{Q3HQ3zQ1CQ49Q1YO4O2S4DO2Q1BQ3|Q3~Q46O1Q4DO3dg01`US4EQ1:Q2uQ1dQ1eQ2GQ1:Q43Q1xQ38O4fGf0fFQ1xp,1mQ1yQ1GO1O7O2i2?1ypB012?Q3XQ1:Q4:Q19Q1lg01b0O3Q3WQ19Q2oQ3IQ47Q19Q48O3O3Q3WQ19Q2oQ2yO3n0100000020101Q4Bg01bUQ4<Q2nQ4>Q4@Q1YQ47Q48Q2wQ1CQ4>O2Q2wQ1CQ4@O2O9O4Q4<Q3XQ2wQ3Xf0O2Q1BQ3XQ4<f0O3S4FQ3XQ4FQ1cQ1GQ1dQ1BQ1df0Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2fQ2TQ2HO4Q2cQ2LO4Q2IQ1:fbO2S4GQ2GQ1:Q3RQ40Q2dO4O4Q2IQ1:fdO2S4HQ2GQ1:Q2GQ1:Q2GQ1:Q2HQ2PQ2HO4S4IQ2NQ2\O4Q32Q2GQ1:Q2XQ2hQ2^O4O4O4Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2eQ2HO4S4JQ2]Q35O4Q3PQ2GQ1:Q2`Q2aQ2OO4O4Q2IQ1:fcO2S4KQ2GQ1:Q2GQ1:Q2GQ1:Q2HQ2YQ2HO4S4LQ2aQ2SO4Q2RQ2GQ1:Q2iQ2KQ2UO4O4O4O4fKQ1vfJQ1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2QQ2eQ2HO4Q2NQ2LO4Q3PQ2GQ1:Q35Q40Q2OO4O4Q4KQ2GQ1:Q2GQ1:Q4LQ2_Q2SO4Q2RQ2GQ1:Q2XQ2KQ2UO4O4O4Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q4IQ2]Q2\O4Q32Q2GQ1:Q2`Q2aQ2^O4O4Q4GQ2GQ1:Q2GQ1:Q3RQ2WQ2dO4Q2cQ2GQ1:Q2iQ2TQ2fO4O4O4O4fJQ3XQ1:f1Q4?Q4An0100000020000fIQ1xp,1mQ1yQ1GO1O7O3i2@1KpB112@f1Q1BQ3XQ4<Q2zO3Q2wQ1CQ1EO2Q1BQ1CQ1EQ3oQ19Q4;O2S4MO3S4NdS4OQ4NQ2xQ1CQ4MQ1CQ1BQ3Xg01d4S4PQ3oQ19Q1lO2S4Qf0O2S4RQ2zO3i2A1zpB012Af1Q1Ef0O6Q1BQ3XQ4PQ4QQ1EO2S4SQ2zO3Q1CQ1CQ1HQ1BQ3XQ4Pf1f0O2S4TQ2zO3Q1BQ1Cf2f1O3S4UpB1000S4VQ1BQ1Cf1f0O3S4WQ1BQ3XQ4Pf2f1O2S4XQ2zO3S4YpB1000Q4YQ1BQ1Cf3f2O3S4ZpB1000g01dQf1f0O2f1n2001000000120000000pB0121i2B1npB012BQ1CQ1CQ4VpB1121pB112Bf0Q4QQ1Ef1O3S4[Q1BQ1CQ4QQ1EO3S4\g01e1S4]Q1CQ4QQ1CQ1BQ1Cf0Q1EO3S4^pB012Af0Q1kg01eMp,4CE__Q1kQ2wQ1CQ1JO2Q1BQ1Cp,1GQ1JO3S4_eS4`Q4_g01foS4aQ1~Q1NQ17O1S4bO2S4cQ1IQ1EQ1~O2S4dQ1LQ1EQ4bO2Q1IQ1EQ1}Q1~Q4bO2S4eO2pB1000pB1000S4fQ1LQ1EQ1~O2S4gg01gWS4hg01h3S4iQ1~Q4bf1O3pB0000i2C2HapB012CS4jQ4gQ4hQ1LQ1EQ4eO2pB1000pB112CS4kQ4aQ1~Q20O2S4lQ4dQ1LQ1EQ20O2Q1IQ1EQ21O2pB1000pB1000S4mQ4gQ4hQ4iQ1~Q20f1O3pB0000pB012CS4nQ4gQ4hQ1LQ1EQ21O2pB1000pB112CS4oQ1CQ3ig01hWS4pO1Q3AQ4pO1g01iCQ1Cf1O2S4qg01iaS4rQ1CO1g01j?S4sg01jcS4tQ1CO1g01kNS4ug01kmS4vQ4vg01lMS4wg01lmS4xQ4tQ1CO1Q4uQ4vQ4vQ4wg01mQS4yQ4tQ1CO1Q4uQ4vQ4vQ4wg01n5S4zQ1Cg01n`S4{Q1CQ1EO2g01oCg01ojQ1CQ13O2S4|O4g020MS4}O7S4~Q4yQ4tQ1CO1Q4uQ4vQ4vQ4wQ4zQ1CQ4|g020mS50g021TS51Q1CQ4{Q1CQ1~O2S52Q19O3O4Q4}O7O7S53Q1wQ4vO1Q53O8g0227Q4tQ1CO1Q4wO2S54g022Yf0f2Q2wQ3XQ2zO2Q1BQ3Xg023Kf0f2O2Q2zO3dg0247Q1CQ1Ef1O3O4S55i2D4__ffpB212Di2E8__varmappB212Ei2F5__witpB212Fi2G4__x1pB012GQ1CQ1HQ1LQ1Ef0O2S56Q1If0Q21O2O2Q1HQ1LQ1Ef1O2Q1If1Q21O2O2S57pB1000pB112Gf0Q1kf=O2i2H7__arithpB212Hi2I7__sat12pB212Ii2J7__sat13pB212Ji2K7__sat14pB212Ki2L7__sat15pB212Li2M5heq_GpB212MO3S58O6Q1BQ1CQ1kQ1EO3S59g024VQ1cQ1GQ1dQ1BQ1df0Q1eQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2dQ2_Q2HO4Q4GQ2LO4Q2IQ1:ffO2S5:Q2GQ1:Q2GQ1:Q2HQ2TQ2HO4S5;Q40Q3RO4O4Q2IQ1:fhO2Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2hQ2HO4S5<Q3PQ4IO4Q4HQ2GQ1:Q2XQ2cQ2\O4O4O4S5=Q1xQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2WQ2HO4Q2]Q4JO4Q2IQ1:feO2S5>Q2GQ1:Q2`Q2aQ35O4O4S5?Q2IQ1:fgO2S5@Q2GQ1:Q2GQ1:Q2GQ1:Q2HQ2KQ2HO4S5AQ2aQ4LO4Q4KQ2GQ1:Q2iQ2NQ2SO4S5BO4O4O4S5CfOQ1vfNQ1xp,1mQ1yQ1GO1O7O3pB0120S5DQ1eQ2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2GQ1:Q2OQ2WQ2HO4Q3PQ2LO4Q5>Q2GQ1:Q4JQ40Q35O4O4Q5@Q2GQ1:Q2GQ1:Q5AQ32Q4LO4Q4KQ2GQ1:Q2XQ2NQ2SO4O4O4S5EQ1xQ2GQ1:Q2GQ1:Q2GQ1:Q5<Q2]Q4IO4Q4HQ2GQ1:Q2`Q2aQ2\O4O4S5FQ5:Q2GQ1:Q2GQ1:Q5;Q2RQ3RO4Q4GQ2GQ1:Q2iQ2_Q2dO4S5GO4O4O4S5HfNQ4?fMQ1xp,1mQ1yQ1GO1O7O3fLg0255Q59Q1FpB1000Q1FQ59pB1000g025Pp,4CE__Q1Dp,2mrO1p,3AVRO3f0O4O1O2pB212@pB212@i2N1HpB212NpB212@pB212NpB012@Q1BQ3XQ4<Q3wO3Q4OQ4NQ2xQ1CQ4MQ1CQ1BQ3XQ4RQ3wO3pB012Af1Q1Ef0O6Q1BQ3XQ4SQ3wO3Q1CQ1CQ1HQ1BQ3XQ4TQ3wO3Q1AQ4UO1pB1000S5IQ1AQ4WO1Q1BQ3XQ4XQ3wO3S5JpB1000Q5JQ1AQ4ZO1pB1000g0273f1f0O2f1n2001000000120000000pB012?pB0122Q1CQ1CQ5IpB112?pB1122Q4[Q1AQ4\O1Q4]Q1CQ4QQ1CQ1AQ4^O1pB012Af0Q1kQ58O6Q1AQ59O1Q42Q1GQ5DQ5HfNQ4AfMQ1xp,1mQ1yQ1GO1Q2=Q1?Q1NQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q2@O1O1O1O1O1O1S5KO1O1O1O1O1O1O1O1S5LQ2?Q1?Q5LO2O3S5Mg027Tg028@S5NQ2=Q1=Q1NQ1OO1Q2?Q1=Q1NQ5KO1O2O3Q2=Q1=Q2{Q2?Q1=Q2{O2O3Q2=Q2|Q1EQ2?Q2|Q1EO2O3S5OO4S5PQ1YQ1eQ2GQ1:Q5EQ1xQ2GQ1:Q5FQ5:Q2GQ1:Q2GQ1:Q5;Q2aQ3RO4Q4GQ5GO4O4O4S5QfNQ1gQ19Q1NQ12Q12Q12Q4=O1O1O1O1S5RO2S5SfMQ1xp,1mQ1yQ1GO1O7Q2wQ3tQ2IQ1@Q5MO2S5TO2Q1BQ3tQ3vQ1GQ4AO2Q5TO3dQ3xQ1BQ3XQ3yQ5MO1Q3wO3dQ2wQ3|Q2IQ3{Q3HQ3zQ1CQ5PQ1YO4O2S5UO2Q1BQ3|Q3~Q5MO1Q5UO3dg028lQ1:Q1:Q2uQ1dQ1eQ2GQ1:Q5=Q1xQ2GQ1:Q5?Q5@Q2GQ1:Q2GQ1:Q5AQ41Q4LO4Q4KQ5BO4O4O4fOQ5SfNQ1xp,1mQ1yQ1GO1O7O2i2O1tpB012Og02:GQ5NQ1iQ3IQ2|Q19Q5OO3O3S5VQ1ig02:oS5WQ1:Q5VQ1gQ19Q1Mp,1GQ1EO2S5XO2S5YQ1iQ5WQ1:Q5VQ1gQ19Q1MQ3pQ1EO2O2Q5Yg02;MQ1iQ2|Q5OO3Q3qp,1GQ1EO2O6g02<kQ1CQ1:Q1gQ19O1Q5Xp,1Gg02=Hp,1GO1O6O6O5Q42Q1GQ5DQ5QfNQ5SfMQ1xp,1mQ1yQ1GO1Q2=Q1?Q1NQ1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q14O1O1O1O1O1O1S5ZO1O1O1O1O1O1O1O1O1O1O1O1O1S5[O1O1O1O1O1O1O1O1S5\Q2?Q1?Q5\O2O3S5]g02=iQ2=Q1=Q1EQ2?Q1=Q1NQ5[O1O2O3Q2=Q11Q1;Q1OO1O1S5^Q1NQ5ZO1S5_Q2?Q5^Q5_O2O3S5`O2S5aQ1YQ1eQ5QfNQ1vfMQ1xp,1mQ1yQ1GO1O7S5bQ2wQ3tQ2IQ1@Q5]O2S5cO2Q1BQ3tQ3vQ1GQ5SO2Q5cO3dQ3xQ1BQ3XQ3yQ5]O1Q3wO3dQ2wQ3|Q2IQ3{Q3HQ3zQ1CQ5aQ1YO4O2S5dO2Q1BQ3|Q3~Q5]O1Q5dO3dQ4EQ1:Q2uQ1dQ1eQ5CfOf0fNQ1xp,1mQ1yQ1GO1O7O2pB012?Q3WQ19Q5SQ3IQ5^Q19Q5`O3O3Q1vg02>UQ5RQ1uQ5^Q5`Q2wQ1CQ1uO2O5O4g02?oQ1GQ5DQ5bQ2wQ1dQ5bO2O4OBOBpB212@pB212@pB212NpB212@pB212NpB012@n0112=01020101f0O1pB212@pB212=OBQ2DQ1jQ1Dp,2mrO1O1O1g02AFp,4CE__Q1Dp,2mrO1Q4`Q4_Q4cQ4fQ4jQ4kQ4lQ4mQ4nQ4oQ1CQ3iQ4pO1Q3AQ4pO1Q4qQ4rQ1CO1Q4sQ4tQ1CO1Q4uQ4vQ4vQ4wQ4xQ4tQ1CO1Q4uQ4vQ4vQ4wQ4~Q4yQ4tQ1CO1Q4uQ4vQ4vQ4wQ4zQ1CQ4|Q50Q51Q1CQ52Q1?O3O4Q4}O7O7Q1wQ4vO1Q53O8Q54Q55pB212DpB212EpB212FpB012GQ1CQ1HQ56Q1If0Q4eO2O2Q57pB1000pB112Gf0Q1Dp,2mrO1p,3AVRO2pB212HpB212IpB212JpB212KpB212LpB212MO3O6O6i2P2RApB212Pi2Q2CHpB212QQ1cQ1GQ1dQ1BQ1df0Q1eQ1ff^f]f\f[fZfYfXQ1hfWQ1iQ1lQ1ifTfSfRfQfPfOfNQ1mQ1pQ1rQ1sfMfLfKfJfIfHfGfFOOfEQ1vfDQ1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ1ff]f\f[fZfYfXfWQ1hfVfUfTQ1ifSfRfQfPfOfNfMQ1mQ1pQ1rQ1sfLfKfJfIfHfGfFfEOOfDQ1|fCQ1xp,1mQ1yQ1GO1O7O3ei2R3_H0pB012Ri2S2_HpB012Sf1f0O2n2001000010121000000pB012Ni2T2GIpB012Tf1f0O2n2111000010121000000pB012Ni2U2GCpB012Uf1f0O2n2011000010121000000pB012Ni2V4GpospB012Vf1f0O2n2011000010121000000pB212NQ1cQ1GQ1dQ1BQ1df0Q1eg02BlS5efMfLfKfJfIfHfGfFQ1iQ1lQ1ifCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OJf4Q1vf3Q1xp,1mQ1yQ1GO1O7O3pB0120Q1eQ5efLfKfJfIfHfGfFfEfDfCQ1ifBfAf@f?f>f=f<f;f:f9f8f7f6f5f4OJf3Q1|f2Q1xp,1mQ1yQ1GO1O7O3ei2W2MIpB012Wi2X4AVNZpB012Xi2Y2fcpB012Yi2Z1FpB012Zi2[2t6pB012[i2\2t5pB012\i2]2t4pB012]i2^2t3pB012^i2_3s11pB012_i2`3s10pB012`i2a2s9pB012ai2b2s8pB012bi2c2s3pB012ci2d2s2pB012di2e2a7pB012ei2f2a6pB012fi2g2a5pB012gi2h2a4pB012hi2i2a3pB012ii2j2a1pB012ji2k2a0pB012ki2l2s1pB012li2m2t2pB012mi2n2t1pB012ni2o2t0pB012oi2p2tppB012pi2q2gppB012qi2r2sppB012ri2s2rapB012si2t<CEIL_RANGE__pB212to").
Qed.


Lemma rt1_deq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr = 0 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz 0) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21518) fc None m (seg_rom psegs))
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x214f4) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RASlot_W4 ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2S1>Q10Q11Q17O1S1?O1S1@g006kS1Ag007ES1Bg007cS1Cp,2mrO1g009<S1DO3Q1AQ1Bg01KTS1Ep,2mrO1Q1DO3g009Zg00:oS1Fp,1mO2g00<Dp,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00>0S1Gg00>KS1HQ1Dg00>gp,2stp,1gO2S1IO2S1JQ1Gg00@=S1Kg00@YS1LQ1Ig00A6S1MQ12Q12Q12Q1<O1S1NO1O1S1OO1O2S1Pg00ATp,4CE__O1O2S1QQ1Gg00C3Q1KQ1PQ1MQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1O1O1S1RO1O1O1O1O1O2Q1KQ1MQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1<O1S1SO1S1TO1S1UO1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1IO2O2S1VQ1GQ1AQ1Bg00CMS1WQ1IQ1MQ14O1S1XO2Q1DO3S1Yg00CmQ1WQ1IQ1MQ1RO1O2Q1MQ12Q12Q12Q1;Q13O1O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_O2S1`O2S1aO2Q1GQ1JQ1ag00DIS1bQ1Fg00E[S1cQ1AQ1cf0g00FbS1dg00H5S1efPfOfNfMfLfKfJg00IHS1fQ19p,2scO2S1gfIg02D\p,2stg01HeS1hp,2mrO1O2S1ig00InS1jQ1DO1Q1fQ19p,1GO2S1kfFfEfDfCfBfAf@Q1fQ19g00LeO2S1lQ1fQ19Q1LQ1Lg00NHQ1MQ12Q1OO1O1S1mO2g00OeQ1MQ15O1S1np,2scO2S1oO2O2S1pQ1fQ19g00PBS1qO2S1rQ1fQ19Q1LQ1qQ1oO2O2S1sf?f>f=f<f;f:f9f8OOf7Q1fQ19Q1MQ12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q1;Q12Q1;Q16O1S1tO1O1O1S1uO1O1O1O1S1vO1S1wO1O1O1O1O1S1xO2S1yf6g00QaQ1:O1S1zp,1mg00RCS1{Q1FO1O7O3i203ms'pB0120Q1dQ1efOfNfMfLfKfJfIQ1gfHfGfFQ1kfEfDfCfBfAf@f?Q1lQ1pQ1rQ1sf>f=f<f;f:f9f8f7OOf6Q1fQ19Q1MQ12Q12Q1;Q12Q1;Q1;Q1;Q1;Q12Q1uO1O1O1O1O1S1|O1O1O1O1O1O2S1}f5Q1zp,1mQ1{Q1FO1O7O3f0Q1JQ1aQ1GQ1QQ1`Q1bQ1FQ1cQ1AQ1cf0Q1dQ1efTfSfRfQfPfOfNQ1gfMQ1iQ1jQ1DO1Q1kfJfIfHfGfFfEfDQ1lQ1pQ1rQ1sfCfBfAf@f?f>f=f<OOf;Q1yf:Q1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ1efSfRfQfPfOfNfMQ1gfLfKfJQ1kfIfHfGfFfEfDfCQ1lQ1pQ1rQ1sfBfAf@f?f>f=f<f;OOf:Q1}f9Q1zp,1mQ1{Q1FO1O7O3f0Q1QQ1`Q1GQ1VQ1_Q1bQ1FQ1cQ1AQ1cf0Q1dQ1efXfWfVfUfTfSfRQ1gfQQ1iQ1jQ1DO1Q1kfNfMfLfKfJfIfHQ1lQ1pQ1rQ1sfGfFfEfDfCfBfAf@OOf?Q1yf>Q1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ1efWfVfUfTfSfRfQQ1gfPfOfNQ1kfMfLfKfJfIfHfGQ1lQ1pQ1rQ1sfFfEfDfCfBfAf@f?OOf>Q1}f=Q1zp,1mQ1{Q1FO1O7O3f0Q1VQ1_Q1GQ1YQ1^Q1bQ1FQ1cQ1AQ1cf0Q1dQ1ef\f[fZfYfXfWfVQ1gfUQ1iQ1jQ1DO1Q1kfRfQfPfOfNfMfLQ1lQ1pQ1rQ1sfKfJfIfHfGfFfEfDOOfCQ1yfBQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ1ef[fZfYfXfWfVfUQ1gfTfSfRQ1kfQfPfOfNfMfLfKQ1lQ1pQ1rQ1sfJfIfHfGfFfEfDfCOOfBQ1}fAQ1zp,1mQ1{Q1FO1O7O3f0Q1YQ1^g00S`p,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00UIS1~Q1Fp,1mQ1Ig00V`p,2stg00XAp,2stp,1gO2O2O4g01e1S20Q1BQ1Cp,2mrO1Q1BQ1~Q1Fp,1mp,1Gg01BjS21g01CJS22g01D`S23Q1fQ19g01F6S24p,2stg01GMp,2mrO1O2O2O1S25Q21Q22Q23Q1fQ19Q24p,2stQ1hp,2mrO1O2O2S26O1S27Q21Q22Q23Q1fQ19Q24p,2stg01J=p,2mrO1O2O2O1S28Q21Q22g01=FS29Q1fQ19f0O2O1S2:Q21Q22Q29Q1fQ19Q1Ep,2mrO1O2O1Q21Q22Q23Q1fQ19g01Lmp,2mrO1O2O1g01NMS2;Q22O1O3S2<O3S2=O3O3O3O3O4i211zpB0121f0Q1DfDO6Q1~Q1Fp,1mp,1GQ21Q22Q25Q21Q22Q27Q21Q22Q28Q21Q22Q29Q1fQ19Q1DO2S2>O1S2?Q2=O3O3O3O3O4Q20Q1BQ1Ep,2mrO1Q1BQ1~Q1Fp,1mp,1GQ21Q22Q25Q21Q22Q27Q21Q22Q28Q21Q22Q2?Q21Q22Q2:Q2<O3O3O3O3O3O4pB0121f0Q1DfDO6Q1~Q1Fp,1mp,1GQ21Q22Q25Q21Q22Q27Q21Q22Q28Q21Q22Q2?Q21Q22Q2?Q2<O3O3O3O3O3S2@O4g00[`Q1FQ1cQ1AQ1cf0Q1dQ1efbfaf`f_f^f]f\Q1gf[Q1iQ1jQ1DO1Q1kfXfWfVfUfTfSfRQ1fQ19Q1MQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1UO1O1O1O1S2AO1O1O1O1O1O1O1O1O1O1O2S2BQ1fQ19Q1LQ1LQ1MQ12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q2AO1O1S2CO1O1S2DO1O1O1O1O1O1Q1mO2Q1oO2O2S2EQ1fQ19Q1MQ12Q12Q12Q1;Q12Q2DO1O1O1O1O1O1S2FO2S2GQ1fQ19Q1LQ2FQ1oO2O2S2HfQfPfOfNfMfLfKfJOOfIQ1yfHQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ1efaf`f_f^f]f\f[Q1gfZfYfXQ1kfWfVfUfTfSfRfQQ2BQ2EQ2GQ2HfPfOfNfMfLfKfJfIOOS2IfHQ1}fGQ1zp,1mQ1{Q1FO1O7S2JQ1dg00]7S2KQ1=Q1:g00]gS2LQ1=Q1MQ1SO1S2Mg00^JS2NQ1=Q1MQ1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q12Q1\O1O1O1O1O1S2OO1O1O1O1O1O1O1O1S2PO1O2O3S2Qg00_=S2RQ2>O1S2Sg00`OS2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:g00a<Q1:O1S2Ug00aiS2VQ1:fIO2Q2UO4Q2VQ1:fUO2S2WQ2UO4Q2VQ1:f[O2S2XQ2TQ1:Q2UQ2VQ1:Q2HO2Q2UO4S2YO4S2ZQ2VQ1:f_O2S2[Q2TQ1:Q2TQ1:Q2UQ2VQ1:fQO2Q2UO4S2\Q2VQ1:fXO2S2]Q2TQ1:Q2UQ2VQ1:fMO2Q2UO4S2^O4O4Q2VQ1:faO2S2_Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2VQ1:fSO2Q2UO4S2`Q2VQ1:fZO2S2aQ2TQ1:Q2UQ2VQ1:fOO2Q2UO4S2bO4S2cQ2VQ1:f]O2S2dQ2TQ1:Q2TQ1:Q2UQ2VQ1:Q1fQ19Q1LQ1MQ12Q12Q12Q12Q12Q1;Q1;Q2CO1O1O1O1O1O1O1O1Q1oO2O2O2Q2UO4S2eQ2VQ1:fWO2S2fQ2TQ1:Q2UQ2VQ1:fKO2Q2UO4S2gO4O4S2hO4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2VQ1:fTO2Q2UO4S2iQ2VQ1:Q1gO2S2jQ2TQ1:Q2UQ2VQ1:fPO2Q2UO4S2kO4Q2VQ1:f^O2S2lQ2TQ1:Q2TQ1:Q2UQ2VQ1:Q2BO2Q2UO4S2mQ2VQ1:Q1kO2S2nQ2TQ1:Q2UQ2VQ1:fLO2Q2UO4S2oO4O4Q2VQ1:f`O2S2pQ2TQ1:Q2TQ1:Q2TQ1:Q2UQ2VQ1:fRO2Q2UO4S2qQ2VQ1:fYO2S2rQ2TQ1:Q2UQ2VQ1:fNO2Q2UO4S2sO4S2tQ2VQ1:f\O2S2uQ2TQ1:Q2TQ1:Q2UQ2VQ1:Q2GO2Q2UO4S2vQ2VQ1:fVO2S2wQ2TQ1:Q2UQ2VQ1:fJO2Q2UO4S2xO4O4O4S2yO4O5fHQ1fQ19Q1MQ12Q12Q12Q1;Q1|O1S2zO1O1O1O1S2{O2S2|fGQ1zp,1mQ1{Q1FO1O7S2}g00bKQ1Ag00bfS2~Q1:O1S30g00cHQ2JO1Q1zO3Q1Ag00dNS31Q1cO1g00eVQ1FQ2JO2S32g00fRS33Q1cQ2}O2S34O3g00gZS35Q30Q1zO2g00h4S36Q31Q1cO1g00hRQ1{Q1FO1g00inQ1Fg00kIQ1fQ19Q1XO2S37g00l0S38g00l\S39g00mHS3:Q2QQ2LQ1=Q1MQ1[O1S3;Q2NQ1=Q1MQ2OO1O2O3Q2LQ11Q1[O1S3<Q1]Q2NQ3<Q1]O2O3S3=O5S3>g00mhS3?Q2IfHQ1}fGQ1zO5O3p,1mO3O2Q31Q1cO1Q1AQ31Q1cO1f0Q33Q1cQ1dQ2KQ1=Q1:Q2QQ2SQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2xQ2wQ2UO4Q2uQ2YO4S3@Q2pQ2tO4Q2VQ1:fbO2S3AQ2TQ1:Q2TQ1:Q2iQ2XQ2kO4S3BQ2lQ2TQ1:Q2eQ2]Q2oO4O4S3CO4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2WQ2UO4S3DQ2jQ2\O4Q2[Q2TQ1:Q2mQ2nQ2^O4O4S3EQ2_Q2TQ1:Q2cQ2dQ2TQ1:Q2vQ2fQ2gO4S3FO4O4S3GO4S3HO5fIQ2|fHQ1zp,1mQ1{Q1FO1O7O2S3IO3i221mpB0122Q36Q1:g00nQS3JQ1kg00omS3KQ3<Q3=O2S3LO2Q1:Q1AQ31Q1cO1Q31g010US3Mg0115S3NQ1:Q2~Q10Q11Q15O1O1S3OO1pB1000S3PO2S3QQ31Q1cO1Q2~g011^S3RQ3OO1S3SQ31Q3QO1S3Tg012>S3UQ1Fp,1mf0g013CS3VQ3VQ3VQ3Vg013bO1O1O1O1S3WO4S3XQ33Q3Qg014AS3YQ3NQ3PQ3?Q2KQ1=Q1:Q2Qg014aS3ZQ1?Q19g015LS3[Q19g0165S3\Q1?g016SS3]f0O1O4O3S3^Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2gQ2fQ2UO4Q2dQ2YO4S3_Q2_Q2cO4S3`Q2VQ1:fcO2S3aQ2TQ1:Q2TQ1:Q3DQ2uQ2\O4S3bQ2[Q2TQ1:Q2TQ1:Q2UQ2VQ1:Q2EO2Q2UO4Q2rQ2^O4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2wQ2UO4S3cQ2jQ2qO4Q2pQ2TQ1:Q2mQ2nQ2sO4O4S3dQ3AQ2TQ1:Q3BQ2lQ2TQ1:Q2vQ2]Q2oO4S3eO4O4S3fO4O5S3gfJg017SS3hQ19Q1}Q37O3fIQ1zO5p,1mO4O2g0188S3iQ3Tg018XS3jQ1Ff0Q3WO3g019`S3kQ3QO1S3lg01:hS3mQ3QO1S3nn0100000020000S3oi231xi242bsn10112300021112401Q3MQ3NQ3PQ31Q1cO1f0Q33Q1cQ1dQ3NQ1>f1f4i251ci266c_regsi277c_fregsi284c_pci296c_fcsri2:6c_resvn0112500015012612712812912:Q3NQ1>f1f3n0112500015012612712812912:Q3NQ1:f1f2n0112500015012612712812912:Q3NQ1@f1f1n0112500015012612712812912:Q3NQ30f1f0n0112500015012612712812912:f0Q1{Q1FO1O7O2i2;6resulti2<2m'n200112;00012112512<S3pQ3mQ1cO1Q3kQ1cO1i2=1rn10112=00031112;0000Q3IO3i2>1bpB012>Q36Q1:Q1fQ19Q1Lp,1GQ3LO2O2Q1:Q1AQ31Q1cO1Q31Q3QQ31Q1cO1Q2~Q3SQ3TQ3XQ33Q3QQ3YQ3NQ3PQ3?Q3gfJQ2|fIQ1zO5p,1mO4O2Q3on10112300021112401Q3pQ3mQ1cO1Q3kQ1cO1n10112=00031112;0000Q3IO3pB012>Q36Q2~Q3SO1S3qQ2VQ3Sg01<0Q2?O1O2S3rQ3qQ1AQ31Q1cO1Q31Q3QQ31Q1cO1Q2~Q3SQ3Tf0Q33Q3QQ3YQ3NQ3PQ3?Q2KQ1=Q1:Q2QQ3^Q2TQ1:Q2TQ1:Q3`Q3aQ2TQ1:Q3bQ2[Q2TQ1:Q2eQ2rQ2^O4O4S3sO4Q1zQ3fO4O5fJQ2|fIQ1zO5p,1mO4O2Q3iQ3TQ3jQ1FQ1fQ19Q1Lp,1GQ1]O2O2S3tQ3WO3Q3lQ3nn0100000020000n10112300021112401Q3pQ3mQ1cO1Q3kQ1cO1n10112=00031112;0000Q3IO3i2?1opB012?Q36Q1:Q2SQ1:Q1AQ31Q1cO1Q33Q1cQ1dQ2KQ1=Q1:Q2Qf0Q3HO5fIQ2|fHQ1zp,1mQ1{Q1FO1O7O2Q3IO3pB012>Q35Q31Q1cO1Q34O2Q3ZQ1?Q19Q3[Q19Q3\Q1?Q3]g01>\Q2>O1O1O4O3S3ug01?mQ2>O1S3vO6Q3UQ1Fp,1mQ3tQ3WO4g01AKS3wQ1Fp,1mp,1GQ2@Q3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3VQ3WO1O1O1O1S3xO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3yQ2?Q3WQ3tf0Q35Q2~Q22O1Q2VQ22Q2?O2S3zO2S3{Q1AQ2~Q22O1g01NmS3|Q2@Q3yO2Q3zO3eQ35g01PDS3}Q3WO2Q1AQ3}Q3Wg01PcQ2?O1O3eS3~Q35Q1:g01R8S40Q1Lp,1Gg01SHS41Q3yO1O2O1S42O2Q1AQ1:Q3tQ42O3eO<O6Q1fQ19Q1Lg01ShS43Q19Q1kO2S44Q3LO2O2g01TRS45p,1GQ3LO2O6Q3hQ19Q1kQ3ZQ3<Q19Q3=O3O3g01V5S46Q1kQ3<Q3=O3O6Q32g01WTQ1FQ2IfHQ1}fGQ1zp,1mQ1{Q1FO1Q2LQ1?Q1MQ1;Q1;Q12Q12Q12Q12Q12Q2PO1O1O1O1O1O1O1O1S47Q2NQ1?Q47O2O3S48Q3>Q1XQ35Q2~Q1@O1S49Q2VQ1@Q48O2S4:O2Q1AQ49g01XmS4;Q1FQ1}O2Q4:O3dQ35Q3ig01YoS4<O2S4=Q1AQ3ig01ZOS4>Q48O1Q4<O3dQ35Q2~Q3Mg01[OS4?Q1BO2S4@O1S4AQ2VQ4@Q3YQ4?Q1BQ3>Q1XO4O2S4BO2Q1AQ4Ag01\;S4CQ48O1Q4BO3dO>O6O4Q36Q1:Q1jg00KGQ1DO1O1S4DQ1:Q1bQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q3_Q2_Q2TQ1:Q2`Q2VQ1:Q1jQ1DO1O2S4EQ2bO4O4Q3aQ3sO4Q1zQ2TQ1:Q3dQ3AQ2TQ1:Q2TQ1:Q2iQ2VQ1:Q1iO2S4FQ2kO4Q2lQ3eO4O4O4fJQ1yfIQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q3@Q2pQ2TQ1:Q2qQ2VQ1:f0O2S4GQ2sO4O4Q3AQ3CO4Q1zQ3GO4fIQ2|fHQ1zp,1mQ1{Q1FO1O7O3pB012>g01\lS4HQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q3@Q2pQ2TQ1:Q2qQ4EQ2sO4O4Q3AQ3CO4S4IQ1zQ2TQ1:Q3EQ2_Q2TQ1:Q2TQ1:Q2`Q4FQ2bO4Q2dQ3FO4O4O4fIQ1yfHQ1zp,1mQ1{Q1FO1O7O3pB0120Q2TQ1:Q2TQ1:Q2TQ1:Q2ZQ2[Q2TQ1:Q2\Q4EQ2^O4O4Q2_Q2hO4Q1zQ2yO4S4JfHQ2|fGQ1zp,1mQ1{Q1FO1Q2LQ1?Q1MQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1TO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4KQ2NQ1?Q4KO2O3S4Lg01^Jg01_6Q2LQ1=Q2MQ2NQ1=Q2MO2O3Q2LQ1=Q1DQ2NQ1=Q1DO2O3Q2LQ11Q1;Q1ZO1O1S4MQ3;Q2NQ4MQ3;O2O3S4NO4S4OQ1XQ1dQ4JfHQ3iQ1:g01_hS4PQ19Q1jQ1DO1Q2>O3S4QQ1fQ19Q1MQ12Q12Q1;Q12Q12Q1vO1S4RO1O1O1O1O1S4SO2S4TQ1fQ19Q1MQ12Q12Q1;Q2zO1O1O1O1S4UO2S4Vn0100000020000S4WfGQ1zp,1mQ1{Q1FO1O7Q35Q49Q2VQ1@Q4LO2S4XO2S4YQ1AQ49Q4;Q1FQ2|O2Q4XO3dQ4=Q1AQ3iQ4>Q4LO1Q4<O3dS4ZQ35Q4AQ2VQ4@Q3YQ4?Q1BQ4OQ1XO4O2S4[O2Q1AQ4AQ4CQ4LO1Q4[O3dS4\g01`US4]Q1:Q33Q1cQ1dQ2TQ1:Q4IQ1zQ3GO4fIf0fHQ1zp,1mQ1{Q1FO1O7O2i2@1ypB012@Q3iQ1:Q4PQ19Q1jQ1DO1g01b0O3S4^Q3hQ19Q2|Q3ZQ4MQ19Q4NO3S4_O3Q3hQ19Q2|Q37O3n0100000020101Q4Wg01bUS4`Q4QQ2{Q4SQ4UQ1XQ4MQ4NQ35Q1BQ4SO2Q35Q1BQ4UO2O9O4Q4QQ3iQ35Q3if0O2S4aQ1AQ3iQ4Qf0O3S4bQ3iQ4bQ1bQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2sQ2aQ2UO4Q2pQ2YO4Q2VQ1:fdO2S4cQ2TQ1:Q3cQ4EQ2qO4O4Q2VQ1:ffO2S4dQ2TQ1:Q2TQ1:Q2TQ1:Q2UQ2]Q2UO4S4eQ2[Q2iO4Q3AQ2TQ1:Q2eQ2uQ2kO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2rQ2UO4S4fQ2jQ3DO4Q3aQ2TQ1:Q2mQ2nQ2\O4O4Q2VQ1:feO2S4gQ2TQ1:Q2TQ1:Q2TQ1:Q2UQ2fQ2UO4S4hQ4FQ2`O4Q2_Q2TQ1:Q2vQ2XQ2bO4O4O4O4fMQ1yfLQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2^Q2rQ2UO4Q2[Q2YO4Q3aQ2TQ1:Q3DQ4EQ2\O4O4Q4gQ2TQ1:Q2TQ1:Q4hQ2lQ2`O4Q2_Q2TQ1:Q2eQ2XQ2bO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q4eQ2jQ2iO4Q3AQ2TQ1:Q2mQ2nQ2kO4O4Q4cQ2TQ1:Q2TQ1:Q3cQ2dQ2qO4Q2pQ2TQ1:Q2vQ2aQ2sO4O4O4O4fLQ3iQ1:f1Q4TQ4Vn0100000020000fKQ1zp,1mQ1{Q1FO1O7O3i2A1KpB112Af1Q1AQ3iQ4QQ3:O3S4iQ35Q1BQ1DO2S4jQ1AQ1BQ1DQ43Q19Q2>O2S4kO3S4ldS4mQ4lQ36Q1BQ4kQ1BQ1AQ3ig01d4S4nf0Q4kO2S4oQ3:O3pB0121f1Q1Df0O6S4pQ1AQ3iQ4nQ1DQ4kO2S4qQ3:O3S4rQ4mQ4lQ36Q1BQ4kQ1BQ1AQ3iQ4nQ1Df0O2S4sQ3:O3pB0121f1Q1Df0O6S4tQ1AQ3iQ4nQ1DQ1DO2S4uQ3:O3S4vQ1BQ1BQ1GQ1AQ3iQ4nf1f0O2S4wQ3:O3Q1AQ1Bf2f1O3S4xpB1000S4yQ1AQ1Bf1f0O3S4zQ1AQ3iQ4nf2f1O2S4{Q3:O3S4|pB1000Q4|Q1AQ1Bf3f2O3S4}pB1000g01dQf1f0O2f1n2001000000120000000pB0122i2B1npB012BS4~Q1BQ1BQ4ypB1122pB112BS50f0Q1DQ1Df1O3S51Q1AQ1BQ1DQ1DO3S52Q36Q1:Q3JQ1kQ3KQ3<Q2LQ3<Q1MQ12Q12Q1;Q1;Q13O1O1O1O1S53O1S54Q2NQ3<Q54O2O3S55O2S56O2Q1:Q1AQ30Q2~Q3SQ30Q3XQ2VQ1:Q3^O2S57Q1zn10112300021112400Q2VQ1:Q2SO2S58O3pB012>S59Q36Q1:Q1fQ19Q1Lp,1GQ56O2O2Q59Q36Q3qQ3rQ3qQ1AQ30Q2~Q3SQ30f0Q57Q1zn10112300021112400Q58O3pB012?Q36Q1:Q2SQ1:Q1AQ30Q4GQ58O3pB012>Q35Q30Q58O2Q3uQ3vO6Q3UQ1Fp,1mQ1fQ19Q1Lp,1GQ54O2O2S5:Q3WO4Q3wQ1Fp,1mp,1GQ2@Q3VQ3VQ3VQ3VQ3yO1O1O1O1S5;Q2?Q3WQ5:f9Q3{Q1AQ2~Q22O1Q3|Q2@Q5;O2Q3zO3eQ3~Q35Q1:Q40Q1Lp,1GQ41Q5;O1O2O1S5<O2Q1AQ1:Q5:Q5<O3eO<O6Q1fQ19Q1LQ44Q56O2O2Q45p,1GQ56O2O6Q3hQ19Q1kQ3ZQ3<Q19Q55O3O3S5=Q46Q1kQ3<Q55O3O6Q1AQ30g02F5Q1Fp,1mQ5=Q3WQ3SQ3^pB0124S5>O5S5?Q58O3eQ1AQ30Q5?Q58Q30eO3Q4HQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2iQ2pQ2UO4Q4dQ2YO4S5@Q2VQ1:fjO2S5AQ2TQ1:Q2TQ1:Q2UQ2uQ2UO4S5BQ4EQ4eO4O4Q2VQ1:flO2S5CQ2TQ1:Q2TQ1:Q2TQ1:Q2UQ2lQ2UO4S5DQ4gQ2TQ1:Q2UQ2aQ2UO4S5EO4Q2VQ1:fhO2S5FQ2TQ1:Q2eQ3AQ3cO4O4S5GO4S5HQ1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2[Q2UO4S5IQ2jQ2TQ1:Q2UQ2XQ2UO4S5JO4Q2VQ1:fiO2S5KQ2TQ1:Q2mQ2nQ4hO4O4S5LQ2VQ1:fkO2S5MQ2TQ1:Q2TQ1:Q2TQ1:Q2UQ2dQ2UO4S5NQ4FQ4fO4Q2VQ1:fgO2S5OQ2TQ1:Q2vQ2_Q3DO4S5PO4O4O4fSQ1yfRQ1zp,1mQ1{Q1FO1O7O3pB0120S5QQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2`Q2[Q2UO4Q4gQ2YO4S5RQ5KQ2TQ1:Q5JQ4EQ4hO4O4Q5MQ2TQ1:Q2TQ1:Q5NQ4cQ4fO4S5SQ5OQ2TQ1:Q2eQ2_Q3DO4O4S5TO4S5UQ1zQ2TQ1:Q2TQ1:Q2TQ1:Q5DQ2jQ5EO4Q5FQ2TQ1:Q2mQ2nQ3cO4O4S5VQ5AQ2TQ1:Q2TQ1:Q5BQ3aQ4eO4S5WQ4dQ2TQ1:Q2vQ2pQ2iO4S5XO4O4S5YO4S5ZfRQ4TfQQ1zp,1mQ1{Q1FO1Q2LQ1?Q1MQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q12Q53O1O1O1O1O1S5[O1O1O1O1O1O1O1O1S5\O1O1O1O1O1O1O1O1S5]Q2NQ1?Q5]O2O3S5^Q38Q39Q3:Q2LQ1=Q2MQ2NQ1=Q1MQ5\O1O2O3S5_Q2LQ1=Q3;Q2NQ1=Q1MQ5[O1O2O3Q55O5S5`Q1XQ1dQ2TQ1:Q2TQ1:Q2TQ1:Q5RQ5KQ2TQ1:Q5JQ58Q4hO4O4Q5MQ5TO4Q1zQ5YO4fRQ1fQ19Q1MQ12Q12Q12Q1;Q4RO1S5aO1O1O1O1O2S5bfQQ1zp,1mQ1{Q1FO1O7S5cQ35Q49Q2VQ1@Q5^O2S5dO2Q1AQ49Q4;Q1FQ4TO2Q5dO3dQ4=Q1AQ3iQ4>Q5^O1Q4<O3dQ35Q4AQ2VQ4@Q3YQ4?Q1BQ5`Q1XO4O2S5eO2Q1AQ4AQ4CQ5^O1Q5eO3dg02GTS5fQ1FQ1{Q1FO1p,1mQ5=Q3WQ5>Q2SQ1:Q33Q3QQ3YQ3NQ3PQ3?Q2KQ1=Q1:Q5_f0Q2TQ1:Q5HQ1zQ2TQ1:Q5LQ5MQ2TQ1:Q5SQ5OQ5PO4O4S5gO4S5hO5fSQ3hQ19Q4TQ37O3fRQ1zO5p,1mO4O2pB0123Q33Q1cQ5cO2S5if0g02I6S5jQ5iO1O;Q36Q1:Q4DQ1:Q1bQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q3DQ2_Q2UO4Q5OQ2YO4Q5MQ2TQ1:Q5NQ4EQ4fO4O4Q2VQ1:fmO2S5kQ2TQ1:Q2TQ1:Q5IQ4dQ5JO4Q5KQ2TQ1:Q2eQ3aQ4hO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2pQ2UO4S5lQ2jQ5BO4Q5AQ2TQ1:Q2mQ2nQ4eO4O4Q5CQ2TQ1:Q2TQ1:Q5DQ4FQ5EO4Q5FQ2TQ1:Q2vQ3AQ3cO4O4O4O4fTQ1yfSQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q5@Q5AQ2TQ1:Q5BQ4GQ4eO4O4Q5CQ5GO4Q1zQ5gO4fSQ5bfRQ1zp,1mQ1{Q1FO1O7O3pB012>Q4HQ1FQ5QQ5ZfRQ5bfQQ1zp,1mQ1{Q1FO1Q2LQ1?Q1MQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q12Q1;Q1tO1O1O1S5mO1O1O1O1O1O1O1O1S5nO1O1O1O1O1O1O1O1S5oQ2NQ1?Q5oO2O3S5pQ38g02JPQ3:Q2LQ1=Q1MQ1NO1Q2NQ1=Q1MQ5nO1O2O3S5qQ2LQ1=Q3;Q2NQ1=Q1MQ5mO1O2O3Q2LQ3<Q1nQ2NQ3<Q1nO2O3S5rO5S5sQ1XQ1dQ2TQ1:Q5UQ1zQ2TQ1:Q5VQ5AQ2TQ1:Q2TQ1:Q5BQ2VQ1:Q26O2S5tQ4eO4Q4dQ5XO4O4O4S5ufRQ1fQ19Q1MQ12Q12Q1;Q5aO1O1O1O1S5vO2S5wfQQ1zp,1mQ1{Q1FO1O7S5xQ35Q49Q2VQ1@Q5pO2S5yO2Q1AQ49Q4;Q1FQ5bO2Q5yO3dQ4=Q1AQ3iQ4>Q5pO1Q4<O3dQ35Q4AQ2VQ4@Q3YQ4?Q1BQ5sQ1XO4O2S5zO2Q1AQ4AQ4CQ5pO1Q5zO3dQ5fQ1FQ1{Q1FO1p,1mQ3hQ19Q1kQ3ZQ3<Q19Q5rO3O3S5{Q3xQ3SQ3[Q19Q3\Q19Q3]f0O1O4pB0124Q26Q1:Q33Q3QQ3YQ3NQ3PQ3?Q2KQ1=Q1:Q5qf0Q5hO5fSQ3hQ19Q5bQ37O3fRQ1zO5p,1mO4O2pB0123Q33Q1cQ5xO2S5|g02K<Q1Fp,1mp,1GQ2@Q3xQ26Q5{f:Q35Q2~Q22O1Q2VQ22Q27O2O2g02L^Q5{Q1Lp,1GQ1nO2S5}Q1Lp,1GQ41Q3xO1O2g02:oQ1:Q5{Q1fQ19Q1LQ44Q1nO2O2Q1fQ19Q5}O2Q46Q1kQ3<Q5rO3Q45p,1GQ1nO2O6g02N>p,1GQ1nQ3xQ35Q1BQ1nO2O4O5O:Q5jQ5|O1O;Q4HQ1FQ5QQ5ufRQ5wfQQ1zp,1mQ1{Q1FO1Q4LQ4OQ1XQ1dQ5ufRQ3iQ1:Q4QQ1yQ1fQ19Q1MQ12Q12Q12Q12Q1wO1O1O1O1O1S5~O2S60n0100000020000S61fQQ1zp,1mQ1{Q1FO1O7Q4YQ1AQ49Q4;Q1FQ5wO2Q4XO3dQ4ZQ4\Q4]Q1:Q33Q1cQ1dQ2TQ1:Q5HQ1zQ2TQ1:Q5LQ5MQ2TQ1:Q2TQ1:Q5NQ5tQ4fO4Q5OQ5PO4O4O4fSf0fRQ1zp,1mQ1{Q1FO1O7O2pB012@Q3iQ1:Q4^Q3hQ19Q5wQ4_O3Q3hQ19Q5wQ37O3n0100000020101Q61Q4`Q4QQ5vQ1xQ5~Q1XQ4MQ4NQ35Q1BQ1xO2Q35Q1BQ5~O2O9O4Q4QQ3iQ4aQ4bQ3iQ4bQ1bQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q4eQ4cQ2UO4Q5AQ2YO4Q2VQ1:fnO2S62Q2TQ1:Q5lQ4EQ5BO4O4Q2VQ1:fpO2S63Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ3AQ2UO4S64Q5KQ5DO4Q5CQ2TQ1:Q2eQ4dQ5EO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ3aQ2UO4S65Q2jQ5IO4Q5kQ2TQ1:Q2mQ2nQ5JO4O4Q2VQ1:foO2S66Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ2_Q2UO4S67Q4FQ5NO4Q5MQ2TQ1:Q2vQ4gQ4fO4O4O4O4fWQ1yfVQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q4hQ3aQ2UO4Q5KQ2YO4Q5kQ2TQ1:Q5IQ4EQ5JO4O4Q66Q2TQ1:Q2TQ1:Q67Q5FQ5NO4Q5MQ2TQ1:Q2eQ4gQ4fO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q64Q2jQ5DO4Q5CQ2TQ1:Q2mQ2nQ5EO4O4Q62Q2TQ1:Q2TQ1:Q5lQ5tQ5BO4Q5AQ2TQ1:Q2vQ4cQ4eO4O4O4O4fVQ3iQ1:f1Q1yQ60n0100000020000fUQ1zp,1mQ1{Q1FO1O7O3pB112Af1Q4iQ4mQ4lQ4pQ4rQ4mQ4lQ4tQ4vQ4~Q50Q51Q52g02?oQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q5NQ5KQ2UO4Q66Q2YO4Q2VQ1:fsO2S68Q2TQ1:Q2TQ1:Q2UQ4gQ2UO4S69Q4EQ67O4O4Q2VQ1:fuO2Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ5OQ2UO4S6:Q62Q65O4Q2VQ1:fqO2S6;Q2TQ1:Q2eQ5MQ5IO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ5FQ2UO4Q2jQ2TQ1:Q2UQ4cQ2UO4S6<O4Q2VQ1:frO2S6=Q2TQ1:Q2mQ2nQ5lO4O4Q2VQ1:ftO2S6>Q2TQ1:Q2TQ1:Q2TQ1:Q2UQ4dQ2UO4S6?Q4FQ64O4Q63Q2TQ1:Q2vQ5AQ5DO4O4O4O4f\Q1yf[Q1zp,1mQ1{Q1FO1O7O3pB0120S6@Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q5BQ5FQ2UO4Q62Q2YO4S6AQ6=Q2TQ1:Q6<Q4EQ5lO4O4Q6>Q2TQ1:Q2TQ1:Q6?Q5kQ64O4Q63Q2TQ1:Q2eQ5AQ5DO4O4S6BO4S6CQ1zQ2TQ1:Q2TQ1:Q2TQ1:Q6:Q2jQ65O4Q6;Q2TQ1:Q2mQ2nQ5IO4O4S6DQ68Q2TQ1:Q2TQ1:Q69Q5tQ67O4Q66Q2TQ1:Q2vQ5KQ5NO4S6EO4O4S6FO4S6Gf[Q1yfZQ1zp,1mQ1{Q1FO1O7S6HQ35Q1cQ1dQ2TQ1:Q2TQ1:Q2TQ1:Q6AQ6=Q2TQ1:Q6<Q2VQ1:Q2>O2Q5lO4O4Q6>Q6BO4Q1zQ6FO4f[Q1yfZQ1zp,1mQ1{Q1FO1O7O2Q1AQ1cQ6HQ1dQ2TQ1:Q6CQ1zQ2TQ1:Q6DQ68Q2TQ1:Q2TQ1:Q69Q4FQ67O4Q66Q6EO4O4O4f[Q1yfZQ1zp,1mQ1{Q1FO1O7O3eO4pB212Ai2C1HpB212CpB212ApB212CpB212ApB212CpB012AQ1AQ3iQ4QQ4<O3S6IQ4mQ4lQ36Q1BQ4kQ1BQ1AQ3iQ4oQ4<O3pB0121f1Q1Df0O6S6JQ1AQ3iQ4qQ4<O3S6KQ4mQ4lQ36Q1BQ4kQ1BQ1AQ3iQ4sQ4<O3pB0121f1Q1Df0O6S6LQ1AQ3iQ4uQ4<O3S6MQ1BQ1BQ1GQ1AQ3iQ4wQ4<O3g006RS6NQ4xO1pB1000S6OQ6NQ4zO1Q1AQ3iQ4{Q4<O3S6PpB1000Q6PQ6NQ4}O1pB1000g0273f1f0O2f1n2001000000120000000pB012@pB0123S6QQ1BQ1BQ6OpB112@pB1123S6RQ51Q6NQ52O1S6Sg024VS6TQ1bQ1FQ6@Q1dQ6Gf[Q60fZQ1zp,1mQ1{Q1FO1O7O3f0Q4jO1S6UO2pB212ApB212CpB212ApB212CpB212ApB212CpB012An0112>01020101f0O1pB212ApB212>OBOBQ2RQ1jQ1DO1O1S6Vg02AFp,4CE__Q1DQ35Q1BQ1IO2Q1AQ1Bp,1GQ1IO3S6WeQ6Wg01foS6XQ1MQ12Q13O1O1S6YQ1MQ17O1S6ZO2Q1HQ1DQ6YO2S6[Q1KQ1DQ6ZO2Q1HQ1Dg00[CS6\Q6YQ6ZO2S6]O2pB1000pB1000Q1KQ1DQ6YO2S6^g01gWS6_g01h3S6`Q6YQ6Zf1O3pB0000i2D2HapB012DQ6^Q6_Q1KQ1DQ6]O2pB1000pB112DQ6XQ6YQ1MQ18O1S6aO2Q6[Q1KQ1DQ6aO2Q1HQ1DQ6\Q6YQ6aO2S6bO2S6cpB1000pB1000Q6^Q6_Q6`Q6YQ6af1O3pB0000pB012DQ6^Q6_Q1KQ1DQ6bO2pB1000pB112DQ2;g01hWS6dO1Q3RQ6dO1g02OWQ1BO1g01iaQ1BO1g01lmg01jcS6eQ1BO1g01kNS6fg01kmS6gQ6gg01lMS6hg01mQS6iQ6eQ1BO1Q6fQ6gQ6gQ6hg01n5S6jQ1Bg01n`S6kQ1BQ1DO2S6lg01oCQ6lO4g020MS6mO7Q6iQ6eQ1BO1Q6fQ6gQ6gQ6hQ6jQ1BQ6lg020mg021TQ1BQ6kQ1BQ6YO2Q19O3O4Q6mO7O7g0227Q6eQ1BO1Q6hO2g022Yf0f2Q35Q3iQ3:O2Q1AQ3ig023Kf0f2O2Q3:O3dg0247Q1BQ1Df1O3O4i2E4__ffpB212Ei2F8__varmappB212Fi2G5__witpB212GQ1GQ1KQ1DQ1DO2Q6cO2f0i2H7__arithpB212Hi2I7__sat12pB212Ii2J7__sat13pB212Ji2K7__sat14pB212Ki2L7__sat15pB212Li2M5heq_GpB212MO3S6nO6OBi2N3sfEpB212NpB212ApB212CpB212ApB212CpB212ApB212CpB012AQ6IQ4mQ4lQ6JQ6KQ4mQ4lQ6LQ6MQ6QQ6RQ51Q6SQ6TQ1bQ1FQ1cQ1AQ1cf0Q1dQ2TQ1:Q5UQ1zQ2TQ1:Q5VQ5AQ2TQ1:Q2TQ1:Q5BQ4FQ4eO4Q4dQ5XO4O4O4fRQ1yfQQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2TQ1:Q2qQ2lQ2UO4Q4cQ2YO4Q5FQ2TQ1:Q5EQ4EQ3cO4O4Q5AQ2TQ1:Q5WQ4dQ2TQ1:Q2eQ2pQ2iO4O4O4Q1zQ2TQ1:Q2TQ1:Q2TQ1:Q5NQ2jQ4fO4Q5OQ2TQ1:Q2mQ2nQ3DO4O4Q5KQ2TQ1:Q2TQ1:Q5JQ3AQ4hO4Q4gQ2TQ1:Q2vQ2[Q2`O4O4O4O4fQQ4VfPQ1zp,1mQ1{Q1FO1O7O3Q6UO2pB212ApB212CpB212ApB212CpB212ApB212CpB012An0112>01020101f0O1pB212ApB212>OBQ6VQ6nO6O6i2O2CHpB212OpB212OpB212OQ1bQ1FQ1cQ1AQ1cf0Q1dQ1ef_f^f]f\f[fZfYQ1gfXQ1iQ1jQ1DO1Q1kfUfTfSfRfQfPfOQ1lQ1pQ1rQ1sfNfMfLfKfJfIfHfGOOfFQ1yfEQ1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ1ef^f]f\f[fZfYfXQ1gfWfVfUQ1kfTfSfRfQfPfOfNQ1lQ1pQ1rQ1sfMfLfKfJfIfHfGfFOOfEQ1}fDQ1zp,1mQ1{Q1FO1O7O3ei2P3_H0pB012Pi2Q2_HpB012Qf1f0O2n2001000010121000000pB012Ci2R2GIpB012Rf1f0O2n2111000010121000000pB012Ci2S2GCpB012Sf1f0O2n2011000010121000000pB012Ci2T4GpospB012Tf1f0O2n2011000010121000000pB212CQ1bQ1FQ1cQ1AQ1cf0Q1dg02BlS6ofNfMfLfKfJfIfHfGQ1iQ1jQ1DO1Q1kfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6OJf5Q1yf4Q1zp,1mQ1{Q1FO1O7O3pB0120Q1dQ6ofMfLfKfJfIfHfGfFfEfDQ1kfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OJf4Q1}f3Q1zp,1mQ1{Q1FO1O7O3ei2U2MIpB012Ui2V3FR0pB012Vi2W3AV0pB012Wi2X2fcpB012Xi2Y1FpB012Yi2Z2t6pB012Zi2[2t5pB012[i2\2t4pB012\i2]2t3pB012]i2^3s11pB012^i2_3s10pB012_i2`2s9pB012`i2a2s8pB012ai2b2s3pB012bi2c2s2pB012ci2d2a7pB012di2e2a6pB012ei2f2a5pB012fi2g2a4pB012gi2h2a3pB012hi2i2a1pB012ii2j2a0pB012ji2k2s1pB012ki2l2t2pB012li2m2t1pB012mi2n2t0pB012ni2o2tppB012oi2p2gppB012pi2q2sppB012qi2r2rapB012ri2s<CEIL_RANGE__pB212so").
Qed.


Lemma rt1_next_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr <> 0 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      ms' = MS (rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz (sxv (m_freed mr))) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21558) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_active sc (m_next mr) st) m')
    (MS (rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x214f4) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RASlot_W4 ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2S1>Q10Q11Q17O1S1?O1S1@g006kS1Ag007ES1Bg007cS1Cp,2mrO1g009<S1DO3g006RS1EQ1AQ1Bg01KTS1Fp,2mrO1Q1DO3S1GO1g009ZS1Hg00:oS1Ip,1mO2g02P5g01BjS1Jg010US1KQ1BQ1BO2S1Lg014AS1MQ1BQ1Bg00@YS1NQ1Ng00NHS1Og00A6S1PQ12Q12Q12Q12Q1<O1S1QO1O1S1RO1O1S1SO2S1Tg00OeS1UQ1PQ15O1S1Vp,2scO2S1WO2S1XQ1NQ1XQ1VO2O4g01NMS1YQ1LO1S1ZO3S1[p,1mO2g02QOS1\Q1[p,1mp,1mO3g02RdQ1Ip,1mO2g02T>S1]Q1Ip,1mp,1mO3g00<Dp,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00>0S1^g00>KS1_Q1Dg00>gp,2stp,1gO2S1`O2S1aQ1^g00@=S1bQ1NQ1`Q1PQ1RO1O2S1cg00ATp,4CE__O1O2S1dQ1^g00C3S1eQ1bQ1cQ1PQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1O1O1S1fO1O1O1O1O1O2Q1bQ1PQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1<O1S1gO1S1hO1S1iO1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1`O2O2S1jQ1^Q1AQ1Bg00CMS1kQ1`Q1PQ14O1S1lO2Q1DO3S1mg00CmQ1kQ1`Q1PQ1fO1O2Q1PQ12Q12Q12Q1;Q13O1O1S1nO1S1oO1S1pO1S1qO2S1rO2S1sO2S1tO2S1uO2Q1^Q1aQ1ug00DIS1vQ1Ig00E[S1wg02USS1xQ1:g00bfS1yQ10Q11Q15O1O1S1zO1pB1000S1{Q1{Q1^Q1AQ1wf1g00FbS1|g00H5S1}fSfRfQfPfOfNfMg00IHS1~Q19p,2scO2S20fLg02D\p,2stg01HeS21p,2mrO1O2S22g00InS23g00KGS24Q1Fp,2mrO1O1S25O1S26Q1~Q19p,1GO2S27fIfHfGfFfEfDfCQ1~Q19g00LeO2S28Q1~Q19Q1XO2S29Q1~Q19g00PBS2:O2S2;Q1~Q19Q1NQ2:Q1WO2O2S2<fBfAf@f?f>f=f<f;OOf:Q1~Q19Q1PQ12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q1;Q12Q1;Q16O1S2=O1O1O1S2>O1O1S2?O1O1O1O1O1O1O1O1S2@O2S2Af9g00QaS2BQ1:O1S2Cf0g00RCS2DQ1IO1O7O3Q1^Q1\Q1[p,1mf0O3Q1^Q1]Q1Ip,1mf0O3Q1^Q1HQ1If0O2g02UmS2Ep,4CE__p,4RN__g02WKp,2scQ21p,2mrO1p,2stO3S2Ff0O4O2O2S2GO2S2HO2i202m'pB0120O2i213ms'pB0121Q1|Q1}fQfPfOfNfMfLfKQ20fJfIfHQ27fGfFfEfDfCfBfAQ28Q29Q2;Q2<f@f?f>f=f<f;f:f9OOf8Q1~Q19Q1PQ12Q12Q1;Q12Q1;Q1;Q1;Q1;Q12Q2>O1O1O1O1O1S2IO1O1O1O1O1O2S2Jf7Q2Cp,1mQ2DQ1IO1O7O3f0Q1aQ1uQ1^Q1dQ1tQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q1}fWfVfUfTfSfRfQQ20fPQ22Q26Q27fMfLfKfJfIfHfGQ28Q29Q2;Q2<fFfEfDfCfBfAf@f?OOf>Q2Af=Q2Cf0Q2DQ1IO1O7O3Q2HO2pB0120O2pB0121Q1|Q1}fUfTfSfRfQfPfOQ20fNfMfLQ27fKfJfIfHfGfFfEQ28Q29Q2;Q2<fDfCfBfAf@f?f>f=OOf<Q2Jf;Q2Cp,1mQ2DQ1IO1O7O3f0Q1dQ1tQ1^Q1jQ1sQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q1}f[fZfYfXfWfVfUQ20fTQ22Q26Q27fQfPfOfNfMfLfKQ28Q29Q2;Q2<fJfIfHfGfFfEfDfCOOfBQ2AfAQ2Cf0Q2DQ1IO1O7O3Q2HO2pB0120O2pB0121Q1|Q1}fYfXfWfVfUfTfSQ20fRfQfPQ27fOfNfMfLfKfJfIQ28Q29Q2;Q2<fHfGfFfEfDfCfBfAOOf@Q2Jf?Q2Cp,1mQ2DQ1IO1O7O3f0Q1jQ1sQ1^Q1mQ1rQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q1}f_f^f]f\f[fZfYQ20fXQ22Q26Q27fUfTfSfRfQfPfOQ28Q29Q2;Q2<fNfMfLfKfJfIfHfGOOfFQ2AfEQ2Cf0Q2DQ1IO1O7O3Q2HO2pB0120O2pB0121Q1|Q1}f]f\f[fZfYfXfWQ20fVfUfTQ27fSfRfQfPfOfNfMQ28Q29Q2;Q2<fLfKfJfIfHfGfFfEOOfDQ2JfCQ2Cp,1mQ2DQ1IO1O7O3f0Q1mQ1rg00S`p,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00UIS2KQ1Ip,1mQ1`g00V`p,2stg00XAp,2stp,1gO2O2O4g01e1S2LQ1BQ1Cp,2mrO1Q1BQ2KQ1Ip,1mp,1GQ1Jg01CJS2Mg01D`S2NQ1~Q19g01F6S2Op,2stg01GMp,2mrO1O2O2O1S2PQ1JQ2MQ2NQ1~Q19Q2Op,2stQ21p,2mrO1O2O2S2QO1S2RQ1JQ2MQ2NQ1~Q19Q2Op,2stg01J=p,2mrO1O2O2O1S2SQ1JQ2Mg01=FS2TQ1~Q19f0O2S2UO1Q1JQ2MQ2TQ1~Q19Q1Fp,2mrO1O2S2VO1S2WQ1JQ2MQ2NQ1~Q19g01Lmp,2mrO1O2O1Q1YQ2MO1O3O3S2XO3O3O3O3O4i221zpB0122f0Q1DfFO6Q2KQ1Ip,1mp,1GQ1JQ2MQ2PQ1JQ2MQ2RQ1JQ2MQ2SQ1JQ2MQ2TQ1~Q19Q1DO2S2YO1S2ZQ2XO3O3O3O3S2[O4g00Y_p,4CE__Q1Fp,2mrO1O2Q1^Q1bQ1DQ25O2Q1_Q25g00[CS2\Q1PQ12Q13O1O1S2]Q1PQ18O1S2^O2S2_O2O2g00[`Q1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q1}fefdfcfbfaf`f_Q20f^Q22Q26Q27f[fZfYfXfWfVfUQ1~Q19Q1PQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1iO1O1O1O1S2`O1O1O1O1O1O1O1O1O1O1O2S2aQ1~Q19Q1NQ1NQ1PQ12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q2`O1O1S2bO1O1S2cO1O1O1O1O1O1S2dQ1SO2S2eQ1WO2S2fO2S2gQ1~Q19Q1PQ12Q12Q12Q1;Q12Q2cO1O1O1O1O1O1S2hO2S2iQ1~Q19Q1NQ2hQ1WO2O2S2jfTfSfRfQfPfOfNfMOOfLQ2AfKQ2Cf0Q2DQ1IO1O7O3Q1^Q1\Q1JQ1LQ1MQ1BQ1BQ2fQ1NQ2fQ1VO2S2kO4Q1ZO3S2lp,1mf0O3Q2GO2O2pB0120O2pB0121Q1|Q1}fcfbfaf`f_f^f]Q20f\f[fZQ27fYfXfWfVfUfTfSQ2aQ2gQ2iQ2jfRfQfPfOfNfMfLfKOOS2mfJQ2JfIQ2Cp,1mQ2DQ1IO1O7S2nQ1|g00]7S2oQ1=Q1:g00]gS2pQ1=Q1PQ1gO1S2qg00^JS2rQ1=Q1PQ1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q12Q1pO1S2sO1O1O1O1S2tO1O1O1O1O1O1O1O1S2uO1O2O3S2vg00_=S2wQ2YO1S2xg00`OS2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:g00a<Q1:O1S2zg00aiS2{Q1:fKO2Q2zO4Q2{Q1:fWO2S2|Q2zO4Q2{Q1:f]O2S2}Q2yQ1:Q2zQ2{Q1:Q2jO2Q2zO4S2~O4S30Q2{Q1:faO2S31Q2yQ1:Q2yQ1:Q2zQ2{Q1:fSO2Q2zO4S32Q2{Q1:fZO2S33Q2yQ1:Q2zQ2{Q1:fOO2Q2zO4S34O4O4Q2{Q1:fcO2S35Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ2{Q1:fUO2Q2zO4S36Q2{Q1:f\O2S37Q2yQ1:Q2zQ2{Q1:fQO2Q2zO4S38O4S39Q2{Q1:f_O2S3:Q2yQ1:Q2yQ1:Q2zQ2{Q1:Q1~Q19Q1NQ1PQ12Q12Q12Q12Q12Q1;Q1;Q2bO1O1O1O1O1O1O1O1Q1WO2S3;O2S3<O2Q2zO4S3=Q2{Q1:fYO2S3>Q2yQ1:Q2zQ2{Q1:fMO2Q2zO4S3?O4O4S3@O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ2{Q1:fVO2Q2zO4S3AQ2{Q1:Q20O2S3BQ2yQ1:Q2zQ2{Q1:fRO2Q2zO4S3CO4Q2{Q1:f`O2S3DQ2yQ1:Q2yQ1:Q2zQ2{Q1:Q2aO2Q2zO4S3EQ2{Q1:Q27O2S3FQ2yQ1:Q2zQ2{Q1:fNO2Q2zO4S3GO4O4Q2{Q1:fbO2S3HQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ2{Q1:fTO2Q2zO4S3IQ2{Q1:f[O2S3JQ2yQ1:Q2zQ2{Q1:fPO2Q2zO4S3KO4S3LQ2{Q1:f^O2S3MQ2yQ1:Q2yQ1:Q2zQ2{Q1:Q2iO2Q2zO4S3NQ2{Q1:fXO2S3OQ2yQ1:Q2zQ2{Q1:fLO2Q2zO4S3PO4O4O4S3QO4O5fJQ1~Q19Q1PQ12Q12Q12Q1;Q2IO1S3RO1O1O1O1S3SO2S3TfIQ2Cp,1mQ2DQ1IO1O7S3Ug00bKS3VQ1AQ1yQ1:O1S3Wg00cHQ2nO1Q2CO3Q1Ag00dNS3XQ1wO1g00eVQ1IQ2nO2S3Yg00fRS3ZQ1wQ3UO2S3[O3g00gZS3\Q3WQ2CO2g00h4S3]Q3XQ1wO1g00hRQ2DQ1IO1g00inQ1Ig00kIQ1~Q19Q1lO2S3^g00l0S3_g00l\S3`g00mHS3aQ2vQ2pQ1=Q1PQ1oO1S3bQ2rQ1=Q1PQ2tO1O2O3Q2pQ11Q1oO1S3cQ1qQ2rQ3cQ1qO2O3S3dO5S3eg00mhS3fQ2mfJQ2JfIQ2CO5O3p,1mO3O2Q3XQ1wO1Q1AQ3XQ1wO1f0Q3ZQ1wQ1|Q2oQ1=Q1:Q2vQ2xQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3PQ3OQ2zO4Q3MQ2~O4S3gQ3HQ3LO4Q2{Q1:fdO2S3hQ2yQ1:Q2yQ1:Q3AQ2}Q3CO4S3iQ3DQ2yQ1:Q3=Q33Q3GO4O4S3jO4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ2|Q2zO4S3kQ3BQ32O4Q31Q2yQ1:Q3EQ3FQ34O4O4Q35Q2yQ1:Q39Q3:Q2yQ1:Q3NQ3>Q3?O4O4O4S3lO4S3mO5fKQ3TfJQ2Cp,1mQ2DQ1IO1O7O2S3nO3i231mpB0123Q3]Q1:g00nQS3oQ27g00omS3pQ3cQ3dO2S3qO2Q1:Q1AQ3XQ1wO1Q3XQ1Kg0115S3rQ1{O2S3sQ3XQ1wO1Q1yg011^S3tQ1zO1S3uQ3XQ3sO1S3vg012>S3wQ1Ip,1mf0g013CS3xQ3xQ3xQ3xg013bS3yO1O1S3zO1O1S3{O4S3|Q3ZQ3sQ1MQ3rQ1{Q3fQ2oQ1=Q1:Q2vg014aS3}Q1?Q19g015LS3~Q19g0165S40Q1?g016SS41f0O1O4O3S42Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3?Q3>Q2zO4Q3:Q2~O4S43Q35Q39O4S44Q2{Q1:feO2S45Q2yQ1:Q2yQ1:Q3kQ3MQ32O4S46Q31Q2yQ1:Q2yQ1:Q2zQ2{Q1:Q2gO2Q2zO4Q3JQ34O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ3OQ2zO4S47Q3BQ3IO4Q3HQ2yQ1:Q3EQ3FQ3KO4O4S48Q3hQ2yQ1:Q3iQ3DQ2yQ1:Q3NQ33Q3GO4S49O4O4S4:O4O5S4;fLg017SS4<Q19Q2JQ3^O3fKQ2CO5p,1mO4O2g0188S4=Q3vg018XS4>Q1If0Q3{O3g019`S4?Q3sO1S4@g01:hS4AQ3sO1S4Bn0100000020000S4Ci241xi252bsn10112400021112501Q1KQ3rQ1{Q3XQ1wO1f0Q3ZQ1wQ1|Q3rQ1>f1f4i261ci276c_regsi287c_fregsi294c_pci2:6c_fcsri2;6c_resvn0112600015012712812912:12;Q3rQ1>f1f3n0112600015012712812912:12;Q3rQ1:f1f2n0112600015012712812912:12;Q3rQ1@f1f1n0112600015012712812912:12;Q3rQ3Wf1f0n0112600015012712812912:12;f0Q2DQ1IO1O7O2i2<6resultn200112<000121126120S4DQ4AQ1wO1Q4?Q1wO1i2=1rn10112=00031112<0000Q3nO3i2>1bpB012>Q3]Q1:Q1~Q19Q1Np,1GQ3qO2O2Q1:Q1AQ3XQ1wO1Q3XQ3sQ3XQ1wO1Q1yQ3uQ3vQ3|Q3ZQ3sQ1MQ3rQ1{Q3fQ4;fLQ3TfKQ2CO5p,1mO4O2Q4Cn10112400021112501Q4DQ4AQ1wO1Q4?Q1wO1n10112=00031112<0000Q3nO3pB012>Q3]Q1yQ3uO1S4EQ2{Q3ug01<0S4FQ2ZO1O2Q4EQ1AQ3XQ1wO1Q3XQ3sQ3XQ1wO1Q1yQ3uQ3vf0Q3ZQ3sQ1MQ3rQ1{Q3fQ2oQ1=Q1:Q2vQ42Q2yQ1:Q2yQ1:Q44Q45Q2yQ1:Q46Q31Q2yQ1:Q3=Q3JQ34O4O4S4GO4Q2CQ4:O4O5fLQ3TfKQ2CO5p,1mO4O2Q4=Q3vQ4>Q1IQ1~Q19Q1Np,1GQ1qO2O2S4HQ3{O3Q4@Q4Bn0100000020000n10112400021112501Q4DQ4AQ1wO1Q4?Q1wO1n10112=00031112<0000Q3nO3i2?1opB012?Q3]Q1:Q2xQ1:Q1AQ3XQ1wO1Q3ZQ1wQ1|Q2oQ1=Q1:Q2vf0Q3mO5fKQ3TfJQ2Cp,1mQ2DQ1IO1O7O2Q3nO3pB012>Q3\Q3XQ1wO1Q3[O2Q3}Q1?Q19Q3~Q19Q40Q1?Q41g01>\S4IQ2YO1O1O4O3g01?mS4JQ2YO1O6Q3wQ1Ip,1mQ4HQ3{O4g01AKS4KQ1Ip,1mp,1GQ2[Q3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3{O1O1O1O1S4LO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4MQ2ZQ3{Q4Hf1Q3\Q1yQ2MO1Q2{Q2MQ2ZO2S4NO2Q1AQ1yQ2MO1g01NmS4OQ2[Q4MO2Q4NO3eQ3\g01PDS4PQ3{O2S4QQ1AQ4PQ3{g01PcS4RQ2ZO1O3eQ3\Q1:g01R8S4SQ1Np,1Gg01SHS4TQ4MO1O2O1S4UO2Q1AQ1:Q4HQ4UO3eO<O6Q1~Q19Q1Ng01ShS4VQ19Q27O2S4WQ3qO2O2g01TRS4Xp,1GQ3qO2O6Q4<Q19Q27Q3}Q3cQ19Q3dO3O3g01V5S4YQ27Q3cQ3dO3O6Q3Yg01WTQ1IQ2mfJQ2JfIQ2Cp,1mQ2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q12Q12Q12Q12Q12Q2uO1O1O1O1O1O1O1O1S4ZQ2rQ1?Q4ZO2O3S4[Q3eQ1lQ3\Q1yQ1@O1S4\Q2{Q1@Q4[O2S4]O2Q1AQ4\g01XmS4^Q1IQ2JO2Q4]O3dQ3\Q4=g01YoS4_O2S4`Q1AQ4=g01ZOS4aQ4[O1Q4_O3dQ3\Q1yQ1Kg01[OS4bQ1BO2S4cO1S4dQ2{Q4cQ1MQ4bQ1BQ3eQ1lO4O2S4eO2Q1AQ4dg01\;S4fQ4[O1Q4eO3dO>O6O4Q3]Q1:Q23Q24Q1DO1O1Q1:Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3GQ33Q2zO4Q3DQ2~O4Q3hQ2yQ1:Q3AQ2{Q1:Q26O2S4gQ3CO4O4Q2{Q1:ffO2S4hQ2yQ1:Q2yQ1:Q47Q3:Q3IO4S4iQ3HQ2yQ1:Q3=Q37Q3KO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ3>Q2zO4S4jQ3BQ36O4Q35Q2yQ1:Q3EQ3FQ38O4O4Q45Q2yQ1:Q2yQ1:Q3kQ2{Q1:Q22O2S4kQ32O4Q31Q2yQ1:Q3NQ3JQ34O4O4O4O4fMQ2AfLQ2Cf0Q2DQ1IO1O7O3Q1^Q1\Q1JQ1LQ1MQ1BQ1BQ3;Q1NQ3;Q1VO2O4Q1ZO3S4lp,1mf0O3Q2GO2S4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q3gQ3HQ2yQ1:Q3IQ2{Q1:f0O2S4nQ3KO4O4Q3hQ3jO4Q2CQ3lO4fKQ3TfJQ2Cp,1mQ2DQ1IO1O7O3pB012>g01\lS4oQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q43Q35Q2yQ1:Q36Q4gQ38O4O4Q45Q4GO4Q2CQ2yQ1:Q48Q3hQ2yQ1:Q2yQ1:Q3AQ4kQ3CO4Q3DQ49O4O4O4fLQ2AfKQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q2yQ1:Q2yQ1:Q2yQ1:Q30Q31Q2yQ1:Q32Q2{Q1:Q23Q1DO1O2S4pQ34O4O4Q35Q3@O4Q2CQ3QO4S4qfJQ3TfIQ2Cp,1mQ2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1hO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4rQ2rQ1?Q4rO2O3S4sg01^Jg01_6Q2pQ1=Q2qQ2rQ1=Q2qO2O3Q2pQ1=Q1DQ2rQ1=Q1DO2O3Q2pQ11Q1;Q1nO1S4tO1S4uQ3bQ2rQ4uQ3bO2O3S4vO4S4wQ1lQ1|Q4qfJQ4=Q1:g01_hS4xQ19Q23Q1DO1Q2YO3S4yQ1~Q19Q1PQ12Q12Q1;Q12Q12Q12Q12Q2?O1O1S4zO1S4{O1O1O1O1O1S4|O2S4}Q1~Q19Q1PQ12Q12Q1;Q3RO1O1O1O1S4~O2S50n0100000020000S51fIQ2Cp,1mQ2DQ1IO1O7Q3\Q4\Q2{Q1@Q4sO2S52O2S53Q1AQ4\Q4^Q1IQ3TO2Q52O3dQ4`Q1AQ4=Q4aQ4sO1Q4_O3dS54Q3\Q4dQ2{Q4cQ1MQ4bQ1BQ4wQ1lO4O2S55O2Q1AQ4dQ4fQ4sO1Q55O3dS56g01`US57Q1:Q3ZQ1wQ1|Q2yQ1:Q2yQ1:Q2yQ1:Q3gQ3HQ2yQ1:Q3IQ4pQ3KO4O4Q3hQ3jO4Q2CQ3lO4fKf0fJQ2Cp,1mQ2DQ1IO1O7O2i2@1ypB012@Q4=Q1:Q4xQ19Q23Q1DO1g01b0S58O3Q4<Q19Q3TQ3}Q4uQ19Q4vO3S59O3Q4<Q19Q3TQ3^O3n0100000020101Q51g01bUS5:Q4yQ3SQ4|Q4~Q1lQ4uQ4vQ3\Q1BQ4|O2Q3\Q1BQ4~O2O9O4Q4yQ4=Q3\Q4=f0O2S5;Q1AQ4=Q4yf0O3S5<Q4=Q5<Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q38Q2}Q2zO4Q35Q2~O4Q2{Q1:fgO2S5=Q2yQ1:Q4jQ4gQ36O4O4Q2{Q1:fiO2S5>Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ3JQ2zO4S5?Q3HQ3kO4Q45Q2yQ1:Q3=Q3:Q32O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ37Q2zO4S5@Q3BQ47O4Q4hQ2yQ1:Q3EQ3FQ3IO4O4Q2{Q1:fhO2S5AQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ33Q2zO4S5BQ4kQ3AO4Q3hQ2yQ1:Q3NQ3MQ3CO4O4O4O4fPQ2AfOQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q34Q3JQ2zO4Q31Q2~O4Q45Q2yQ1:Q3kQ4pQ32O4O4Q5=Q2yQ1:Q2yQ1:Q4jQ3DQ36O4Q35Q2yQ1:Q3=Q2}Q38O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q5BQ3BQ3AO4Q3hQ2yQ1:Q3EQ3FQ3CO4O4Q4hQ2yQ1:Q4iQ3HQ2yQ1:Q3NQ37Q3KO4O4O4O4fNQ4=Q1:f1Q4}Q50n0100000020000fMQ2Cp,1mQ2DQ1IO1O7O3i2A1KpB112Af1Q1AQ4=Q4yQ3aO3Q3\Q1BQ1DO2S5CQ1AQ1BQ1DQ4VQ19Q2YO2S5DO3S5EdS5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=g01d4S5Gf0Q5DO2S5HQ3aO3pB0122f1Q1Df0O6Q1AQ4=Q5GQ1DQ5DO2S5IQ3aO3Q5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=Q5GQ1Df0O2S5JQ3aO3pB0122f1Q1Df0O6Q1AQ4=Q5GQ1DQ1DO2S5KQ3aO3Q1BQ1BQ1^Q1AQ4=Q5Gf1f0O2S5LQ3aO3Q1AQ1Bf2f1O3S5MpB1000S5NQ1AQ1Bf1f0O3S5OQ1AQ4=Q5Gf2f1O2S5PQ3aO3S5QpB1000Q5QQ1AQ1Bf3f2O3S5RpB1000g01dQf1f0O2f1n2001000000120000000pB0123i2B1npB012BS5SQ1BQ1BQ5NpB1123pB112BS5Tf0Q1DQ1Df1O3S5UQ1AQ1BQ1DQ1DO3S5VQ3]Q1:Q3oQ27Q3pQ3cQ2pQ3cQ1PQ12Q12Q1;Q1;Q13O1O1O1S5WO1S5XO1S5YQ2rQ3cQ5YO2O3S5ZO2S5[O2Q1:Q1AQ3WQ1yQ3uQ3WQ3|Q2{Q1:Q42O2S5\Q2Cn10112400021112500Q2{Q1:Q2wQ2VO1S5]O2S5^O3pB012>S5_Q3]Q1:Q1~Q19Q1Np,1GQ5[O2O2Q5_Q3]Q4EQ2{Q3uQ4FQ2WO1O2Q4EQ1AQ3WQ1yQ3uQ3Wf0Q5\Q2Cn10112400021112500Q5^O3pB012?Q3]Q1:Q5]Q1:Q1AQ3WQ4nQ5^O3pB012>Q3\Q3WQ5^O2Q3}Q1?Q19Q3~Q19Q40Q1?Q41Q4IQ2VO1O1O4O3Q4JQ2VO1O6Q3wQ1Ip,1mQ1~Q19Q1Np,1GQ5YO2O2S5`Q3{O4Q4KQ1Ip,1mp,1GQ2[Q3xQ3xQ3xQ3xQ4MO1O1O1O1S5aQ2WQ3{Q5`f:Q3\Q1yQ2MO1Q2{Q2MQ2WO2S5bO2Q1AQ1yQ2MO1Q4OQ2[Q5aO2Q5bO3eQ4QQ1AQ4PQ3{Q4RQ2WO1O3eQ3\Q1:Q4SQ1Np,1GQ4TQ5aO1O2O1S5cO2Q1AQ1:Q5`Q5cO3eO<O6Q1~Q19Q1NQ4WQ5[O2O2Q4Xp,1GQ5[O2O6Q4<Q19Q27Q3}Q3cQ19Q5ZO3O3S5dQ4YQ27Q3cQ5ZO3O6Q1AQ3Wg02F5Q1Ip,1mQ5dQ3{Q3uQ42pB0125S5eO5S5fQ5^O3eQ1AQ3WQ5fQ5^Q3WeO3Q4oQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3kQ35Q2zO4Q5>Q2~O4Q2{Q1:fmO2S5gQ2yQ1:Q2yQ1:Q2zQ3:Q2zO4S5hQ4gQ5?O4O4Q2{Q1:foO2S5iQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ31Q2zO4S5jQ5AQ2yQ1:Q2zQ2}Q2zO4S5kO4Q2{Q1:fkO2S5lQ2yQ1:Q3=Q45Q4jO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ3HQ2zO4S5mQ3BQ2yQ1:Q2zQ3MQ2zO4S5nO4Q2{Q1:flO2S5oQ2yQ1:Q3EQ3FQ5BO4O4Q2{Q1:fnO2S5pQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ3DQ2zO4S5qQ4kQ5@O4Q2{Q1:fjO2S5rQ2yQ1:Q3NQ3hQ47O4O4O4O4fVQ2AfUQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121S5sQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q36Q31Q2zO4Q5=Q2~O4S5tQ5lQ2yQ1:Q5kQ4pQ4jO4O4Q5gQ2yQ1:Q2yQ1:Q5hQ4hQ5?O4S5uQ5>Q2yQ1:Q3=Q35Q3kO4O4S5vO4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q5qQ3BQ5@O4Q5rQ2yQ1:Q3EQ3FQ47O4O4S5wQ5oQ2yQ1:Q2yQ1:Q5nQ45Q5BO4S5xQ5AQ2yQ1:Q3NQ3HQ3AO4S5yO4O4S5zO4fTQ4}fSQ2Cp,1mQ2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q12Q5XO1O1O1O1O1S5{O1O1O1O1O1O1O1O1S5|O1O1O1O1O1O1O1O1S5}Q2rQ1?Q5}O2O3S5~Q3_Q3`Q3aQ2pQ1=Q2qQ2rQ1=Q1PQ5|O1O2O3S60Q2pQ1=Q3bQ2rQ1=Q1PQ5{O1O2O3Q5ZO5S61Q1lQ1|Q2yQ1:Q2yQ1:Q2yQ1:Q5tQ5lQ2yQ1:Q5kQ5^Q4jO4O4Q5gQ5vO4Q2CQ5zO4fTQ1~Q19Q1PQ12Q12Q12Q1;Q4{O1S62O1O1O1O1O2S63fSQ2Cp,1mQ2DQ1IO1O7S64Q3\Q4\Q2{Q1@Q5~O2S65O2Q1AQ4\Q4^Q1IQ4}O2Q65O3dQ4`Q1AQ4=Q4aQ5~O1Q4_O3dQ3\Q4dQ2{Q4cQ1MQ4bQ1BQ61Q1lO4O2S66O2Q1AQ4dQ4fQ5~O1Q66O3dg02GTS67Q1IQ2DQ1IO1p,1mQ5dQ3{Q5eQ5]Q1:Q3ZQ3sQ1MQ3rQ1{Q3fQ2oQ1=Q1:Q60f0Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3AQ3HQ2zO4Q5AQ2~O4S68Q5oQ2yQ1:Q5nQ4pQ5BO4O4Q5pQ2yQ1:Q2yQ1:Q5qQ5=Q5@O4Q5rQ2yQ1:Q3=Q3hQ47O4O4S69O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q5jQ3BQ5kO4Q5lQ2yQ1:Q3EQ3FQ4jO4O4S6:Q5gQ2yQ1:Q5uQ5>Q2yQ1:Q3NQ35Q3kO4S6;O4O4S6<O4O5fUQ4<Q19Q4}Q3^O3fTQ2CO5p,1mO4O2pB0124Q3ZQ1wQ64O2S6=f0g02I6S6>Q6=O1O;Q3]Q1:Q26Q1:Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q47Q3hQ2zO4Q5rQ2~O4Q5pQ2yQ1:Q5qQ4gQ5@O4O4Q2{Q1:fpO2S6?Q2yQ1:Q2yQ1:Q5mQ5>Q5nO4Q5oQ2yQ1:Q3=Q4hQ5BO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ35Q2zO4S6@Q3BQ5hO4Q5gQ2yQ1:Q3EQ3FQ5?O4O4Q5iQ2yQ1:Q2yQ1:Q5jQ4kQ5kO4Q5lQ2yQ1:Q3NQ45Q4jO4O4O4O4fWQ2AfVQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q68Q5oQ2yQ1:Q5nQ4nQ5BO4O4Q5pQ69O4Q2CQ6<O4fUQ63fTQ2Cp,1mQ2DQ1IO1O7O3pB012>Q4oQ1IQ5sQ2yQ1:Q2yQ1:Q2yQ1:Q5tQ5lQ2yQ1:Q5kQ4gQ4jO4O4Q5gQ5vO4S6AQ2CQ5zO4fTQ63fSQ2Cp,1mQ2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q12Q1;Q2=O1O1O1S6BO1O1O1O1O1O1O1O1S6CO1O1O1O1O1O1O1O1S6DQ2rQ1?Q6DO2O3S6EQ3_g02JPS6FQ3aQ2pQ1=Q1PQ1QO1S6GQ2rQ1=Q1PQ6CO1O2O3S6HQ2pQ1=Q3bQ2rQ1=Q1PQ6BO1O2O3Q2pQ3cQ1VQ2rQ3cQ1VO2O3S6IO5S6JQ1lQ1|Q2yQ1:Q6AQ2CQ2yQ1:Q5wQ5oQ2yQ1:Q2yQ1:Q5nQ2{Q1:Q2QO2S6KQ5BO4Q5AQ5yO4O4O4S6LfTQ1~Q19Q1PQ12Q12Q1;Q62O1O1O1O1S6MO2S6NfSQ2Cp,1mQ2DQ1IO1O7S6OQ3\Q4\Q2{Q1@Q6EO2S6PO2Q1AQ4\Q4^Q1IQ63O2Q6PO3dQ4`Q1AQ4=Q4aQ6EO1Q4_O3dQ3\Q4dQ2{Q4cQ1MQ4bQ1BQ6JQ1lO4O2S6QO2Q1AQ4dQ4fQ6EO1Q6QO3dQ67Q1IQ2DQ1IO1p,1mQ4<Q19Q27Q3}Q3cQ19Q6IO3O3S6RQ4LQ3uQ3~Q19Q40Q19Q41f0O1O4pB0125Q2QQ1:Q3ZQ3sQ1MQ3rQ1{Q3fQ2oQ1=Q1:Q6Hf0Q2yQ1:Q2yQ1:Q2yQ1:Q68Q5oQ2yQ1:Q5nQ4gQ5BO4O4Q5pQ69O4S6SQ2CQ6<O4O5fUQ4<Q19Q63Q3^O3fTQ2CO5p,1mO4O2pB0124Q3ZQ1wQ6OO2S6Tg02K<Q1Ip,1mp,1GQ2[Q4LQ2QQ6Rf;Q3\Q1yQ2MO1Q2{Q2MQ2RO2O2g02L^Q6RQ1Np,1GQ1VO2S6UQ1Np,1GQ4TQ4LO1S6VO2g02:oQ1:Q6RQ1~Q19Q1NQ4WQ1VO2O2Q1~Q19Q6UO2Q4YQ27Q3cQ6IO3Q4Xp,1GQ1VO2O6g02N>p,1GQ1VQ4LQ3\Q1BQ1VO2S6WO4O5O:Q6>Q6TO1O;Q4oQ1IQ5sQ6LfTQ6NfSQ2Cp,1mQ2DQ1IO1Q4sQ4wQ1lQ1|Q6LfTQ4=Q1:Q4xQ19Q26Q2YO3S6XQ1~Q19Q1PQ12Q12Q12Q1;Q1;Q4zO1S6YO1O1O1O1O1S6ZO2S6[Q1~Q19Q1PQ12Q12Q12Q12Q6YO1S6\O1O1O1O1S6]O2S6^n0100000020000S6_fSQ2Cp,1mQ2DQ1IO1O7Q53Q1AQ4\Q4^Q1IQ6NO2Q52O3dQ54Q56Q57Q1:Q3ZQ1wQ1|Q2yQ1:Q6SQ2CQ2yQ1:Q6:Q5gQ2yQ1:Q2yQ1:Q5hQ6KQ5?O4Q5>Q6;O4O4O4fUf0fTQ2Cp,1mQ2DQ1IO1O7O2pB012@Q4=Q1:Q4xQ19Q26Q58O3Q4<Q19Q6NQ59O3Q4<Q19Q6NQ3^O3n0100000020101Q6_Q5:Q6XQ6MQ6ZQ6]Q1lQ4uQ4vQ3\Q1BQ6ZO2Q3\Q1BQ6]O2O9O4Q6XQ4=Q5;Q1AQ4=Q6Xf0O3S6`Q4=Q6`Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q5?Q5=Q2zO4Q5gQ2~O4Q2{Q1:fqO2S6aQ2yQ1:Q6@Q4gQ5hO4O4Q2{Q1:fsO2S6bQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ45Q2zO4S6cQ5oQ5jO4Q5iQ2yQ1:Q3=Q5>Q5kO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ4hQ2zO4S6dQ3BQ5mO4Q6?Q2yQ1:Q3EQ3FQ5nO4O4Q2{Q1:frO2S6eQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ3hQ2zO4S6fQ4kQ5qO4Q5pQ2yQ1:Q3NQ5AQ5@O4O4O4O4fZQ2AfYQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q4jQ45Q2zO4Q5lQ2~O4Q5iQ2yQ1:Q5jQ4gQ5kO4O4Q6aQ2yQ1:Q2yQ1:Q6@Q5rQ5hO4Q5gQ2yQ1:Q3=Q5=Q5?O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q6fQ3BQ5qO4Q5pQ2yQ1:Q3EQ3FQ5@O4O4Q6?Q2yQ1:Q2yQ1:Q5mQ6KQ5nO4Q5oQ2yQ1:Q3NQ4hQ5BO4O4O4O4fXQ4=Q1:f1Q6[Q6^n0100000020000fWQ2Cp,1mQ2DQ1IO1O7O3pB112Af1Q1AQ4=Q6XQ3aO3Q5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=Q5GQ4VQ19Q26O2S6gf0O2S6hQ3aO3pB0122f1Q1Df0O6Q1AQ4=Q5GQ6gQ1DO2S6iQ3aO3Q5SQ5Tf0Q6gQ1Df1O3S6jQ1AQ1BQ6gQ1DO3S6kQ2LQ1BQ6gQ1BQ1AQ1Bf0Q1DO3S6lpB0122f0Q25g01eMp,4CE__Q25Q3\Q1BQ1`O2Q1AQ1Bp,1GQ1`O3S6meS6nQ6mg01foS6oQ2]Q1PQ17O1S6pO2S6qQ1_Q1DQ2]O2S6rQ1bQ1DQ6pO2Q1_Q1DQ2\Q2]Q6pO2S6sO2pB1000pB1000S6tQ1bQ1DQ2]O2S6ug01gWS6vg01h3S6wQ2]Q6pf1O3pB0000i2C2HapB012CS6xQ6uQ6vQ1bQ1DQ6sO2pB1000pB112CS6yQ6oQ2]Q2^O2S6zQ6rQ1bQ1DQ2^O2Q1_Q1DQ2_O2S6{pB1000pB1000S6|Q6uQ6vQ6wQ2]Q2^f1O3pB0000pB012CS6}Q6uQ6vQ1bQ1DQ2_O2pB1000pB112CS6~Q1BQ1Yg01hWS70O1Q3tQ70O1g01iCQ1Bf1O2S71g01iaS72Q1BO1g01j?S73g01jcS74Q1BO1g01kNS75g01kmS76Q76g01lMS77g01lmS78Q74Q1BO1Q75Q76Q76Q77g01mQS79Q74Q1BO1Q75Q76Q76Q77g01n5S7:Q1Bg01n`S7;Q1BQ1DO2S7<g01oCS7=g01ojQ1BQ13O2S7>O4g020MS7?O7S7@Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7>g020mS7Ag021TS7BQ1BQ7;Q1BQ2]O2S7CQ19O3S7DO4Q7?O7O7S7EQ2BQ76O1Q7EO8g0227Q74Q1BO1Q77O2S7Fg022Yf0f2Q3\Q4=Q3aO2Q1AQ4=g023Kf0f2O2Q3aO3dg0247Q1BQ1Df1O3O4S7Gi2D4__ffpB212Di2E8__varmappB212Ei2F5__witpB212Fi2G4__x1pB012GQ1BQ1^Q1bQ1Df0O2S7HQ1_f0Q2_O2O2Q1^Q1bQ1Df1O2S7IQ1_f1Q2_O2O2S7JpB1000pB112Gf0Q25fGO2i2H7__arithpB212Hi2I7__sat12pB212Ii2J7__sat13pB212Ji2K7__sat14pB212Ki2L7__sat15pB212Li2M5heq_GpB212MO3S7KO6Q1AQ1BQ25Q1DO3S7Lg024VS7MQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q5hQ5lQ2zO4Q6aQ2~O4Q2{Q1:fuO2S7NQ2yQ1:Q2yQ1:Q2zQ5=Q2zO4S7OQ4gQ6@O4O4Q2{Q1:fwO2S7PQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ5>Q2zO4S7QQ6?Q6cO4Q6bQ2yQ1:Q3=Q5gQ5jO4O4O4S7RQ2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ5rQ2zO4S7SQ3BQ6dO4Q2{Q1:ftO2S7TQ2yQ1:Q3EQ3FQ5mO4O4S7UQ2{Q1:fvO2S7VQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ5AQ2zO4S7WQ4kQ6fO4Q6eQ2yQ1:Q3NQ5oQ5qO4S7XO4O4O4f^Q2Af]Q2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q5kQ5>Q2zO4Q5iQ2~O4Q6bQ2yQ1:Q6cQ4gQ5jO4O4Q7NQ2yQ1:Q2yQ1:Q7OQ5pQ6@O4Q6aQ2yQ1:Q3=Q5lQ5hO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q7WQ3BQ6fO4Q6eQ2yQ1:Q3EQ3FQ5qO4O4Q7TQ2yQ1:Q2yQ1:Q6dQ6KQ5mO4Q6?Q2yQ1:Q3NQ5rQ5nO4O4O4O4f\Q6[f[Q2Cp,1mQ2DQ1IO1O7O3fYg0255Q7LQ1GpB1000Q1GQ7LpB1000g025Pp,4CE__Q1Fp,2mrO1p,3FRRO3f0O4O1O2pB212ApB212Ai2N1HpB212NpB212ApB212NpB012AQ1AQ4=Q6XQ4_O3Q5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=Q6hQ4_O3pB0122f1Q1Df0O6Q1AQ4=Q6iQ4_O3Q1BQ1BQ1^Q1AQ4=Q5LQ4_O3Q1EQ5MO1pB1000S7YQ1EQ5OO1Q1AQ4=Q5PQ4_O3S7ZpB1000Q7ZQ1EQ5RO1pB1000g0273f1f0O2f1n2001000000120000000pB012@pB0124S7[Q1BQ1BQ7YpB112@pB1124S7\Q6jQ1EQ6kO1Q2LQ1BQ6gQ1BQ1EQ6lO1pB0122f0Q25Q7KO6Q1EQ7LO1p,2MRQ2Ep,4CE__p,4RN__p,2stp,1mO4Q1^g02Xgp,4CE__p,2stO2S7]Q1^g02ZKp,4RN__p,2stp,1mO3S7^Q1^g02[mp,4RN__p,1mO2Q1^g02]Sp,4RN__p,2stp,1mO3Q1^g02_7p,2stp,1mO2g02`\p,2stp,1mO2O2O2O2S7_O2S7`Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q5jQ5gQ2zO4Q6bQ2~O4Q7PQ2yQ1:Q7QQ4gQ6cO4O4Q2{Q1:fyO2S7aQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ5lQ2zO4S7bQ6eQ7OO4Q7NQ2yQ1:Q3=Q5iQ6@O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ5oQ2zO4S7cQ3BQ7WO4Q7VQ2yQ1:Q3EQ3FQ6fO4O4Q2{Q1:fxO2S7dQ2yQ1:Q2yQ1:Q7SQ4kQ6dO4Q7TQ2yQ1:Q3NQ5pQ5mO4O4O4O4f`Q2Af_Q2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q7RQ2CQ2yQ1:Q7UQ7VQ2yQ1:Q2yQ1:Q7WQ6KQ6fO4Q6eQ7XO4O4O4f^Q6^f]Q2Cp,1mQ2DQ1IO1O7O3f0Q7]Q7`Q1^Q7^Q7_Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q6cQ6aQ2zO4Q7PQ2~O4Q2{Q1:f{O2S7eQ2yQ1:Q2yQ1:Q2zQ5gQ2zO4S7fQ4gQ7QO4O4Q2{Q1:f}O2S7gQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ5iQ2zO4S7hQ7VQ7bO4Q7aQ2yQ1:Q3=Q6bQ7OO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ6?Q2zO4S7iQ3BQ7cO4Q2{Q1:fzO2S7jQ2yQ1:Q3EQ3FQ7WO4O4Q2{Q1:f|O2S7kQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ5pQ2zO4S7lQ4kQ7SO4Q7dQ2yQ1:Q3NQ6eQ6dO4O4O4O4fdQ2AfcQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q6@Q5iQ2zO4Q7NQ2~O4Q7aQ2yQ1:Q7bQ4gQ7OO4O4Q7eQ2yQ1:Q2yQ1:Q7fQ7TQ7QO4Q7PQ2yQ1:Q3=Q6aQ6cO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q7lQ3BQ7SO4Q7dQ2yQ1:Q3EQ3FQ6dO4O4Q7jQ2yQ1:Q2yQ1:Q7cQ6KQ7WO4Q7VQ2yQ1:Q3NQ6?Q6fO4O4O4O4fbQ6^faQ2Cp,1mQ2DQ1IO1O7O3f0Q7^Q1^Q2KQ1Ip,1mQ1Og02bAp,4RN__p,2stO2O4S7mQ1^g02ciS7nQ1Ip,1mQ1Tg02e=S7op,2stO1O4S7pQ1^Q7nQ1Ip,1mQ1NQ1OQ1PQ12Q12Q12Q12Q1;Q5WO1O1O1O1O1O1O2g02f[p,2stO1O4Q1^g02h8S7qQ1Ip,1mQ1NQ1OQ1PQ12Q12Q12Q12Q1;Q12Q4tO1O1O1O1O1O1O1O2g02iKp,2stO1O4Q1^Q7qQ1Ip,1mQ1NQ1OQ1PQ12Q12Q12Q12Q1;Q1;Q4tO1O1O1O1O1O1O1O2g02jlp,2stO1O4Q2KQ1Ip,1mQ1NQ1OQ1PQ12Q12Q12Q12Q1;Q5XO1O1O1O1O1O1O2g02lKp,2stO1O4O2O2O2S7rO2S7sQ7_Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7QQ7NQ2zO4Q7eQ2~O4Q2{Q1:p+01@O2S7tQ2yQ1:Q2yQ1:Q2zQ6aQ2zO4S7uQ4gQ7fO4O4Q2{Q1:p+01BO2S7vQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ6bQ2zO4S7wQ7jQ7hO4Q7gQ2yQ1:Q3=Q7PQ7bO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7TQ2zO4S7xQ3BQ7iO4Q2{Q1:f~O2S7yQ2yQ1:Q3EQ3FQ7cO4O4Q2{Q1:p+01AO2S7zQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ6eQ2zO4S7{Q4kQ7lO4Q7kQ2yQ1:Q3NQ7VQ7SO4O4O4O4fhQ2AfgQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7OQ6bQ2zO4Q7aQ2~O4Q7gQ2yQ1:Q7hQ4gQ7bO4O4Q7tQ2yQ1:Q2yQ1:Q7uQ7dQ7fO4Q7eQ2yQ1:Q3=Q7NQ7QO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q7{Q3BQ7lO4Q7kQ2yQ1:Q3EQ3FQ7SO4O4Q7yQ2yQ1:Q2yQ1:Q7iQ6KQ7cO4Q7jQ2yQ1:Q3NQ7TQ7WO4O4O4O4ffQ6^feQ2Cp,1mQ2DQ1IO1O7O3pB1000f0Q7mQ7sQ1^Q7pQ7rQ7_Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7fQ7aQ2zO4Q7tQ2~O4Q2{Q1:p+01DO2S7|Q2yQ1:Q2yQ1:Q2zQ7NQ2zO4S7}Q4gQ7uO4O4Q2{Q1:p+01FO2S7~Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7PQ2zO4S80Q7yQ7wO4Q7vQ2yQ1:Q3=Q7eQ7hO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7dQ2zO4S81Q3BQ7xO4Q2{Q1:p+01CO2S82Q2yQ1:Q3EQ3FQ7iO4O4Q2{Q1:p+01EO2S83Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7VQ2zO4S84Q4kQ7{O4Q7zQ2yQ1:Q3NQ7jQ7lO4O4O4O4flQ2AfkQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7bQ7PQ2zO4Q7gQ2~O4Q7vQ2yQ1:Q7wQ4gQ7hO4O4Q7|Q2yQ1:Q2yQ1:Q7}Q7kQ7uO4Q7tQ2yQ1:Q3=Q7aQ7fO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q84Q3BQ7{O4Q7zQ2yQ1:Q3EQ3FQ7lO4O4Q82Q2yQ1:Q2yQ1:Q7xQ6KQ7iO4Q7yQ2yQ1:Q3NQ7dQ7cO4O4O4O4fjQ6^fiQ2Cp,1mQ2DQ1IO1O7O3pB1000f0Q7pQ7rQ7_g02n0Q1Ip,1mQ1TQ7op,2stO1p,2scQ2gf2Q3]Q4PQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ3xQ5aO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S85Q4PQ1^Q1bQ1Dp,2scO2S86Q1_p,2scQ4Tf0O1O2O2pB012BQ6nQ6mg02oMS87Q1^Q86Q1_p,2scQ4TQ85O1S88O2S89O2Q1^Q86Q1_p,2scQ1PQ2sO1S8:O2S8;O2g0308S8<Q86Q89Q86Q8;g030aS8=Q86Q86Q3\p-0Q86O2O3g031GS8>Q1BQ1BQ1_Q1Bf0pB0124Q1_Q1BQ1Bg031lS8?Q1_f1f0O2O1pB012@pB0124p,2scp,2scQ3\Q1Bp,2scO2Q88Q8:g032JS8@Q4PQ1BQ1BQ1BQ4TQ4TQ1Bf0pB0124Q1Bf0pB0124Q4PQ3\Q1BQ4Tf0O1O2pB0124S8AQ85Q8:Q3\Q1BQ8:O2O<O<O6Q6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~Q1BQ1YQ70O1Q3tQ70O1Q71Q72Q1BO1Q73Q74Q1BO1Q75Q76Q76Q77Q78Q74Q1BO1Q75Q76Q76Q77Q7@Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7>Q7AQ7;Q1BQ8:O2O4Q7?O7S8BO7S8CQ2BQ76O1Q8CO8Q7FQ7GpB212DpB212EpB212FpB012GQ1BQ1^Q7HQ1_f0Q8:O2S8DO2Q1^Q7IQ1_f1Q8:O2O2pB1000pB112Gf0p,2scp,2SCO2pB212HpB212IpB212JpB212KpB212LO4pB212Mg032oS8EQ1:Q7op,2stO1O2g033Op,4CE__p,2stO2O6Q3\Q1:Q2gO2Q1AQ1:Q2gQ4SQ1XO1S8FO3eO9Q1AQ4=g0354S8GQ1Ip,1mQ2gQ4LO4S8HQ3aO3Q3]Q1:Q3oQ3<Q3pQ3cQ2pQ3cQ1DQ2rQ3cQ1DO2O3S8IO2S8JO2Q1:Q1AQ1yQ1{O1S8KQ4=Q8KQ8GQ1Ip,1mf0Q4LO4Q2{Q1{g0364S8Lp,1mf0g0378Q4LQ4VQ19Q2QO2O2S8MO3O2Q2BQ1{O1S8Nn0100000020100Q2{Q1{Q8Lp,1mQ3<g0385S8OQ2QO1S8PO3S8QO2S8RO3pB012>S8SQ3]Q1:Q1~Q19Q1NQ3;Q8JO2O2Q8SQ3]Q1BQ3;Q1BQ1AQ8KQ4=Q8KQ8GQ1Ip,1mQ2UQ4LO4Q2{Q1{Q8Lp,1mQ2UQ8MO3O2Q8Nn0100000020100Q8RO3pB0122Q3]Q3uQ8PQ3uQ1AQ8KQ4=Q8KQ8GQ1Ip,1mQ3<Q4LO4Q2{Q1{Q8Lp,1mQ3<f0O3O2Q8Nn0100000020100Q8RO3i2O1lpB012OQ3]Q4=Q3aQ4=Q1AQ8KQ4=Q8Kf0Q8RQ8Nn0100000020100Q8RO3pB012>Q3\Q8KQ8RO2Q8Hf0O6Q8Mg039FQ2QO1O6Q1NQ3;Q1DO2g02=HQ3;O1O6Q1~Q19Q1NQ4VQ19Q3<O2Q8JO2O2Q4XQ3;Q8JO2O6Q4<Q19Q3<Q3}Q3cQ19Q8IO3O3S8TQ4YQ3<Q3cQ8IO3O6Q1AQ8Kg03:cQ1Ip,1mQ8TQ4LQ8MO5S8UQ8RO3eQ1AQ8KQ8UQ8RQ8KeO3Q4oQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7{Q7yQ2zO4Q83Q2~O4Q2{Q1:p+01IO2S8VQ2yQ1:Q2yQ1:Q2zQ7jQ2zO4S8WQ4gQ84O4O4Q2{Q1:p+01KO2S8XQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ7kQ2zO4S8YQ7|Q81O4Q2{Q1:p+01GO2S8ZQ2yQ1:Q3=Q7zQ7xO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7gQ2zO4S8[Q3BQ2yQ1:Q2zQ7aQ2zO4S8\O4Q2{Q1:p+01HO2S8]Q2yQ1:Q3EQ3FQ7}O4O4Q2{Q1:p+01JO2S8^Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7eQ2zO4S8_Q4kQ80O4Q7~Q2yQ1:Q3NQ7tQ7wO4O4O4O4fqQ2AfpQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7iQ7kQ2zO4Q82Q2~O4Q8ZQ2yQ1:Q81Q4gQ7xO4O4Q8VQ2yQ1:Q2yQ1:Q8WQ7vQ84O4Q83Q2yQ1:Q3=Q7yQ7{O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q8_Q3BQ80O4Q7~Q2yQ1:Q3EQ3FQ7wO4O4Q8]Q2yQ1:Q2yQ1:Q8\Q6KQ7}O4Q7|Q2yQ1:Q3NQ7gQ7uO4O4O4O4S8`foQ6^fnQ2Cp,1mQ2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q1;Q1QO1S8aO1O1O1O1S8bO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8cQ2rQ1?Q8cO2O3S8dg03<CQ6FQ2pQ1=Q1PQ8aO1Q2rQ1=Q1PQ8bO1O2O3Q2pQ1=Q6GQ2rQ1=Q6GO2O3Q8IO4S8eQ1lQ1|Q8`foQ1~Q19Q1PQ12Q12Q1;Q6\O1O1O1O1S8fO2S8gfnQ2CQ8QQ2DQ1IO1O7S8hQ3\Q4\Q2{Q1@Q8dO2S8iO2Q1AQ4\Q4^Q1IQ6^O2Q8iO3dQ4`Q1AQ4=Q4aQ8dO1Q4_O3dQ3\Q4dQ2{Q4cQ1MQ4bQ1BQ8eQ1lO4O2S8jO2Q1AQ4dQ4fQ8dO1Q8jO3dg03<oQ1IQ2DQ1IO1p,1mQ8TQ4LQ8MQ8QQ1{Q3ZQ3sQ1MQ3rQ1{Q3fQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7uQ7gQ2zO4Q7|Q2~O4Q8]Q2yQ1:Q8\Q4gQ7}O4O4Q8^Q2yQ1:Q2yQ1:Q8_Q82Q80O4Q7~Q2yQ1:Q3=Q7tQ7wO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q8YQ3BQ81O4Q8ZQ2yQ1:Q3EQ3FQ7xO4O4Q8VQ2yQ1:Q2yQ1:Q8WQ6KQ84O4Q83Q2yQ1:Q3NQ7yQ7{O4O4O4O4fpQ4<Q19Q6^Q3^O3foQ2CO5f0O4O2pB0124Q3ZQ1wQ8hO2S8kf0Q6>Q8kO1O;g03>Rp,4CE__p,4RN__p,2stp,1mp,2scQ21p,2mrO1p,2MRp,2SCO8Q2Ep,4CE__p,4RN__Q2FQ8Lp,1mQ8FQ8OQ22O1S8lO3O4Q3\Q1{Q8QO2Q1AQ1{Q8Lp,1mQ4SQ2fO1S8mQ8lO3S8nQ8QO3Q2LQ1{Q8nQ1{Q1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7}Q7vQ2zO4Q8]Q2~O4Q2{Q1:p+01LO2S8oQ2yQ1:Q8[Q4gQ8\O4O4Q2{Q1:p+01NO2S8pQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ7tQ2zO4S8qQ8ZQ8_O4Q8^Q2yQ1:Q3=Q7|Q80O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ7zQ2zO4S8rQ3BQ8YO4Q8XQ2yQ1:Q3EQ3FQ81O4O4Q2{Q1:p+01MO2S8sQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ7yQ2zO4S8tQ4kQ8WO4Q8VQ2yQ1:Q3NQ82Q84O4O4O4O4ftQ2AfsQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q7wQ7tQ2zO4Q7~Q2~O4Q8^Q2yQ1:Q8_Q4gQ80O4O4Q8oQ2yQ1:Q2yQ1:Q8[Q83Q8\O4Q8]Q2yQ1:Q3=Q7vQ7}O4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q8tQ3BQ8WO4Q8VQ2yQ1:Q3EQ3FQ84O4O4Q8XQ2yQ1:Q2yQ1:Q8YQ6KQ81O4Q8ZQ2yQ1:Q3NQ7zQ7xO4O4O4O4frQ8gfqQ2Cf0Q2DQ1IO1O7O3pB012?Q3\Q1BQ4TQ8EQ1zQ8lO2S8uO1S8vO2Q1AQ1BQ8vQ8vO3Q1AQ4PQ8uQ4LO3S8wg03@;Q1BQ1Bp-0pB1000pB1124g03@jS8xQ1BQ1Bp-0pB1000Q1AQ1BO1Q8xQ1Bp-0Q1AQ1BO1g03AQS8yO4S8zO4Q1AQ1BO1g03AjQ1BQ1AQ1BO1g03BSQ1BQ1AQ1BO1g03CEQ1BO1O3O3Q8xQ1BQ1Bp-0pB1000Q1AQ1BO1Q8xQ1Bp-0Q1AQ1BO1g03D6S8{O4S8|O4Q7?g03DTS8}Q1BQ1Bp-0pB1000Q1AQ1BO1Q1AQ1BO1g03EGQ1BQ1AQ1BO1O2S8~Q8zQ8|Q8}Q1Bp-0Q1AQ1BO1Q1AQ1BO1Q8~Q8yQ8{g03F4O8O8Q8vQ6Vg03FeQ4PQ1BpB112BQ8xQ4PQ1BQ1AQ4PO1Q1AQ1BO1O4S90g03GRQ4PQ1BpB112BQ90g03HHQ4PQ1BQ1AQ1BO1g03I?Q1BO1O4O3Q4TQ8uQ4Lf0O7S91Q8vQ8vg03InQ1BQ8vO2O=i2P5lemmapB012Pg03JZQ22O1S92f0O2Q1AQ1BQ6VQ8vO3Q8wg03L2Q1BQ1AQ1BO1g03LeQ1BO1Q6VQ8vQ6VQ91O7pB012PQ92f0O2Q1AQ1BQ6VQ6VO3S93g03MUQ2lp,1mp,1mQ2fQ8lfoQ6nQ6mg03O0Q93Q1AQ1BQ1VQ1VO3S94Q8>Q1BQ1BQ1AQ1BO1Q1Bf0pB0124Q1AQ1BO1Q1BQ1BQ8?Q5OO1pB012@pB0124Q6VQ1Bf0pB0124Q1VO1S95Q8@Q4PQ1BQ1BQ1BQ4TQ4TQ1Bf0pB0124Q1Bf0pB0124Q8AQ4LQ1VQ6WO<S96Q6VQ95Q96O<f1O4S97Q94Q6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~p-0Q1BQ1JQ70g03OWg03PCS98Q1BQ3yO2S99g03Plg03QXQ1BQ99Q98Q1BQ3zO2O3g03RAO2O2Q1YQ70O1O3S9:Q3tQ70O1Q71Q72Q1BO1Q73Q74Q1BO1Q75Q76Q76Q77Q78Q74Q1BO1Q75Q76Q76Q77Q7@g03RmQ74Q1BO1Q75Q76Q76Q77f3O6S9;O7Q2BQ76O1Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7<Q7=g03SQS9<Q1BQ9<Q1BQ7;Q1BQ2dO2Q7;Q1BQ1SO2O3g03T4Q1BQ7;Q1BQ1VO2S9=Q7>O3O3S9>O4Q7?O7O8Q7FQ7GpB212DpB212EpB212FpB012Gi2Q4__p1pB012Qp-0Q1BQ1^Q7Hf1O2Q1bQ1DQ1NQ2eQ1UQ1Vf1O2O2S9?O2pB1000pB112GpB112Qf0Q8;p,2scp,2SCO3pB212HpB212IpB212JpB212KpB212Li2R4LEN0pB212RpB212MQ1bQ1DQ2fO2eQ2LQ1BQ6VQ1BQ1bQ1NQ2ff0O2Q2_O2pB0122Q6nQ6mQ87Q1bQ1NQ2fQ6VO2S9@Q2_O2S9AQ1bQ2kQ2_O2Q8>Q1BQ1BQ1bQ1Bf0pB0124Q1bQ1BQ1BQ8?Q1bf1f0O2O1pB012@pB0124S9BQ9@Q2kg03TWQ1BQ1BQ1BQ1BQ1BQ1BQ1NQ1Bf0pB0124Q1Bf0pB0124Q1Bf0pB0124Q1NQ1BQ1BQ3\Q1Bg03U=Q1BQ1Bg03U`Q1Nf1f0O2O4O2pB0123pB012BQ2fQ2fQ3\Q1BQ2fO2Q6VQ1VQ96OBS9CQ2_Q2_Q3\Q1BQ2_O2O<Q97Q94Q6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~p-0Q1BQ9:Q3tQ70O1Q71Q72Q1BO1Q73Q74Q1BO1Q75Q76Q76Q77Q78Q74Q1BO1Q75Q76Q76Q77Q9;Q8BO7Q2BQ76O1Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ9<Q1BQ9>Q9=O3S9DQ7=Q7DO4Q7?O7O8Q7FQ7GpB212DpB212EpB212FpB012GpB012Qp-0Q1BQ1^f1Q8DO2Q1bQ1NQ9?Q1VO2Q2_O2pB1000pB112GpB112Qf0Q86p,2scp,2SCO3pB212HpB212IpB212JpB212KpB212LpB212RO4pB212MQ9AeQ6Vf0O6Q2LQ1BQ6VQ1Bg03VDS9EQ2lQ2ff0O3pB0122Q6nQ6mQ87Q1eQ1^Q1bQ2fQ2fO2S9FQ1bQ9@Q2kO2S9GO2S9Hg03WZS9IO2Q1eQ1^Q9FQ1bQ2kQ2kO2S9JO2S9KQ9IO2g03X7Q9HQ9IQ9KQ9IQ8<Q9FQ9GQ9FQ9JQ8=Q9FQ9FQ3\p-0Q9FO2O3Q8>Q1BQ1BQ1bQ1Bf0pB0124Q1bQ9BQ9@Q2kQ9CQ2kQ2kQ3\Q1BQ2kO2O<O6Q8?Q9IO1O6Q97Q94Q6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~p-0Q1BQ1YQ70O1Q3tQ70O1Q71Q72Q1BO1g03X_Q74Q1BO1Q75Q76Q76Q77Q78Q74Q1BO1Q75Q76Q76Q77Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ9>Q7=Q9>O4Q7?O7Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ9DQ7=Q9DO4Q7?O7O7Q9;O7Q7FQ7GpB212DpB212EpB212FpB012GpB012Qp-0Q1BQ1eQ1^Q1bQ1NQ2eQ1UQ1Vf0O2O2S9LQ9LO2Q1bQ1NQ9LQ1VO2S9MQ9MO2O2f1O2pB112GpB112Qf0Q9Ip,2scO2pB212HpB212IpB212JpB212KpB212LpB212RO4pB212MQ9EQ2lQ2fQ6VO3S9NeQ9NeQ6Vf0O6O9Q1\Q2lp,1mQ8nO3g03YCQ1Ip,1mp,1mQ8mQ8lfoO6Q1]Q1Ip,1mQ8nO3g03Z^Q1Ip,1mQ8mQ8lfrf8O6Q1HQ1IQ8nO2Q8nQ1{Q3\Q1{f0O2Q1AQ1{f0Q8nO3Q4oQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q8YQ8VQ2zO4Q2{Q1:p+01OO2S9OQ2~O4Q2{Q1:p+01SO2S9PQ2yQ1:Q2yQ1:Q2zQ83Q2zO4S9QQ4gQ8rO4O4Q2{Q1:p+01UO2Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ8ZQ2zO4S9RQ8pQ2yQ1:Q2zQ82Q2zO4S9SO4Q2{Q1:p+01QO2S9TQ2yQ1:Q3=Q8XQ8tO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2zQ8]Q2zO4Q3BQ2yQ1:Q2zQ7|Q2zO4S9UO4Q2{Q1:p+01RO2S9VQ2yQ1:Q3EQ3FQ8qO4O4Q2{Q1:p+01TO2S9WQ2yQ1:Q2yQ1:Q2yQ1:Q2zQ7~Q2zO4S9XQ4kQ2yQ1:Q2zQ7vQ2zO4S9YO4Q2{Q1:p+01PO2S9ZQ2yQ1:Q3NQ8^Q8[O4O4O4O4f{Q2AfzQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121S9[Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q8WQ8ZQ2zO4Q8sQ2~O4S9\Q9TQ2yQ1:Q9SQ4gQ8tO4O4Q9PQ2yQ1:Q2yQ1:Q9QQ8oQ8rO4Q9OQ2yQ1:Q3=Q8VQ8YO4O4S9]O4S9^Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q9XQ3BQ9YO4Q9ZQ2yQ1:Q3EQ3FQ8[O4O4S9_Q9VQ2yQ1:Q2yQ1:Q9UQ6KQ8qO4Q8pQ2yQ1:Q3NQ8]Q8_O4S9`O4O4S9aO4S9bfyQ8gfxQ2Cf1Q2DQ1IO1Q2pQ1?Q1PQ1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q15O1O1O1S9cO1O1O1O1O1O1O1O1O1O1O1O1O1S9dO1O1O1O1O1O1O1O1S9eQ2rQ1?Q9eO2O3S9fg02=iQ2pQ1=Q1DQ2rQ1=Q1PQ9dO1O2O3Q2pQ11Q8aO1S9gQ1PQ9cO1S9hQ2rQ9gQ9hO2O3S9iO2S9jQ1lQ1|Q9bfyQ2AfxQ2Cf1Q2DQ1IO1O7S9kQ3\Q4\Q2{Q1@Q9fO2S9lO2Q1AQ4\Q4^Q1IQ8gO2Q9lO3dQ4`Q1AQ4=Q4aQ9fO1Q4_O3dQ3\Q4dQ2{Q4cQ1MQ4bQ1BQ9jQ1lO4O2S9mO2Q1AQ4dQ4fQ9fO1Q9mO3dQ57Q1:Q3ZQ1wQ1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q8_Q8]Q2zO4Q8pQ2~O4Q9VQ2yQ1:Q9UQ4gQ8qO4O4Q9WQ2yQ1:Q2yQ1:Q9XQ8sQ9YO4Q9ZQ2yQ1:Q3=Q8^Q8[O4O4O4S9nQ2CQ2yQ1:Q2yQ1:Q2yQ1:Q9RQ3BQ9SO4Q9TQ2yQ1:Q3EQ3FQ8tO4O4S9oQ9PQ2yQ1:Q2yQ1:Q9QQ6KQ8rO4Q9OQ2yQ1:Q3NQ8VQ8YO4S9pO4O4O4S9qfzf0fyQ2Cf2Q2DQ1IO1O7O2pB012@Q4<Q19Q8gQ3}Q9gQ19Q9iO3O3Q2Ag02>UQ8fQ2@Q9gQ9iQ3\Q1BQ2@O2O5O4g02?oQ1IQ9[Q9kg03\9Q1{Q1{Q1^Q1AQ1wQ1|Q9qfzQ2AfyQ2Cf2Q2DQ1IO1O7Q1|Q2yQ1:Q9nQ2CQ2yQ1:Q9oQ9PQ2yQ1:Q2yQ1:Q9QQ4kQ8rO4Q9OQ9pO4O4O4fzQ2AfyQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120f1Q3VQ1AQ1wQ9kQ1|Q2yQ1:Q9^Q2CQ2yQ1:Q9_Q9VQ2yQ1:Q2yQ1:Q9UQ4kQ8qO4Q8pQ9`O4O4O4fyQ2AfxQ2Cf1Q2DQ1IO1O7O3S9rQ1^Q1\Q4lp,1mf1O3S9sQ1^Q1]Q1Ip,1mf1O3S9tQ1^Q1HQ1If1O2S9uQ2Ep,4CE__p,4RN__Q2Ff1O4S9vO2S9wO2S9xO2Q3\Q1wQ1|Q2yQ1:Q2yQ1:Q2yQ1:Q9\Q9TQ2yQ1:Q9SQ2{Q1:Q1~Q19Q25O2O2Q8tO4O4Q9PQ9]O4Q2CQ9aO4fyQ2AfxQ2Cf1Q2DQ1IO1O7O2Q9reQ3VQ9sQ9xf4Q3VQ9tQ9wf3Q3VQ9uQ9vf2f9O4O4O4O4O4O4OBi2S3Em'pB212Si2T2m0pB212Ti2U2MIpB212Ui2V2WMpB212Vi2W2MUpB212Wi2X3LENpB212XpB212XpB212XQ8Qf0O6pB212Ni2Y3MR2pB212YOBi2Z3sfEpB212Zi2[3SOKpB212[i2\3_H2pB012\i2]3_H1pB012]i2^4ACTSpB012^f1f0O2n2011000010121000000pB012Ni2_3_H0pB012_f1f0O2n2011000010121000000pB012Nf1f0O2n2001000010121000000pB012Ni2`2_HpB012`f1f0O2n2001000010121000000pB212NpB212ApB212ApB212NpB212ApB212NpB012An0112>01020101f0O1pB212ApB212>OBOBQ2wQ23Q1Fp,2mrO1O1O1g02AFS9yp,4CE__Q1Fp,2mrO1Q6nQ6mQ6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~Q1BQ1YQ70O1Q3tQ70O1Q71Q72Q1BO1Q73Q74Q1BO1Q75Q76Q76Q77Q78Q74Q1BO1Q75Q76Q76Q77Q7@Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7>Q7AQ7BQ1BQ7CQ1?O3O4Q7?O7O7Q2BQ76O1Q7EO8Q7FQ7GpB212DpB212EpB212FpB012GQ1BQ1^Q7HQ1_f0Q6sO2O2Q7JpB1000pB112Gf0Q1Fp,2mrO1p,3FRRO2pB212HpB212IpB212JpB212KpB212LpB212MO3O6OBpB212ZpB212ApB212NpB212ApB212NpB212ApB212NpB012AQ1AQ4=Q4yQ4_O3Q5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=Q5HQ4_O3pB0122f1Q1Df0O6Q1AQ4=Q5IQ4_O3Q5FQ5EQ3]Q1BQ5DQ1BQ1AQ4=Q5JQ4_O3pB0122f1Q1Df0O6Q1AQ4=Q5KQ4_O3Q7[Q7\Q5UQ1EQ5VO1Q7MQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q2yQ1:Q6SQ2CQ2yQ1:Q6:Q5gQ2yQ1:Q2yQ1:Q5hQ4kQ5?O4Q5>Q6;O4O4O4fUQ2AfTQ2Cf0Q2DQ1IO1O7O3Q4mO2pB0120O2pB0121Q1|Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q2yQ1:Q3IQ3DQ2zO4Q4hQ2~O4Q5rQ2yQ1:Q5@Q4pQ47O4O4Q5oQ2yQ1:Q5xQ5AQ2yQ1:Q3=Q3HQ3AO4O4O4Q2CQ2yQ1:Q2yQ1:Q2yQ1:Q5hQ3BQ5?O4Q5>Q2yQ1:Q3EQ3FQ3kO4O4Q5lQ2yQ1:Q2yQ1:Q5kQ3hQ4jO4Q5=Q2yQ1:Q3NQ31Q36O4O4O4O4fSQ50fRQ2Cp,1mQ2DQ1IO1O7O3f0Q5CO1O2pB212ApB212NpB212ApB212NpB212ApB212NpB012An0112>01020101f0O1pB212ApB212>OBQ2wQ23Q1DO1O1Q9yp,4CE__Q1DQ6nQ6mQ6qQ6tQ6xQ6yQ6zQ6|Q6}Q6~Q1YQ70O1Q3tQ70O1g02OWQ1BO1Q72Q1BO1Q78Q74Q1BO1Q75Q76Q76Q77Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7<Q7=Q7<O4Q7?O7Q79Q74Q1BO1Q75Q76Q76Q77Q7:Q1BQ7<Q7AQ7DO4Q7?O7O7Q7FQ7GpB212DpB212EpB212FQ1^Q1bQ1DQ1DO2Q6{O2f0pB212HpB212IpB212JpB212KpB212LpB212MO3O6O6i2a2RFpB212ai2b2CHpB212bpB212bQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|Q1}fbfaf`f_f^f]f\Q20f[Q22Q26Q27fXfWfVfUfTfSfRQ28Q29Q2;Q2<fQfPfOfNfMfLfKfJOOfIQ2AfHQ2Cf0Q2DQ1IO1O7O3Q2HO2pB0120O2pB0121Q1|Q1}f`f_f^f]f\f[fZQ20fYfXfWQ27fVfUfTfSfRfQfPQ28Q29Q2;Q2<fOfNfMfLfKfJfIfHOOfGQ2JfFQ2Cp,1mQ2DQ1IO1O7O3epB012_pB012`f1f0O2n2001000010121000000pB012Ni2c2GIpB012cf1f0O2n2111000010121000000pB012Ni2d2GCpB012df1f0O2n2011000010121000000pB012Ni2e4GpospB012ef1f0O2n2011000010121000000pB212NpB212VpB212WQ1vQ1IQ1wQ1xQ1{Q1{Q1^Q1AQ1wf1Q1|g02BlS9zfOfNfMfLfKfJfIfHQ22Q26Q27fEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OJf6Q2Af5Q2Cf0Q2DQ1IO1O7O3Q2HO2pB0120O2pB0121Q1|Q9zfMfLfKfJfIfHfGfFfEfDQ27fCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OJf4Q2Jf3Q2Cp,1mQ2DQ1IO1O7O3epB012Ui2f4FRNZpB012fi2g3AV0pB012gi2h2fcpB012hi2i1FpB012ii2j2t6pB012ji2k2t5pB012ki2l2t4pB012li2m2t3pB012mi2n3s11pB012ni2o3s10pB012oi2p2s9pB012pi2q2s8pB012qi2r2s3pB012ri2s2s2pB012si2t2a7pB012ti2u2a6pB012ui2v2a5pB012vi2w2a4pB012wi2x2a3pB012xi2y2a1pB012yi2z2a0pB012zi2{2s1pB012{i2|2t2pB012|i2}2t1pB012}i2~2t0pB012~i302tppB0130i312gppB0131i322sppB0132i332rapB0133i34<CEIL_RANGE__pB2134o").
Qed.
End T1.



Section DEQ.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis HA : active st sc = Some g.
Hypothesis AV0 : m_avail mr = 0.
Hypothesis FR0 : m_freed mr = 0.


Lemma rdeq_self_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_next mr = Some g -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (wz 0) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21670) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (put_meta g (clr mr) (set_active sc None st)) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21518) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until fc. intros GN MI. unfold rt1_regs. rewrite GN. unfold pw. cbn [oconc]. fold G. unfold wz.
  pose proof (munch_refl [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  unfold RCTX, RMLOCK, RSSP_GUARD in *.
  
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step.
  
  pose proof MR as (_ & (_ & ACTS & _) & _).
  pose proof (u64arr_store_ok psegs _ _ (actives st) sc (Z_to_bv 64 (370576 + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa, RCTX; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (rmrep_set_active st mX sc None MR SC) as MR1; unfold RCTX in MR1 end.
  rraw_store_finish0 (370576 + 80 + 8 * sc) (le8 (pw st None)) MU WM SOK.
  set (st1 := set_active sc None st) in MR1.
  assert (MS1 : meta_slot st1 g) by (apply meta_slot_set_active; exact MSL).
  
  rmeta_open G MUg WMg.
  rmchunk MR1 MS1 CH. change (conc st1 g) with G in CH. change (get_meta_rec st1 g) with mr in CH.
  st1. st1.
  rmeta_close2 MR1 MS1 MUg WMg CH (put_meta g (clr mr) st1) MR2 GN GN.
  
  pose proof (rmrep_active_read _ _ sc (wa (370576 + 80 + 8 * sc)) MR2 SC eq_refl) as RDA.
  change (active _ sc) with (active st1 sc) in RDA. unfold st1 in RDA. rewrite active_set_active, Z.eqb_refl in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. unfold wz.
  
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR2].
Qed.


Lemma rdeq_other_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (nx pv : aptr),
  m_next mr = Some nx -> m_prev mr = Some pv -> nx <> g -> pv <> g -> meta_slot st nx -> meta_slot st pv ->
  mem_inv psegs m ->
  let st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st in
  let st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1 in
  let st3 := set_active sc (Some nx) st2 in
  let st4 := put_meta g (clr mr) st3 in
  evt psegs (fun ms' => exists (a1' : word) m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st nx)) a1' (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21558) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40); (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40)]%Z m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep st4 m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21518) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until pv. intros GN GP NEn NEp MSn MSp MI st1 st2 st3 st4. unfold rt1_regs. rewrite GN. unfold pw. cbn [oconc]. fold G. unfold wz.
  pose proof (munch_refl [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8); (G, G + 40); (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (rmeta_slot_bounds st m nx MR MSn) as (Npos & NC & NI & _ & _).
  pose proof (rmeta_slot_bounds st m pv MR MSp) as (Ppos & PC & PI & _ & _).
  assert (NEG : conc st nx <> G) by (intros E; apply NEn; eapply rconc_meta_inj; [exact MR| exact MSL| exact MSn| exact E]).
  unfold RCTX, RMLOCK, RSSP_GUARD in *.
  
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. apply NEG. exact K. } clear K.
  
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. rewrite GN, GP in CH. cbn [oconc] in CH.
  step. clear CH.
  
  rmeta_open (conc st pv) MUp WMp.
  rmchunk MR MSp CH.
  st1.
  rmeta_close2 MR MSp MUp WMp CH st1 MR1 GP GN.
  assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta; exact MSL).
  assert (MSn1 : meta_slot st1 nx) by (apply meta_slot_put_meta; exact MSn).
  
  rmchunk MR1 MSg1 CH. unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
  fold mr in CH. rewrite GN, GP in CH. cbn [oconc] in CH. fold G in CH.
  step. step. clear CH.
  
  rmeta_open (conc st nx) MUn WMn.
  rmchunk MR1 MSn1 CH.
  st1.
  rmeta_close2 MR1 MSn1 MUn WMn CH st2 MR2 GP GN.
  assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
  
  pose proof (rmrep_active_read st2 _ sc (wa (370576 + 80 + 8 * sc)) MR2 SC eq_refl) as RDA.
  change (active st2 sc) with (active st sc) in RDA. rewrite HA in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. change (conc st2 g) with G. unfold wz.
  
  step. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. } clear K.
  
  rmchunk MR2 MSg2 CH. unfold st2 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEn; symmetry; exact E).
  unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
  fold mr in CH. rewrite GN, GP in CH. cbn [oconc] in CH. fold G in CH.
  step. clear CH. step.
  
  pose proof MR2 as (_ & (_ & ACTS & _) & _).
  pose proof (u64arr_store_ok psegs _ _ (actives st2) sc (wa (370576 + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa, RCTX; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (rmrep_set_active st2 mX sc (Some nx) MR2 SC) as MR3; unfold RCTX in MR3 end.
  rraw_store_finish0 (370576 + 80 + 8 * sc) (le8 (pw st2 (Some nx))) MU WM SOK.
  fold st3 in MR3.
  assert (MSg3 : meta_slot st3 g) by (apply meta_slot_set_active; exact MSg2).
  
  rmeta_open G MUg WMg.
  rmchunk MR3 MSg3 CH. change (conc st3 g) with G in CH.
  replace (get_meta_rec st3 g) with mr in CH.
  2:{ unfold st3, st2, st1. rewrite rec_set_active. rewrite (get_meta_rec_put_other _ nx) by (intros E; apply NEn; symmetry; exact E). rewrite (get_meta_rec_put_other _ pv) by (intros E; apply NEp; symmetry; exact E). reflexivity. }
  rewrite GN, GP in CH. cbn [oconc] in CH.
  st1. st1.
  rmeta_close2 MR3 MSg3 MUg WMg CH st4 MR4 GN GN.
  
  pose proof (rmrep_active_read _ _ sc (wa (370576 + 80 + 8 * sc)) MR4 SC eq_refl) as RDA.
  change (active st4 sc) with (active st3 sc) in RDA. unfold st3 in RDA. rewrite active_set_active, Z.eqb_refl in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. change (conc st4 nx) with (conc st nx). unfold wz.
  
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. lia. } clear K.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR4].
Qed.
End DEQ.



Section M.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let f := m_freed mr.
Hypothesis MR : rmrep st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis FRR : 0 <= f < 2^32.
Hypothesis MW : mw_ok mr.


Lemma rm_act_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  full_skip st g = false -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1' a2' (wz (sxv f)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21584) fc None m (seg_rom psegs))
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21558) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RASlot_W4 ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2S1>Q10Q11Q17O1S1?O1S1@g006kS1Ag0188S1Bg03\Sp,2stp,1gO2g01YoS1CO3g009Zg00:oS1Dp,1mO2g00<Dp,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00>0S1Eg00>KS1Fg009<S1Gg00>gp,2stp,1gO2S1HO2S1IQ1Eg00@=S1Jg00@YS1KQ1Hg00A6S1LQ12Q12Q12Q1<O1S1MO1O1S1NO1O2S1Og00ATp,4CE__O1O2S1PQ1Eg00C3Q1JQ1OQ1LQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1S1QO1O1S1RO1O1O1O1O1O2Q1JQ1LQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1<O1S1SO1O1S1TO1S1UO1S1VO1O1O1O1O1O1O1O1O1O1O1O1Q1HO2O2S1WQ1EQ1Ag007ES1Xg00CMS1YQ1HQ1LQ14O1S1ZO2Q1GO3S1[g00CmQ1YQ1HQ1LQ1RO1O2Q1LQ12Q12Q12Q1;Q13O1O1S1\O1S1]O1S1^O1O2S1_O2S1`O2S1aO2S1bO2Q1EQ1IQ1bg00DIS1cQ1Dg00E[S1dg02USS1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2g00FbS1fg00H5S1gfQfPfOfNfMfLfKg00IHS1hQ19p,2scO2S1ifJQ1hQ19p,1GO2S1jf1f0g00InS1kg00KGS1lp,1fO1O1S1mQ1hQ19Q1LQ12Q13O1O1S1nO2S1ofEfDfCfBfAQ1hQ19g00LeO2S1pQ1hQ19Q1KQ1Kg00NHQ1LQ12Q1NO1O1S1qO2g00OeS1rQ1LQ15O1p,2scO2S1sO2O2S1tQ1hQ19g00PBS1uO2S1vQ1hQ19Q1KQ1uQ1sO2O2S1wf@f?f>f=f<f;f:f9OOf8Q1hQ19Q1LQ12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q16O1O1O1O1O1S1xO1O1O1O1O1O1O1O1O1S1yO2S1zf7g00QaS1{Q1:O1S1|p,1mg00RCS1}Q1DO1O7O3i203a2'pB0120O2i213a1'pB0121O2i223ms'pB0122Q1fQ1gfNfMfLfKfJfIfHQ1ifGQ1jfFfEfDfCfBfAf@f?f>Q1pQ1tQ1vQ1wf=f<f;f:f9f8f7f6OOf5Q1hQ19Q1LQ12Q12Q12Q1;Q1;Q12Q1;Q12Q1xO1O1S1~O1O1O1S20O1O1O1O1O2S21f4Q1|p,1mQ1}Q1DO1O7O3f0Q1IQ1bQ1EQ1PQ1aQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfUfTfSfRfQfPfOQ1ifNQ1jf1f0Q1mQ1ofIfHfGfFfEQ1pQ1tQ1vQ1wfDfCfBfAf@f?f>f=OOf<Q1zf;Q1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfRfQfPfOfNfMfLQ1ifKQ1jfJfIfHfGfFfEfDfCfBQ1pQ1tQ1vQ1wfAf@f?f>f=f<f;f:OOf9Q21f8Q1|p,1mQ1}Q1DO1O7O3f0Q1PQ1aQ1EQ1WQ1`Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfYfXfWfVfUfTfSQ1ifRQ1jf1f0Q1mQ1ofMfLfKfJfIQ1pQ1tQ1vQ1wfHfGfFfEfDfCfBfAOOf@Q1zf?Q1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfVfUfTfSfRfQfPQ1ifOQ1jfNfMfLfKfJfIfHfGfFQ1pQ1tQ1vQ1wfEfDfCfBfAf@f?f>OOf=Q21f<Q1|p,1mQ1}Q1DO1O7O3f0Q1WQ1`Q1EQ1[Q1_Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gf]f\f[fZfYfXfWQ1ifVQ1jf1f0Q1mQ1ofQfPfOfNfMQ1pQ1tQ1vQ1wfLfKfJfIfHfGfFfEOOfDQ1zfCQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfZfYfXfWfVfUfTQ1ifSQ1jfRfQfPfOfNfMfLfKfJQ1pQ1tQ1vQ1wfIfHfGfFfEfDfCfBOOfAQ21f@Q1|p,1mQ1}Q1DO1O7O3f0Q1[Q1_g03^;p,4CE__p,2mrp,2MWO3Q1EQ1JQ1Gg01LmS22p,2mrO1O2Q1FQ22p,2mrO1g00[CS23Q1nQ1LQ18O1S24O2S25O2S26O2p,2MWg03_dp,2mrO1Q1EQ1EQ1JQ1Gg03aCS27p,2mrO1O2Q1JQ27p,2mrO1Q1LQ1;Q1;Q1;Q1;Q13O1O1S28O1O1S29O1S2:O2O2S2;Q1EQ1EQ1JQ1Gg03b_S2<p,2mrO1O2Q1JQ2<p,2mrO1Q1LQ13O1O2O2S2=Q1EQ1EQ1JQ1Gg03d;S2>p,2mrO1O2Q1JQ2>p,2mrO1Q1LQ1;Q29O1S2?O1O2O2S2@Q1EQ1JQ1Gg03eXS2Ap,2mrO1O2Q1FQ2Ap,2mrO1Q23Q1nQ1LQ12Q12Q1;Q1\O1S2BO1O1O1S2CO2S2DO2O2S2EO2S2FO2S2GQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfcfbfaf`f_f^f]Q1if\Q1jf1f0Q1mQ1ofWfVfUfTfSQ1pQ1tQ1vQ1wfRfQfPfOfNfMfLfKOOfJQ1zfIQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gf`f_f^f]f\f[fZQ1ifYQ1jfXfWfVfUfTfSfRfQfPQ1pQ1tQ1vQ1wfOfNfMfLfKfJfIfHOOfGQ21fFQ1|p,1mQ1}Q1DO1O7O3f0Q2;Q2GQ1EQ2=Q2FQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfgfffefdfcfbfaQ1if`Q1jf1f0Q1mQ1of[fZfYfXfWQ1pQ1tQ1vQ1wfVfUfTfSfRfQfPfOOOfNQ1zfMQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfdfcfbfaf`f_f^Q1if]Q1jf\f[fZfYfXfWfVfUfTQ1pQ1tQ1vQ1wfSfRfQfPfOfNfMfLOOfKQ21fJQ1|p,1mQ1}Q1DO1O7O3f0Q2=Q2FQ1EQ2@Q2EQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfkfjfifhfgfffeQ1ifdQ1jf1f0Q1mQ1of_f^f]f\f[Q1pQ1tQ1vQ1wfZfYfXfWfVfUfTfSOOfRQ1zfQQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfhfgfffefdfcfbQ1ifaQ1jf`f_f^f]f\f[fZfYfXQ1pQ1tQ1vQ1wfWfVfUfTfSfRfQfPOOfOQ21fNQ1|p,1mQ1}Q1DO1O7O3f0Q2@Q2Eg03g2p,4CE__Q27p,2mrO1g00gZS2HQ1Xg01KTS2Ip,2mrO1O2Q1AQ1Xp,1fQ2Ip,2mrO1O3S2JeS2KQ2JQ2HQ1XQ1HO2Q1AQ1Xp,1GQ1HO3S2LeS2MQ2Lg01foS2NQ1nQ2CO2S2OQ1FQ1GQ1nO2S2PQ1JQ1GQ2CO2Q1FQ1GQ2DO2pB1000pB1000S2QQ1JQ1GQ1nO2S2Rg01gWS2Sg01h3S2TQ1nQ2Cf1O3pB0000i232HapB0123S2UQ2RQ2SQ1JQ1GQ2DO2pB1000pB1123S2VQ2NQ1nQ1LQ17O1S2WO2S2XQ2PQ1JQ1GQ2WO2Q1FQ1GQ23Q1nQ2WO2S2YO2pB1000pB1000S2ZQ2RQ2SQ2TQ1nQ2Wf1O3pB0000pB0123S2[Q2RQ2SQ1JQ1GQ2YO2pB1000pB1123S2\Q2NQ1nQ24O2S2]Q2PQ1JQ1GQ24O2Q1FQ1GQ25O2pB1000pB1000S2^Q2RQ2SQ2TQ1nQ24f1O3pB0000pB0123S2_Q2RQ2SQ1JQ1GQ25O2pB1000pB1123S2`Q1Xg01NMS2ag01hWS2bO1g011^S2cQ2bO1g01iCQ1Xf1O2S2dg01iaS2eQ1XO1g01j?S2fg01jcS2gQ1XO1g01kNS2hg01kmS2iQ2ig01lMS2jg01lmS2kQ2gQ1XO1Q2hQ2iQ2iQ2jg01mQS2lQ2gQ1XO1Q2hQ2iQ2iQ2jg01n5S2mQ1Xg01n`S2nQ1XQ1GO2S2og01oCS2pg01ojS2qQ1XQ13O2S2rO4g020MS2sO7S2tQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2rQ2pQ2nQ1XQ2:O2O4Q2sO7O7S2uQ1{Q2iO1Q2uO8g0227Q2gQ1XO1Q2jO2S2vg022Yf0f2Q2HQ1Bg00mHS2wO2Q1AQ1Bg023Kf0f2O2Q2wO3dg0247Q1XQ1Gf1O3O4S2xi244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q1XQ1EQ1JQ1Gf0O2S2yQ1Jf0Q2:O2O2Q1EQ1JQ1Gf1O2S2zQ1Jf1Q2:O2O2pB1000pB1127f0Q27p,2mrO1fBO2i287__arithpB2128i297__sat12pB2129i2:7__sat13pB212:i2;7__sat14pB212;i2<7__sat15pB212<i2=7__sat16pB212=i2>7__sat17pB212>i2?5heq_GpB212?i2@5heq_fpB212@O3Q1EQ1FQ1Gg03h[Q27p,2mrO1O1S2{O2Q1FQ2{Q2YO2O2g00S`p,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00UIQ1Dp,1mQ1Hg00V`p,2stg00XAp,2stp,1gO2O2O4g00Y_S2|p,4CE__p,1fO2Q1EQ1JQ1GQ1lp,1fO1O2Q1FQ1lp,1fO1Q25O2O2Q2|p,4CE__Q2{O2Q1EQ1JQ1GQ1lQ2{O1S2}O2Q1FQ2}Q25O2O2g00[`Q1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfrfqfpfofnfmflQ1ifkQ1jf1f0Q1mQ1offfefdfcfbQ1hQ19Q1LQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1TO1O1O1O1S2~O1O1O1O1O1O1O1O1O1O1O2S30Q1hQ19Q1KQ1KQ1LQ12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q2~O1O1S31O1O1S32O1O1O1O1O1O1Q1qO2Q1sO2O2S33Q1hQ19Q1LQ12Q12Q12Q1;Q12Q32O1O1O1O1O1O1S34O2S35Q1hQ19Q1KQ34Q1sO2O2S36faf`f_f^f]f\f[fZOOfYQ1zfXQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gfofnfmflfkfjfiQ1ifhQ1jfgfffefdfcfbfaf`f_Q30Q33Q35Q36f^f]f\f[fZfYfXfWOOS37fVQ21fUQ1|p,1mQ1}Q1DO1O7S38Q1fg00]7S39Q1=Q1:g00]gS3:Q1=Q1LQ2BO1S3;g00^JS3<Q1=Q1LQ1;Q12Q1;Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q28O1S3=O1S3>O1O1O1O1O1S3?O1O1O1O1O1O1O1O1S3@O1O2O3S3Ag00_=S3BQ1hQ19p,1fO2S3CO1S3Dg00`OS3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:g00a<Q1:O1S3Fg00aiS3GQ1:fWO2Q3FO4Q3GQ1:fcO2S3HQ3FO4Q3GQ1:fiO2S3IQ3EQ1:Q3FQ3GQ1:Q36O2Q3FO4S3JO4S3KQ3GQ1:fmO2S3LQ3EQ1:Q3EQ1:Q3FQ3GQ1:f_O2Q3FO4S3MQ3GQ1:fgO2S3NQ3EQ1:Q3FQ3GQ1:f[O2Q3FO4S3OO4O4S3PQ3GQ1:foO2S3QQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:faO2Q3FO4S3RQ3GQ1:fhO2S3SQ3EQ1:Q3FQ3GQ1:f]O2Q3FO4S3TO4S3UQ3GQ1:fkO2S3VQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1KQ1LQ12Q12Q12Q12Q12Q1;Q1;Q31O1O1O1O1O1O1O1O1Q1sO2O2O2Q3FO4S3WQ3GQ1:feO2S3XQ3EQ1:Q3FQ3GQ1:fYO2Q3FO4S3YO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:fbO2Q3FO4S3ZQ3GQ1:Q1iO2S3[Q3EQ1:Q3FQ3GQ1:f^O2Q3FO4S3\O4Q3GQ1:flO2S3]Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q30O2Q3FO4S3^Q3GQ1:ffO2S3_Q3EQ1:Q3FQ3GQ1:fZO2Q3FO4S3`O4O4Q3GQ1:fnO2S3aQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:f`O2Q3FO4S3bQ3GQ1:Q1jO2S3cQ3EQ1:Q3FQ3GQ1:f\O2Q3FO4S3dO4Q3GQ1:fjO2S3eQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q35O2Q3FO4S3fQ3GQ1:fdO2S3gQ3EQ1:Q3FQ3GQ1:fXO2Q3FO4S3hO4O4O4S3iO4O5fVQ1hQ19Q1LQ12Q12Q1;Q20O1O1O1O1O2S3jfUQ1|p,1mQ1}Q1DO1O7S3kg00bKQ1Ag00bfS3lQ1:O1S3mg00cHQ38O1Q1|O3Q1Ag00dNS3nQ1dO1g00eVQ1DQ38O2S3og00fRS3pQ1dQ3kO2S3qO3Q2HQ3mQ1|O2g00h4S3rQ3nQ1dO1g00hRQ1}Q1DO1g00inQ1Dg00kIQ1hQ19Q1ZO2S3sg00l0S3tg00l\Q2wQ3AQ3:Q1=Q1LQ1MO1S3uQ3<Q1=Q1LQ3?O1O2O3Q3:Q11Q1]O1S3vQ1LQ3>O1S3wQ3<Q3vQ3wO2O3S3xO5S3yg00mhS3zQ37fVQ21fUQ1|O5O3p,1mO3O2Q3nQ1dO1Q1AQ3nQ1dO1f0Q3pQ1dQ1fQ39Q1=Q1:Q3AQ3DQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3hQ3gQ3FO4Q3eQ3JO4S3{Q3aQ3EQ1:Q3bQ3SQ3dO4O4S3|Q3GQ1:fpO2S3}Q3EQ1:Q3EQ1:Q3ZQ3IQ3\O4S3~Q3]Q3EQ1:Q3WQ3_Q3`O4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3HQ3FO4S40Q3[Q3MO4S41Q3LQ3EQ1:Q3^Q3NQ3OO4O4Q3QQ3EQ1:Q3EQ1:Q3RQ3cQ3TO4Q3VQ3EQ1:Q3fQ3XQ3YO4O4S42O4S43O4S44O5fWQ3jfVQ1|p,1mQ1}Q1DO1O7O2S45O3i2A1mpB012AQ3rQ1:g00nQS46Q1jg00omS47Q3vQ3xO2S48O2Q1:Q1AQ3nQ1dO1Q3ng010US49g0115S4:Q1:Q3lQ10Q11Q15O1O1S4;O1pB1000S4<O2S4=Q3nQ1dO1Q3lQ2cQ4;O1S4>Q3nQ4=O1S4?g012>S4@Q1Dp,1mf0g013CS4AQ4AQ4AQ4Ag013bS4BO1O1O1S4CO1S4DO4S4EQ3pQ4=g014AS4FQ4:Q4<Q3zQ39Q1=Q1:Q3Ag014aS4GQ1?Q19g015LS4HQ19g0165S4IQ1?g016SS4Jf0O1O4O3S4KQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3YQ3XQ3FO4Q3VQ3JO4S4LQ3QQ3EQ1:Q3RQ3IQ3TO4O4S4MQ3GQ1:fqO2S4NQ3EQ1:Q3EQ1:Q40Q3eQ3MO4S4OQ3LQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q33O2Q3FO4Q3NQ3OO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3gQ3FO4S4PQ3[Q3bO4S4QQ3aQ3EQ1:Q3^Q3SQ3dO4O4Q3}Q3EQ1:Q3EQ1:Q3ZQ3cQ3\O4S4RQ3]Q3EQ1:Q3fQ3_Q3`O4O4S4SO4S4TO4O5S4UfXg017SS4VQ19Q21Q3sO3fWQ1|O5p,1mO4O2Q1BQ4?g018XS4WQ1Df0Q4DO3g019`S4XQ4=O1S4Yg01:hS4ZQ4=O1S4[n0100000020000S4\i2B1xi2C2bsn10112B00021112C01Q49Q4:Q4<Q3nQ1dO1f0Q3pQ1dQ1fQ4:Q1>f1f4i2D1ci2E6c_regsi2F7c_fregsi2G4c_pci2H6c_fcsri2I6c_resvn0112D00015012E12F12G12H12IQ4:Q1>f1f3n0112D00015012E12F12G12H12IQ4:Q1:f1f2n0112D00015012E12F12G12H12IQ4:Q1@f1f1n0112D00015012E12F12G12H12IQ4:Q3mf1f0n0112D00015012E12F12G12H12If0Q1}Q1DO1O7O2i2J6resulti2K2m'n200112J00012112D12KS4]Q4ZQ1dO1Q4XQ1dO1i2L1rn10112L00031112J0000Q45O3i2M1bpB012MQ3rQ1:Q1hQ19Q1Kp,1GQ48O2O2Q1:Q1AQ3nQ1dO1Q3nQ4=Q3nQ1dO1Q3lQ4>Q4?Q4EQ3pQ4=Q4FQ4:Q4<Q3zQ4UfXQ3jfWQ1|O5p,1mO4O2Q4\n10112B00021112C01Q4]Q4ZQ1dO1Q4XQ1dO1n10112L00031112J0000Q45O3pB012MQ3rQ3lQ4>O1S4^Q3GQ4>g01<0g01=FS4_Q3CO1S4`O1O2Q4^Q1AQ3nQ1dO1Q3nQ4=Q3nQ1dO1Q3lQ4>Q4?f0Q3pQ4=Q4FQ4:Q4<Q3zQ39Q1=Q1:Q3AQ4KQ3EQ1:Q3EQ1:Q4MQ4NQ3EQ1:Q4OQ3LQ3EQ1:Q3WQ3NQ3OO4O4O4Q1|Q4TO4O5fXQ3jfWQ1|O5p,1mO4O2Q1BQ4?Q4WQ1DQ1hQ19Q1Kp,1GQ3wO2O2S4aQ4DO3Q4YQ4[n0100000020000n10112B00021112C01Q4]Q4ZQ1dO1Q4XQ1dO1n10112L00031112J0000Q45O3i2N1opB012NQ3rQ1:Q3DQ1:Q1AQ3nQ1dO1Q3pQ1dQ1fQ39Q1=Q1:Q3Af0Q44O5fWQ3jfVQ1|p,1mQ1}Q1DO1O7O2Q45O3pB012MQ2HQ3nQ1dO1Q3qO2Q4GQ1?Q19Q4HQ19Q4IQ1?Q4Jg01>\Q3CO1O1O4O3g01?mQ3CO1O6Q4@Q1Dp,1mQ4aQ4DO4g01AKQ1Dp,1mp,1Gg01BjS4bg01CJS4cg01D`S4dQ1hQ19g01F6S4ep,2stg01GMp,2mrO1O2O2O1Q4bQ4cQ4dQ1hQ19Q4ep,2stg01Hep,2mrO1O2O2O1Q4bQ4cQ4dQ1hQ19Q4ep,2stg01J=p,2mrO1O2O2O1Q4bQ4cQ4_Q1hQ19g007cp,2mrO1O2O1Q4bQ4cQ4`Q4bQ4cQ4dQ1hQ19Q22p,2mrO1O2S4fO1S4gQ2aQ4cO1O3O3O3O3O3O3S4hQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4AQ4DO1O1O1O1S4iO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4jQ4`Q4DQ4af2Q2HQ3lQ4cO1Q3GQ4cQ4`O2S4kO2Q1AQ3lQ4cO1g01NmQ4hQ4jO2Q4kO3eQ2Hg01PDS4lQ4DO2Q1AQ4lQ4Dg01PcQ4`O1O3eQ2HQ1:g01R8Q1Kp,1Gg01SHS4mQ4jO1O2O1S4nO2Q1AQ1:Q4aQ4nO3eO<O6Q1hQ19Q1Kg01ShS4oQ19Q1jO2S4pQ48O2O2g01TRS4qp,1GQ48O2O6Q4VQ19Q1jQ4GQ3vQ19Q3xO3O3g01V5S4rQ1jQ3vQ3xO3O6Q3og01WTQ1DQ37fVQ21fUQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q12Q12Q12Q3@O1O1O1O1O1O1O1O1S4sQ3<Q1?Q4sO2O3S4tQ3yQ1ZQ2HQ3lQ1@O1S4uQ3GQ1@Q4tO2S4vO2Q1AQ4ug01XmS4wQ1DQ21O2Q4vO3dQ2HQ1BQ1CO2S4xQ1AQ1Bg01ZOS4yQ4tO1Q1CO3dQ2HQ3lQ49g01[OS4zQ1XO2S4{O1S4|Q3GQ4{Q4FQ4zQ1XQ3yQ1ZO4O2S4}O2Q1AQ4|g01\;S4~Q4tO1Q4}O3dO>O6O4Q3rQ1:Q1mQ1:Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3OQ3NQ3FO4Q3LQ3JO4Q4NQ3EQ1:Q40Q3GQ1:f1O2S50Q3MO4O4Q3GQ1:fsO2S51Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3XQ3FO4S52Q3]Q3RO4Q3QQ3EQ1:Q3WQ3GQ1:Q1mO2S53Q3TO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3_Q3FO4S54Q3[Q3ZO4Q3}Q3EQ1:Q3^Q3GQ1:f0O2S55Q3\O4O4Q3GQ1:frO2S56Q3EQ1:Q3EQ1:Q4PQ3cQ3bO4Q3aQ3EQ1:Q3fQ3GQ1:Q1oO2S57Q3dO4O4O4O4fZQ1zfYQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122S58Q1fQ3EQ1:Q3EQ1:Q3|Q3}Q3EQ1:Q3~Q3]Q3EQ1:Q3WQ55Q3`O4O4O4Q1|Q43O4fWQ3jfVQ1|p,1mQ1}Q1DO1O7O3pB012Mg01\lS59Q1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3`Q3_Q3FO4Q3]Q3JO4S5:Q3}Q3EQ1:Q3ZQ50Q3\O4O4Q56Q3EQ1:Q3EQ1:Q4PQ3VQ3bO4Q3aQ3EQ1:Q3WQ53Q3dO4O4S5;O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q52Q3[Q3RO4S5<Q3QQ3EQ1:Q3^Q55Q3TO4O4Q4NQ3EQ1:Q3EQ1:Q40Q3cQ3MO4S5=Q3LQ3EQ1:Q3fQ57Q3OO4O4S5>O4O4fYQ1zfXQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q3EQ1:Q3EQ1:Q3PQ3QQ3EQ1:Q3UQ3VQ3EQ1:Q3WQ53Q3YO4O4S5?O4Q1|Q3iO4fVQ3jfUQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q18O1O1O1S5@O1S5AO1O1O1O1O1O1O1O1S5BO1O1O1O1O1O1O1O1S5CQ3<Q1?Q5CO2O3S5DQ3tg02JPQ2wQ3:Q1=Q1LQ1SO1S5EQ3<Q1=Q1LQ5BO1O2O3S5FQ3:Q1=Q3uQ3<Q1=Q1LQ5AO1O2O3Q3:Q3vQ2WQ3<Q3vQ2WO2O3S5GO5S5HQ1ZQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3KQ3LQ3EQ1:Q3MQ3GQ1:Q4fO2S5IQ3OO4O4Q3QQ5?O4Q1|Q3iO4fVQ1hQ19Q1LQ12Q12Q12Q12Q12Q1;Q1~O1S5JO1S5KO1S5LO1O1O1O1O2S5MfUQ1|p,1mQ1}Q1DO1O7S5NQ2HQ4uQ3GQ1@Q5DO2S5OO2Q1AQ4uQ4wQ1DQ3jO2Q5OO3dQ4xQ1AQ1BQ4yQ5DO1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ5HQ1ZO4O2S5PO2Q1AQ4|Q4~Q5DO1Q5PO3dg02GTQ1DQ1}Q1DO1p,1mQ4VQ19Q1jQ4GQ3vQ19Q5GO3S5QO3S5RQ4iQ4>Q4HQ19Q4IQ19Q4Jf0O1O4pB012CQ4fQ1:Q3pQ4=Q4FQ4:Q4<Q3zQ39Q1=Q1:Q5Ff0Q3EQ1:Q3EQ1:Q3|Q3}Q3EQ1:Q3~Q3]Q3EQ1:Q3WQ53Q3`O4O4S5SO4Q1|Q43O4O5fWQ4VQ19Q3jQ3sO3fVQ1|O5p,1mO4O2pB012BQ3pQ1dQ5NO2S5Tg02K<Q1Dp,1mp,1GQ4hQ4AQ4AQ4AQ4AQ4jO1O1O1O1S5UQ4fQ5Rf2Q2HQ3lQ4cO1Q3GQ4cQ4gO2O2g02L^Q5RQ1Kp,1GQ2WO2S5VQ1Kp,1GQ4mQ5UO1O2g02:oQ1:Q5RQ1hQ19Q1KQ4pQ2WO2O2Q1hQ19Q5VO2Q4rQ1jQ3vQ5GO3Q4qp,1GQ2WO2O6g02N>p,1GQ2WQ5UQ2HQ1XQ2WO2O4O5O:g02I6Q5TO1O;Q3rQ1:g03j6Q4fQ47Q3vQ5GO2O2Q1:Q1AQ1:f0Q1hQ19g03kRS5WQ4oQ19Q4fO2S5XQ2WO2O2S5YO3pB012MQ2HQ1:Q5YO2g02:GS5Zg03l0S5[Q4fQ5QO3S5\g03l\Q4fQ3vQ5GO3O6Q1AQ1:Q5\Q5YQ1:eO3Q59Q1DQ58Q3EQ1:Q3EQ1:Q3EQ1:Q3{Q3aQ3EQ1:Q3bQ5IQ3dO4O4Q3}Q5SO4S5]Q1|Q43O4fWQ5MfVQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1;Q1;Q1;Q5@O1S5^O1O1O1O1O1O1O1O1S5_O1O1O1O1O1O1O1O1S5`Q3<Q1?Q5`O2O3S5ag027TS5bQ5[Q3:Q1=Q1LQ1]O1S5cQ3<Q1=Q1LQ5_O1O2O3Q3:Q1=Q5EQ3<Q1=Q1LQ5^O1O2O3Q5GO4S5dQ1ZQ1fQ3EQ1:Q5]Q1|Q3EQ1:Q3EQ1:Q41Q3LQ3EQ1:Q3^Q3GQ1:Q5YO2Q3OO4O4Q3QQ42O4O4fWQ1hQ19Q1LQ12Q12Q1;Q5LO1O1O1O1O2S5efVQ1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q5aO2S5fO2Q1AQ4uQ4wQ1DQ5MO2Q5fO3dQ4xQ1AQ1BQ4yQ5aO1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ5dQ1ZO4O2S5gO2Q1AQ4|Q4~Q5aO1Q5gO3dg028lS5hQ1:Q1:Q3pQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q4LQ3QQ3EQ1:Q3RQ5IQ3TO4O4Q4NQ3EQ1:Q4OQ3LQ3EQ1:Q3WQ53Q3OO4O4O4S5iQ1|Q3EQ1:Q3EQ1:Q4QQ3aQ3EQ1:Q3^Q55Q3dO4O4Q3}Q4SO4O4fXQ5efWQ1|p,1mQ1}Q1DO1O7O2i2O1tpB012OQ5\Q5Yf0O5Q3rQ1XQ22p,2mrO1Q1XQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3dQ3SQ3FO4Q3aQ3JO4Q56Q3EQ1:Q4PQ50Q3bO4O4Q3GQ1:ftO2S5jQ3EQ1:Q3EQ1:Q54Q3LQ3ZO4Q3}Q3EQ1:Q3WQ53Q3\O4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3NQ3FO4S5kQ3[Q40O4Q4NQ3EQ1:Q3^Q55Q3MO4O4Q51Q3EQ1:Q3EQ1:Q52Q3cQ3RO4Q3QQ3EQ1:Q3fQ57Q3TO4O4O4O4f[Q1zfZQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122S5lQ1fQ3EQ1:Q5iQ1|Q3EQ1:Q3EQ1:Q4QQ3aQ3EQ1:Q3^Q3GQ1:Q1hQ19Q5Wf0Q2WO2O2O2Q3dO4O4Q3}Q4SO4O4fXQ5efWQ1|p,1mQ1}Q1DO1O7O3i2P1zpB012PQ3rQ1XQ1rQ2WQ2<p,2mrO1O2S5mQ1XQ1cQ1DQ5lQ1fQ3EQ1:Q5iQ1|Q3EQ1:Q3EQ1:Q4QQ3aQ3EQ1:Q3^Q3GQ1:Q1hQ19f0O2O2Q3dO4O4Q3}Q4SO4O4fXQ5efWQ1|p,1mQ1}Q1DO1O7O3pB012PQ3rQ1:Q46g01b0S5nQ47Q3vQ3:Q3vQ1nQ3<Q3vQ1nO2O3S5oO2S5pO2Q1:Q1AQ1:f0Q1oO3pB012MS5qQ3rQ1:Q1hQ19Q1KQ1GQ5pO2O2Q5qQ2HQ1:Q1oO2Q1hQ19Q1KQ4oQ19Q1hQ19Q1GO2S5rO2S5sQ5pO2O2Q4qQ1GQ5pO2O6Q5Zg028@S5tQ5nQ4GQ3vQ19Q5oO3O3S5ug02;MQ5nQ3vQ5oO3O6Q1AQ1:Q5uQ1oQ1:eO3Q59Q1DQ5lQ3EQ1:Q5iQ1|Q3EQ1:Q3EQ1:Q4QQ3aQ3EQ1:Q3^Q3GQ1:Q1hQ19Q5mO2S5vO2S5wQ3dO4O4S5xQ3}Q4SO4O4fXQ5efWQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q1;Q1QO1O1O1O1S5yO1O1O1O1O1O1O1O1S5zQ3<Q1?Q5zO2O3S5{Q5bQ5tQ3:Q1=Q1LQ3=O1S5|Q3<Q1=Q1LQ5yO1O2O3Q3:Q1=Q1GQ3<Q1=Q24O2O3Q5oO4S5}Q1ZQ1fQ3EQ1:Q5iQ1|Q3EQ1:Q5xQ3}Q3EQ1:Q4RQ3]Q3EQ1:Q3fQ57Q3`O4O4O4O4S5~fXQ1hQ19Q1LQ12Q12Q12Q1;Q5KO1S60O1O1O1O1S61O2S62fWQ1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q5{O2S63O2Q1AQ4uQ4wQ1DQ5eO2Q63O3dQ4xQ1AQ1BQ4yQ5{O1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ5}Q1ZO4O2S64O2Q1AQ4|Q4~Q5{O1Q64O3dQ5hQ1:Q1:Q3pQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q5:Q3}Q3EQ1:Q3ZQ5IQ3\O4O4Q56Q5;O4S65Q1|Q3EQ1:Q3EQ1:Q5<Q3QQ3EQ1:Q3^Q5wQ3TO4O4S66Q4NQ3EQ1:Q5=Q3LQ3EQ1:Q3fQ55Q3OO4O4O4O4fYQ62fXQ1|p,1mQ1}Q1DO1O7O2pB012OQ5uQ1of0O5Q59Q1DQ5lQ5~fXQ62fWQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q1^O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S67Q3<Q1?Q67O2O3S68g01^JS69g01_6Q3:Q1=Q5cQ3<Q1=Q5cO2O3Q3:Q1=Q1GQ3<Q1=Q1GO2O3Q3:Q11Q2BO1S6:Q3wQ3<Q6:Q3wO2O3S6;O4S6<Q1ZQ1fQ5~fXQ1BQ1:g01_hS6=Q19Q5vQ5rO3S6>Q1zQ1hQ19Q1LQ12Q12Q1;Q60O1O1O1O1S6?O2S6@n0100000020000S6AfWQ1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q68O2S6BO2Q1AQ4uQ4wQ1DQ62O2Q6BO3dQ4xQ1AQ1BQ4yQ68O1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ6<Q1ZO4O2S6CO2Q1AQ4|Q4~Q68O1Q6CO3dg01`US6DQ1:Q3pQ1dQ1fQ3EQ1:Q65Q1|Q3EQ1:Q66Q4NQ5>O4O4fYf0fXQ1|p,1mQ1}Q1DO1O7O2i2Q1ypB012QQ1BQ1:Q6=Q19Q5vQ5nO3Q4VQ19Q62Q4GQ6:Q19Q6;O3O3Q4VQ19Q62Q3sO3n0100000020101Q6Ag01bUS6EQ6>Q61Q1yQ6?Q1ZQ6:Q6;Q2HQ1XQ1yO2S6FQ2HQ1XQ6?O2O9O4Q6>Q1BQ2HQ1Bf0O2S6GQ1AQ1BQ6>f0O3S6HQ1BQ6HQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3bQ3]Q3FO4Q56Q3JO4Q3GQ1:fvO2S6IQ3EQ1:Q3EQ1:Q3FQ3SQ3FO4S6JQ50Q4PO4O4Q3GQ1:fxO2S6KQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3eQ3FO4S6LQ4NQ54O4Q5jQ3EQ1:Q3WQ53Q3ZO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3VQ3FO4S6MQ3[Q5kO4Q3GQ1:fuO2S6NQ3EQ1:Q3^Q55Q40O4O4Q3GQ1:fwO2S6OQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3IQ3FO4S6PQ3cQ52O4Q51Q3EQ1:Q3fQ57Q3RO4O4O4O4f_Q1zf^Q1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3TQ3IQ3FO4Q3QQ3JO4Q51Q3EQ1:Q52Q5IQ3RO4O4Q6NQ3EQ1:Q3EQ1:Q5kQ3aQ40O4Q4NQ3EQ1:Q3WQ53Q3MO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q6JQ3[Q4PO4Q56Q3EQ1:Q3^Q5wQ3bO4O4Q5jQ3EQ1:Q3EQ1:Q54Q3cQ3ZO4Q3}Q3EQ1:Q3fQ57Q3\O4O4O4O4f\Q1BQ1:f1Q1zQ6@n0100000020000f[Q1|p,1mQ1}Q1DO1O7O3i2R1KpB112Rf1Q1AQ1BQ6>Q2wO3Q2HQ1XQ1GO2Q1AQ1XQ1GQ5sO3S6QdS6RQ6QQ3rQ1XQ5sQ1XQ1AQ1Bg01d4S6SQ4oQ19Q5vO2S6Tf0O2S6UQ2wO3pB012Pf1Q1Gf0O6Q1AQ1BQ6SQ6TQ1GO2S6VQ2wO3g01e1S6WQ1XQ6TQ1XQ1AQ1BQ6Sf0Q1GO2S6XQ2wO3pB012Pf0Q5mg03n:Q5mg03o^Q5mQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q1XQ4bQ2bg03PlS6Yg03QXS6ZQ1Xg0416Q1Xg041_Q1XQ2WO2g03PCS6[Q1XQ4AQ4BO1O2S6\O3Q6[Q1XQ4BO2S6]O3g03RAS6^O2Q4bQ2bg03OWS6_Q6]Q6YQ6ZQ1XQ6]Q6[Q1XQ4CO2O3Q6^O2O2Q2aQ2bO1O3O3Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2tQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2rQ2pQ2nQ1XQ1LQ13O1O2O4Q2sO7O7Q1{Q2iO1Q2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2oQ2pg03T4S6`Q1XQ2nQ1XQ2WO2S6aQ2rO3S6bO4Q2sO7Q2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ6bg020mS6cg021TS6dQ1XQ2nQ1XQ1nO2S6eQ19O3S6fO4Q2sO7O7O8Q2vQ2xpB2124pB2125pB2126pB0127Q1XQ1EQ2yQ1Jf0Q1LQ13O1O2O2Q1EQ1JQ1GQ1rQ2Wf1O2S6gO2Q1FQ6gQ25O2O2pB1000pB1127f0Q2<p,2mrO1fGO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>O2O2S6hO6Q1AQ1BQ6SQ5mQ1GO2S6iQ2wO3Q1XQ1XQ1EQ1AQ1BQ6Sf1f0O2S6jQ2wO3Q1AQ1Xf2f1O3S6kpB1000S6lQ1AQ1Xf1f0O3S6mQ1AQ1BQ6Sf2f1O2S6nQ2wO3S6opB1000Q6oQ1AQ1Xf3f2O3S6ppB1000g01dQf1f0O2f1n2001000000120000000pB012Ai2S1npB012SS6qQ1XQ1XQ6lpB112ApB112SS6rf0Q5mQ1Gf1O3S6sQ1AQ1XQ5mQ1GO3S6tg02?oS6uQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q4PQ3}Q3FO4Q6IQ3JO4S6vQ3GQ1:fzO2S6wQ3EQ1:Q3EQ1:Q3FQ3]Q3FO4S6xQ50Q6JO4O4Q3GQ1:f|O2S6yQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3aQ3FO4S6zQ6NQ6LO4Q6KQ3EQ1:Q3WQ53Q54O4O4S6{O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3QQ3FO4S6|Q3[Q6MO4S6}Q3GQ1:fyO2S6~Q3EQ1:Q3^Q55Q5kO4O4Q3GQ1:f{O2S70Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3LQ3FO4S71Q3cQ6PO4Q6OQ3EQ1:Q3fQ57Q52O4O4S72O4O4fcQ1zfbQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3RQ3LQ3FO4Q51Q3JO4Q6OQ3EQ1:Q6PQ5IQ52O4O4Q6~Q3EQ1:Q3EQ1:Q6MQ56Q5kO4Q6NQ3EQ1:Q3WQ53Q40O4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q6xQ3[Q6JO4Q6IQ3EQ1:Q3^Q5wQ4PO4O4Q6KQ3EQ1:Q3EQ1:Q6LQ3cQ54O4Q5jQ3EQ1:Q3fQ57Q3ZO4O4O4O4f`Q1zf_Q1|p,1mQ1}Q1DO1O7S73g03\9S74Q1:Q1:Q1eQ1:Q1:Q1AQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q40Q3QQ3FO4Q6NQ3JO4S75Q6~Q3EQ1:Q6MQ5IQ5kO4O4Q70Q3EQ1:Q3EQ1:Q71Q5jQ6PO4Q6OQ3EQ1:Q3WQ53Q52O4O4S76O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q6zQ3[Q6LO4S77Q6KQ3EQ1:Q3^Q5wQ54O4O4Q6wQ3EQ1:Q3EQ1:Q6xQ3cQ6JO4Q6IQ3EQ1:Q3fQ57Q4PO4O4S78O4S79O4fbQ1zfaQ1|p,1mQ1}Q1DO1O7Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ50Q5kO4O4Q70Q76O4Q1|Q3EQ1:Q3EQ1:Q77Q6KQ3EQ1:Q3^Q55Q54O4O4Q6wQ78O4O4fbQ1zfaQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121Q4fQ74Q1:Q1:Q1AQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3ZQ3aQ3FO4Q5jQ3JO4S7:Q6KQ3EQ1:Q6LQ5IQ54O4O4Q6wQ3EQ1:Q3EQ1:Q6xQ51Q6JO4Q6IQ3EQ1:Q3WQ53Q4PO4O4S7;O4S7<Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q71Q3[Q6PO4S7=Q6OQ3EQ1:Q3^Q5wQ52O4O4Q6~Q3EQ1:Q3EQ1:Q6MQ3cQ5kO4Q6NQ3EQ1:Q3fQ57Q40O4O4S7>O4S7?O4S7@faQ1zf`Q1|p,1mQ1}Q1DO1O7Q1fQ3EQ1:Q7<Q1|Q3EQ1:Q3EQ1:Q7=Q6OQ3EQ1:Q3^Q55Q52O4O4Q6~Q7>O4O4faQ1zf`Q1|p,1mQ1}Q1DO1O7O3pB0120Q5vQ2HQ1dQ73O2O4O4O4pB212Ri2T1HpB212TpB212RpB212RpB212TpB012RQ1AQ1BQ6>Q1CO3Q6RQ6QQ3rQ1XQ5sQ1XQ1AQ1BQ6UQ1CO3pB012Pf1Q1Gf0O6Q1AQ1BQ6VQ1CO3Q6WQ1XQ6TQ1XQ1AQ1BQ6XQ1CO3pB012Pf0Q5mQ6hO6Q1AQ1BQ6iQ1CO3Q1XQ1XQ1EQ1AQ1BQ6jQ1CO3g006RS7AQ6kO1pB1000S7BQ7AQ6mO1Q1AQ1BQ6nQ1CO3S7CpB1000Q7CQ7AQ6pO1pB1000g0273f1f0O2f1n2001000000120000000pB012QpB012BS7DQ1XQ1XQ7BpB112QpB112BS7EQ6sQ7AQ6tO1Q3rQ1:g042HQ1oQ4fO2Q1:Q1AQ1:f0Q1hQ19g043dS7FQ1?g044KS7GQ1nQ1YQ5XQ2WO2O2O2O2S7HO3pB012MQ2HQ1:Q7HO2Q4GQ1?Q19g044kS7Ig045SS7Jg046?S7KQ1oO1Q7KQ4fO1O3O3S7Lg046gQ1oQ4fO2O6Q1AQ1:Q7LQ7HQ1:eO3Q59Q1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q52Q4NQ3FO4Q6OQ3JO4Q70Q3EQ1:Q71Q50Q6PO4O4Q3GQ1:f}O2S7MQ3EQ1:Q3EQ1:Q6|Q6IQ6MO4Q6~Q3EQ1:Q3WQ53Q5kO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3}Q3FO4S7NQ3[Q6xO4Q6wQ3EQ1:Q3^Q55Q6JO4O4Q6yQ3EQ1:Q3EQ1:Q6zQ3cQ6LO4Q6KQ3EQ1:Q3fQ57Q54O4O4O4O4fdQ1zfcQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q7@faQ6@f`Q1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q12Q12Q1;Q1UO1O1S7OO1O1O1O1O1O1O1O1S7PO1O1O1O1O1O1O1O1S7QQ3<Q1?Q7QO2O3S7Rg048CQ7JQ3:Q1=Q5EQ3<Q1=Q1LQ7PO1O2O3Q3:Q1=Q5|Q3<Q1=Q1LQ7OO1O2O3Q3:Q1=Q5EQ3<Q1=Q5EO2O3S7SO4S7TQ1ZQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q7:Q6KQ3EQ1:Q6LQ3GQ1:Q7HO2Q54O4O4Q6wQ7;O4Q1|Q7?O4faQ1hQ19Q1LQ12Q12Q12Q12Q1;Q5JO1S7UO1S7VO1O1O1O1O2S7Wf`Q1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q7RO2S7XO2Q1AQ4uQ4wQ1DQ6@O2Q7XO3dQ4xQ1AQ1BQ4yQ7RO1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ7TQ1ZO4O2S7YO2Q1AQ4|Q4~Q7RO1Q7YO3dQ5hQ1:Q1:Q3pQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ55Q5kO4O4Q70Q76O4Q1|Q79O4fbQ7WfaQ1|p,1mQ1}Q1DO1O7S7ZO2pB012OQ7LQ7Hf0O5Q3rQ1XQ22p,2mrO1Q1XQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q54Q56Q3FO4Q6KQ3JO4Q6yQ3EQ1:Q6zQ50Q6LO4O4Q3GQ1:f~O2S7[Q3EQ1:Q3EQ1:Q7NQ6OQ6xO4Q6wQ3EQ1:Q3WQ53Q6JO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ4NQ3FO4S7\Q3[Q71O4Q70Q3EQ1:Q3^Q55Q6PO4O4Q7MQ3EQ1:Q3EQ1:Q6|Q3cQ6MO4Q6~Q3EQ1:Q3fQ57Q5kO4O4O4O4feQ1zfdQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122S7]Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ3GQ1:Q1hQ19Q7FQ1?Q7GQ1nQ1Yf0Q2WO2O2O2O2O2Q5kO4O4Q70Q76O4Q1|Q79O4fbQ7WfaQ1|p,1mQ1}Q1DO1O7O3pB012PQ3rQ1:Q1kQ1lQ23Q1nQ1KQ1YQ22p,2mrO1Q2WO2S7^Q1LQ13O1O2O2O1O1Q1:Q1cQ1DQ7]Q7ZO3pB012MQ3rQ1XQ27p,2mrO1Q1XQ1cQ1DQ7]Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ3GQ1:Q1kQ1lQ23Q1nQ1Kf0Q1LQ13O1O2O2O1O1O2Q5kO4O4Q70Q76O4Q1|Q79O4fbQ7WfaQ1|p,1mQ1}Q1DO1O7O3pB012PQ3rQ1:g048oQ1kQ1lQ23Q1nQ1KQ27p,2mrO1Q1LQ13O1O2O2S7_O1O1S7`Q47Q3vQ3:Q3vQ1LQ1;Q1;Q1;Q1;Q1;Q1;Q2?O1O1O1O1O1O1S7aO1S7bQ3<Q3vQ7bO2O3S7cO2O2Q1:Q1AQ1:f0Q1hQ19Q7FQ1?Q1KQ4oQ19Q7`O2g04:LS7dQ13O1O2O2O2S7eO3pB012MQ2HQ1:Q7eO2Q4GQ1?Q19Q7IQ5tQ7KQ7`O1Q4GQ3vQ1?Q7cO3O3O3S7fg04:jQ7`Q7cO2O6Q1AQ1:Q7fQ7eQ1:eO3Q59Q1DQ7]Q3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ3GQ1:Q7`O2Q5kO4O4Q70Q76O4Q1|Q79O4fbQ7WfaQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q1;Q1;Q12Q12Q1;Q1;Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q7aO1O1O1O1O1S7gO1O1O1O1O1O1O1O1S7hO1O1O1O1O1O1O1O1S7iQ3<Q1?Q7iO2O3S7jg04<GQ3:Q1=Q5EQ3<Q1=Q1LQ7hO1O2O3Q3:Q1=Q5EQ3<Q1=Q1LQ7gO1O2O3Q7cO3S7kQ1ZQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ3GQ1:Q7eO2Q5kO4O4Q70Q76O4Q1|Q79O4fbQ1hQ19Q1LQ12Q12Q1;Q7VO1O1O1O1S7lO2S7mfaQ1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q7jO2S7nO2Q1AQ4uQ4wQ1DQ7WO2Q7nO3dQ4xQ1AQ1BQ4yQ7jO1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ7kQ1ZO4O2S7oO2Q1AQ4|Q4~Q7jO1Q7oO3dQ5hQ1:Q1:Q3pQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q6vQ6wQ3EQ1:Q6xQ55Q6JO4O4Q6yQ6{O4Q1|Q3EQ1:Q3EQ1:Q6}Q6~Q3EQ1:Q3^Q5wQ5kO4O4Q70Q72O4S7pO4fcQ7mfbQ1|p,1mQ1}Q1DO1O7S7qO2pB012OQ7fQ7ef0O5Q3rQ1:Q1kQ1lg04=3Q7_Q1LQ13O1O2O1O1Q1:Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q5kQ51Q3FO4Q6~Q3JO4S7rQ7MQ3EQ1:Q6|Q50Q6MO4O4Q3GQ1:p+01@O2S7sQ3EQ1:Q3EQ1:Q7\Q6KQ71O4Q70Q3EQ1:Q3WQ53Q6PO4O4S7tO4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ56Q3FO4S7uQ3[Q6zO4S7vQ6yQ3EQ1:Q3^Q55Q6LO4O4Q7[Q3EQ1:Q3EQ1:Q7NQ3cQ6xO4Q6wQ3EQ1:Q3fQ57Q6JO4O4S7wO4O4ffQ1zfeQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q7qO3pB012MQ59Q1DQ7]Q3EQ1:Q3EQ1:Q3EQ1:Q75Q6~Q3EQ1:Q6MQ3GQ1:Q1kQ2}O1S7xO2S7yQ5kO4O4Q70Q76O4Q1|Q79O4S7zfbQ7mfaQ1|p,1mQ1}Q1DO1Q3:Q1?Q1LQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1VO1S7{O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7|Q3<Q1?Q7|O2O3S7}Q69g04=PQ3:Q1=Q3;Q3<Q1=Q1LQ7{O1O2O3Q7SQ3:Q6:Q1LQ16O1S7~Q3<Q6:Q7~O2O3S80O4S81Q1ZQ1fQ7zfbQ1BQ1:g04>BS82Q6=Q19Q1mQ7xO3O1S83Q1zQ1hQ19Q1LQ12Q12Q12Q1;Q7UO1O1O1O1O1S84O2S85n0100000020000S86faQ1|p,1mQ1}Q1DO1O7Q2HQ4uQ3GQ1@Q7}O2S87O2Q1AQ4uQ4wQ1DQ7mO2Q87O3dQ4xQ1AQ1BQ4yQ7}O1Q1CO3dQ2HQ4|Q3GQ4{Q4FQ4zQ1XQ81Q1ZO4O2S88O2Q1AQ4|Q4~Q7}O1Q88O3dQ6DQ1:Q3pQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q6vQ6wQ3EQ1:Q6xQ7yQ6JO4O4Q6yQ6{O4Q1|Q7pO4fcf0fbQ1|p,1mQ1}Q1DO1O7O2pB012QQ1BQ1:Q83Q4VQ19Q7mQ4GQ6:Q19Q80O3O3Q4VQ19Q7mQ3sO3n0100000020101Q86Q6EQ83Q7lQ1yQ84Q1ZQ6:Q80Q6FQ2HQ1XQ84O2O9O4Q83Q1BQ6GQ1AQ1BQ83f0O3S89Q1BQ89Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q6LQ6IQ3FO4Q6yQ3JO4Q3GQ1:p+01AO2S8:Q3EQ1:Q7uQ50Q6zO4O4Q3GQ1:p+01CO2S8;Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ5jQ3FO4S8<Q70Q7NO4Q7[Q3EQ1:Q3WQ53Q6xO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ6NQ3FO4S8=Q3[Q7\O4Q7sQ3EQ1:Q3^Q55Q71O4O4Q3GQ1:p+01BO2S8>Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ51Q3FO4S8?Q3cQ6|O4Q7MQ3EQ1:Q3fQ57Q6MO4O4O4O4fiQ1zfhQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q7rQ7MQ3EQ1:Q6|Q7yQ6MO4O4Q7sQ7tO4Q1|Q3EQ1:Q3EQ1:Q7vQ6yQ3EQ1:Q3^Q5wQ6LO4O4Q7[Q7wO4O4ffQ1BQ1:f1Q1zQ85n0100000020000feQ1|p,1mQ1}Q1DO1O7O3i2U2K2pB112Uf1Q1AQ1BQ83Q2wO3g0255S8@Q1AQ1BQ82Q6SQ4oQ19Q1mO2S8AQ4oQ19Q7xO2S8BO2S8CO1S8DQ2wO3S8EQ1AQ1BQ8CQ1CO3S8FpB1000Q8FQ8EpB1000g04>`Q8CO1f0O4Q8FQ7DQ7Ef0Q8AQ8Bf1O3S8GQ7AQ1AQ1XQ8AQ8BO3S8HO1Q6WQ1XQ8AQ1XQ7AQ1AQ1Xf0Q8BO3S8IO1pB012Pf0Q1lp,1fO1g01eMS8Jp,4CE__Q1lp,1fO1Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q1XQ2aQ2bO1Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2tQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2rQ6cQ6fO4Q2sO7O7S8KQ1{Q2iO1Q8KO8Q2vQ2xpB2124pB2125pB2126pB0127S8LQ1XQ1EQ2yQ1Ff0Q25O2O2Q1EQ2zQ1Ff1Q25O2O2S8MpB1000pB1127S8Nf0Q1lp,1fO1fLO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O3S8OO6Q7AQ1AQ1XQ1lp,1fO1Q8BO3S8PO1Q6WQ1XQ8BQ1XQ7AQ1AQ1XQ1lp,1fO1f0O3S8QO1pB012Pf0Q2}Q8Jp,4CE__Q2}Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q8LQ8Nf0Q2}fLO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O3S8RO6Q7AQ1AQ1XQ1lp,1fO1Q2}O3S8SO1Q6uQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q6zQ6wQ3FO4Q8:Q3JO4Q3GQ1:p+01EO2S8TQ3EQ1:Q3EQ1:Q3FQ6IQ3FO4S8UQ50Q7uO4O4Q3GQ1:p+01GO2Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ6KQ3FO4S8VQ7sQ8<O4Q8;Q3EQ1:Q3WQ53Q7NO4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ6~Q3FO4Q3[Q8=O4Q3GQ1:p+01DO2S8WQ3EQ1:Q3^Q55Q7\O4O4Q3GQ1:p+01FO2S8XQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ6OQ3FO4S8YQ3cQ8?O4Q8>Q3EQ1:Q3fQ57Q6|O4O4O4O4fmQ1zflQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122S8ZQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q6MQ6OQ3FO4Q7MQ3JO4Q8>Q3EQ1:Q8?Q7yQ6|O4O4Q8WQ3EQ1:Q3EQ1:Q8=Q6yQ7\O4Q7sQ3EQ1:Q3WQ53Q71O4O4O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q8UQ3[Q7uO4Q8:Q3EQ1:Q3^Q5wQ6zO4O4Q8;Q3EQ1:Q3EQ1:Q8<Q3cQ7NO4Q7[Q3EQ1:Q3fQ57Q6xO4O4O4O4S8[fjQ1zfiQ1|p,1mQ1}Q1DO1O7S8\Q74Q1:Q1:Q1eQ1:Q1:Q1AQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q71Q6~Q3FO4Q7sQ3JO4S8]Q8WQ3EQ1:Q8=Q7yQ7\O4O4Q8XQ3EQ1:Q3EQ1:Q8YQ7[Q8?O4Q8>Q3EQ1:Q3WQ53Q6|O4O4S8^O4Q1|Q3EQ1:Q3EQ1:Q3EQ1:Q8VQ3[Q8<O4S8_Q8;Q3EQ1:Q3^Q5wQ7NO4O4Q8TQ3EQ1:Q3EQ1:Q8UQ3cQ7uO4Q8:Q3EQ1:Q3fQ57Q6zO4O4S8`O4O4flQ1zfkQ1|p,1mQ1}Q1DO1O7Q1fQ3EQ1:Q3EQ1:Q3EQ1:Q8]Q8WQ3EQ1:Q8=Q50Q7\O4O4Q8XQ8^O4Q1|Q3EQ1:Q3EQ1:Q8_Q8;Q3EQ1:Q3^Q55Q7NO4O4Q8TQ8`O4O4flQ1zfkQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121Q7xQ74Q1:Q1:Q1AQ1dQ1fQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q6xQ6KQ3FO4Q7[Q3JO4Q8;Q3EQ1:Q8<Q7yQ7NO4O4Q8TQ3EQ1:Q3EQ1:Q8UQ7MQ7uO4Q8:Q3EQ1:Q3WQ53Q6zO4O4O4S8aQ1|Q3EQ1:Q3EQ1:Q3EQ1:Q8YQ3[Q8?O4S8bQ8>Q3EQ1:Q3^Q5wQ6|O4O4Q8WQ3EQ1:Q3EQ1:Q8=Q3cQ7\O4Q7sQ3EQ1:Q3fQ57Q71O4O4S8cO4O4fkQ1zfjQ1|p,1mQ1}Q1DO1O7Q1fQ3EQ1:Q8aQ1|Q3EQ1:Q3EQ1:Q8bQ8>Q3EQ1:Q3^Q55Q6|O4O4Q8WQ8cO4O4fkQ1zfjQ1|p,1mQ1}Q1DO1O7O3pB0120Q5vQ2HQ1dQ8\O2O4O4O4pB212UpB212UpB212UpB212TpB212UpB012UQ1AQ1BQ83Q1CO3Q8@Q1AQ1BQ8DQ1CO3S8dQ1AQ1BQ8CQ2wO3S8epB1000Q8eQ8dpB1000g04?AS8fQ8CO1f0O4Q8eQ6qQ6rQ8GQ8HQ6WQ1XQ8AQ1XQ8IpB012Pf0Q1lp,1fO1Q8OO6Q8PQ6WQ1XQ8BQ1XQ8QpB012Pf0Q2}Q8RO6Q8Sg024VQ1cQ1DQ8ZQ1fQ8[fjQ85fiQ1|p,1mQ1}Q1DO1O7O3g04?cp,4CE__p,1fQ2{Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q1XQ2aQ2bO1Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2tQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2rQ6cQ6dQ1XQ6eQ1?O3O4Q2sO7S8gO7S8hQ1{Q2iO1Q8hO8Q2vQ2xpB2124pB2125pB2126pB0127Q1XQ1EQ2yQ1Ff0Q2YO2S8iO2S8jQ1EQ2zQ1Ff1Q2YO2O2S8kpB1000pB1127f0p,1fp,3FRRO2S8lpB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q1XQ2aQ2bO1Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ2oQ6cQ2rO4Q2sO7Q8gO7Q1{Q2iO1Q8hO8Q2vQ2xpB2124pB2125pB2126pB0127Q1XQ1EQ1FQ1Gf0O2Q8iO2Q8kpB1000pB1127f0Q2{fPO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@f0O6Q1AQ1Xp,1fQ2{O3Q6WQ1Xp,1fQ1XQ1AQ1Bg04ADS8mQ6Sf0Q2{O2Q82Q6SQ2<p,2mrO1Q1GO2S8nO1S8oO2Q1CO3i2V1fpB012VfiQ2{f0O6Q1AQ1BQ8mQ6SQ2{Q2{O2S8pQ8oO2Q1CO3Q6WQ1BQ8pQ1BQ1AQ1BQ8mf0Q8oO2Q1CO3pB012Mf0Q2wg04AbQ2{O1O6Q1AQ1BQ8mQ2wQ8oO2Q1CO3Q1BQ1EQ1AQ1BQ82f0O1Q1CO3Q1AQ1Bf1Q2wO3pB1000S8qQ1AQ1Bf0Q2wO3Q1AQ1BQ82f1O1Q1CO3S8rpB1000Q8rQ1AQ1Bf2Q2wO3pB1000Q8ff0O1f1n2001000000120000000pB012MQ1BQ8qpB112Mf0Q8nf1O2Q1AQ1BQ8nQ2wO3Q6qQ6rf0Q2<p,2mrO1Q1Gf1O3Q1AQ1XQ2<p,2mrO1Q1GO3Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`p-0Q1XQ4bQ2bQ6_Q6\Q6YQ6ZQ1XQ6]Q6\O3Q6^O2O2Q4bQ2bQ6_Q6\Q6YQ6ZQ1XQ6]g04BDQ1Xg04BmQ1XQ7dQ13O1O2Q6\O3O3Q6^O2O2Q2aQ2bO1O3O3Q2cQ2bO1g04CNQ1Xg02OWQ1XO1f1Q2dO4Q2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jg04ClQ2gQ1XO1Q2hQ2iQ2iQ2jQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ6`Q1XQ6aQ2qQ1XQ1;Q13O1O2S8sO3g04DPS8tQ2oO4Q2sO7O6Q1{Q2iO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2lQ2gQ1XO1Q2hQ2iQ2iQ2jQ2mQ1XQ8sQ8tQ2oO4Q2sO7Q1{Q2iO1g03RmQ2gQ1XO1Q2hQ2iQ2iQ2jf3O6S8uO8O8Q2vQ2xpB2124pB2125pB2126pB0127i2W4__p1pB012Wp-0Q1XQ1AQ1XQ1rQ2Wf0O2Q1GO3g03WZS8vpB1000Q1AQ1Xf1Q1GO3f3pB1000pB1000pB1127pB112Wf0Q8vQ2<p,2mrO1fJf9O4pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@i2X3NSKpB212XpB212TpB212XpB212TpB212XpB212Xi2Y1EpB212YO2pB212UpB212UpB212UpB212TpB212UpB012Un0112M01020101f0O1pB212UpB212MOBQ7eg04E7p,4CE__Q7_O2O6OBi2Z3sfEpB212ZQ7^g04F_p,4CE__p,2mrp,2MWO3O6Q1hQ19Q7FQ1?Q7GQ1nQ7^O2O2O2g04HHp,4CE__Q22p,2mrO1Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`p-0Q1XQ2aQ2bO1Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ2kQ2gQ1XO1Q2hQ2iQ2iQ2jQ2tQ8uO7Q1{Q2iO1Q2tO8Q2vQ2xpB2124pB2125pB2126pB0127pB012Wp-0Q1XQ1EQ2yf1O2Q2zpB1000pB1127pB112Wf0Q26Q22p,2mrO1fUO3pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O3O6Q5Xg04ImS8wQ22p,2mrO1Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q8LQ8Nf0Q22p,2mrO1fUO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O2O6OBpB212ZpB212RpB212TpB212RpB212RpB212TpB012Rn0112M01020101f0O1pB212RpB212MOBOBpB212ZQ5WQ22p,2mrO1Q2WO2g04KJp,4CE__p,2mrp,2MWO3O6Q5XQ8wQ22p,2mrO1Q2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q8LQ8Nf0Q22p,2mrO1fKO2pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O2O6OBpB212ZOBQ3BQ1kp,1fO1O1g02AFp,4CE__p,1fQ2KQ2JQ2MQ2LQ2OQ2QQ2UQ2VQ2XQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q1XQ2aQ2bO1Q2cQ2bO1Q2dQ2eQ1XO1Q2fQ2gQ1XO1Q2hQ2iQ2iQ2jQ8hQ1{Q2iO1Q8KO8Q2vQ2xpB2124pB2125pB2126pB0127Q1XQ8jQ8MpB1000pB1127Q8lpB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@O3O6O6i2[2RMpB212[i2\2RFpB212\i2]2CHpB212]Q1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fQ1gfofnfmflfkfjfiQ1ifhQ1jf1f0Q1mQ1ofcfbfaf`f_Q1pQ1tQ1vQ1wf^f]f\f[fZfYfXfWOOfVQ1zfUQ1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ1gflfkfjfifhfgffQ1ifeQ1jfdfcfbfaf`f_f^f]f\Q1pQ1tQ1vQ1wf[fZfYfXfWfVfUfTOOfSQ21fRQ1|p,1mQ1}Q1DO1O7O3ei2^3MURpB212^i2_2MLpB012_i2`3SCRpB012`f1f0O2n2001000010121000000pB012Ti2a2FBpB012af1f0O2n2001000010121000000pB012Ti2b2LIpB012bf1f0O2n2011000010121000000pB212Ti2c3MWRpB212ci2d3_H0pB012di2e2_HpB012ef1f0O2n2001000010121000000pB012Ti2f2GIpB012ff1f0O2n2111000010121000000pB012Ti2g2GCpB012gf1f0O2n2011000010121000000pB012Ti2h4GpospB012hf1f0O2n2011000010121000000pB212TQ1cQ1DQ1dQ1eQ1:Q1:Q1eQ1:Q1:Q1AQ1df2Q1fg04M6S8xp,2scfOfNfMfLfKfJfIfHQ1jf1f0Q1mQ1ofCfBfAf@f?f>f=f<f;f:f9f8f7OKf6Q1zf5Q1|p,1mQ1}Q1DO1O7O3pB0120O2pB0121O2pB0122Q1fQ8xp,2scfLfKfJfIfHfGfFfEQ1jfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4OKf3Q21f2Q1|p,1mQ1}Q1DO1O7O3ei2i2MIpB012ipB012Xi2j2fcpB012ji2k1FpB012ki2l2t6pB012li2m2t5pB012mi2n2t4pB012ni2o2t3pB012oi2p3s11pB012pi2q3s10pB012qi2r2s9pB012ri2s2s8pB012si2t2s3pB012ti2u2s2pB012ui2v2a7pB012vi2w2a6pB012wi2x2a5pB012xi2y2a4pB012yi2z2a3pB012zi2{2a2pB012{i2|2a1pB012|i2}2s1pB012}i2~2t2pB012~i302t1pB0130i312t0pB0131i322tppB0132i332gppB0133i342sppB0134i352rapB0135i36<CEIL_RANGE__pB2136o").
Qed.


Lemma rm_skip_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (mn : aptr),
  full_skip st g = true -> m_next mr = Some mn -> meta_slot st mn ->
  0 <= m_freed (get_meta_rec st mn) < 2^32 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a1' a2' : word) m',
      ms' = MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st mn)) a1' a2' (wz (sxv (m_freed (get_meta_rec st mn)))) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x21584) fc None m' (seg_rom psegs)
      /\ munch [(RCTX + 80 + 8 * sc, RCTX + 80 + 8 * sc + 8)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rmrep (set_active sc (Some mn) st) m')
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x21558) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RASlot_W4 ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003YS11g0047S12Q12Q12Q12Q12Q12g004\S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005AQ11g005mS1;Q12Q13O1O1S1<O1S1=Q1:O2S1>Q10Q11Q17O1S1?O1S1@g04NcS1Ag006kS1Bg0188S1Cg03\Sp,2stp,1gO2g00mHS1DO3Q1Bg04P9S1Eg01HeS1Fp,2mrO1g00aiS1GQ1Af1O2O3g04QOS1Hp,2stf2O2g00>0S1Ig00@=S1Jg009<S1Kg01KTS1Lg00XAS1Mp,2stf3O2O1S1NO2g00>KS1OQ1Ng00[CS1Pg00A6S1QQ12Q13O1O1S1RQ1QQ17O1S1SO2S1TO2O2g009ZS1Ug00:oS1Vp,1mO2g02P5g01BjS1Wg010US1Xg007ES1YQ1YO2S1Zg014AS1[Q1YQ1Yg00@YS1\Q1\g00NHS1]Q1QQ12Q12Q12Q12Q1<O1S1^O1O1S1_O1O1S1`O2S1ag00OeS1bQ1QQ15O1S1cp,2scO2S1dO2S1eQ1\Q1eQ1cO2O4g01NMS1fQ1ZO1S1gO3S1hp,1mO2g02QOS1iQ1hp,1mp,1mO3g02RdQ1Vp,1mO2g02T>S1jQ1Vp,1mp,1mO3g00<DS1kp,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7Q1IQ1OQ1Kg00>gS1lp,2stp,1gO2S1mO2S1nQ1IQ1JQ1\Q1mQ1QQ1_O1S1oO2S1pg00ATS1qp,4CE__O1O2S1rQ1Ig00C3S1sQ1JQ1pQ1QQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q18O1O1O1O1S1tO1O1S1uO1O1O1O1O1S1vO2Q1JQ1QQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1<O1S1wO1O1S1xO1S1yO1S1zO1O1O1O1O1O1O1O1O1O1O1O1S1{Q1mO2O2S1|Q1IQ1BQ1Yg00CMS1}Q1mQ1QQ14O1S1~O2Q1KO3S20g00CmS21Q1}Q1mQ1QQ1uO1S22O2Q1QQ12Q12Q12Q1;Q13O1O1S23O1S24O1S25O1S26O2S27O2S28O2S29O2S2:O2Q1IQ1nQ2:g00DIS2;Q1Vg00E[S2<g02USS2=Q1:Q1:Q2=Q1:Q1:Q2=Q1:g00bfS2>Q10Q11Q15O1O1S2?O1pB1000S2@Q2@Q1IQ1BQ2<f3g00FbS2Ag00H5S2BfXfWfVfUfTfSfRg00IHS2CQ19p,2scO2S2DfQQ2CQ19Q1lp,2stf=O2O2f2f1g00InS2Eg00KGS2FQ1LQ1Mp,2stf=O2O1O1O1Q2CQ19Q1RO2S2GfLfKfJfIfHQ2CQ19g00LeO2S2HQ2CQ19Q1eO2S2IQ2CQ19g00PBS2JO2S2KQ2CQ19Q1\Q2JQ1dO2O2S2LfGfFfEfDfCfBfAf@OOf?Q2CQ19Q1QQ12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q16O1O1O1O1S2MO1S2NO1O1O1O1O1S2OO1O1O1O1S2PO2S2Qf>g00QaS2RQ1:O1S2Sf0g00RCS2TQ1VO1O7O3Q1IQ1iQ1hp,1mf0O3S2UQ1IQ1jQ1Vp,1mf0O3S2VQ1IQ1UQ1Vf0O2S2Wg02UmS2Xp,4CE__p,4RN__g02WKS2Yp,2scQ1GQ1Af=O2p,2stO3f0O4O2O2O2O2i202m'pB0120O2i213a2'pB0121O2i223a1'pB0122O2i233ms'pB0123Q2AQ2BfTfSfRfQfPfOfNQ2DfMQ2CQ19p,1GO2S2ZfLfKfJfIfHfGfFfEfDQ2HQ2IQ2KQ2LfCfBfAf@f?f>f=f<OOf;Q2CQ19Q1QQ12Q12Q12Q1;Q1;Q12Q1;Q12Q2NO1O1S2[O1O1O1S2\O1O1O1O1O2S2]f:Q2Sp,1mQ2TQ1VO1O7O3f0Q1nQ2:Q1IQ1rQ29Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bf\f[fZfYfXfWfVQ2DfUQ2CQ19Q1lp,2stfAO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfAO2O1O1O1Q2GfPfOfNfMfLQ2HQ2IQ2KQ2LfKfJfIfHfGfFfEfDOOfCQ2QfBQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfAO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2BfXfWfVfUfTfSfRQ2DfQQ2ZfPfOfNfMfLfKfJfIfHQ2HQ2IQ2KQ2LfGfFfEfDfCfBfAf@OOf?Q2]f>Q2Sp,1mQ2TQ1VO1O7O3f0Q1rQ29Q1IQ1|Q28Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bf`f_f^f]f\f[fZQ2DfYQ2CQ19Q1lp,2stfEO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfEO2O1O1O1Q2GfTfSfRfQfPQ2HQ2IQ2KQ2LfOfNfMfLfKfJfIfHOOfGQ2QfFQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfEO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bf\f[fZfYfXfWfVQ2DfUQ2ZfTfSfRfQfPfOfNfMfLQ2HQ2IQ2KQ2LfKfJfIfHfGfFfEfDOOfCQ2]fBQ2Sp,1mQ2TQ1VO1O7O3f0Q1|Q28Q1IQ20Q27Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bfdfcfbfaf`f_f^Q2Df]Q2CQ19Q1lp,2stfIO2S2^O2f2f1Q2EQ2FQ1LQ1Mp,2stfIO2O1O1O1Q2GfXfWfVfUfTQ2HQ2IQ2KQ2LfSfRfQfPfOfNfMfLOOfKQ2QfJQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfIO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bf`f_f^f]f\f[fZQ2DfYQ2ZfXfWfVfUfTfSfRfQfPQ2HQ2IQ2KQ2LfOfNfMfLfKfJfIfHOOfGQ2]fFQ2Sp,1mQ2TQ1VO1O7O3f0Q20Q27Q1kp,4CE__p,4RN__p,2stp,1mfHp,2MRfEO7Q1IQ1OQ1KQ1lp,2stfHO2S2_O2Q1IQ1JQ1\Q2_Q1oO2S2`Q1qp,4CE__O1O2Q1IQ1sQ1JQ2`Q1vO2Q1JQ1{Q2_O2O2Q1IQ1BQ1YQ1}Q2_Q1~O2Q1KO3Q21Q1}Q2_Q22O2Q26O2O2O2O2O2Q1IQ1OQ1KQ2^O2Q1IQ1JQ1\Q2^Q1oO2S2aQ1qp,4CE__O1O2Q1IQ1sQ1JQ2aQ1vO2Q1JQ1{Q2^O2O2Q1IQ1BQ1YQ1}Q2^Q1~O2Q1KO3Q21Q1}Q2^Q22O2Q26O2O2O2O2Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2BfifhfgfffefdfcQ2DfbQ2CQ19Q1lp,2stfNO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfNO2O1O1O1Q2Gf]f\f[fZfYQ2HQ2IQ2KQ2LfXfWfVfUfTfSfRfQOOfPQ2QfOQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfNO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bfefdfcfbfaf`f_Q2Df^Q2Zf]f\f[fZfYfXfWfVfUQ2HQ2IQ2KQ2LfTfSfRfQfPfOfNfMOOfLQ2]fKQ2Sp,1mQ2TQ1VO1O7O3f0Q1OQ1KQ1lp,2stfKO2O2Q1IQ1JQ1\Q1lp,2stfLO2S2bQ1oO2S2cQ1qp,4CE__O1O2Q1IQ1sQ1JQ2cQ1vO2Q1JQ1{Q2bO2O2Q1IQ1BQ1YQ1}Q2bQ1~O2Q1KO3Q21Q1}Q2bQ22O2Q26O2O2O2O2Q1IQ1JQ1\Q1lp,2stfMO2S2dQ1oO2S2eQ1qp,4CE__O1O2Q1IQ1sQ1JQ2eQ1vO2Q1JQ1{Q2dO2O2Q1IQ1BQ1YQ1}Q2dQ1~O2Q1KO3Q21Q1}Q2dQ22O2Q26O2O2O2Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2BfmflfkfjfifhfgQ2DffQ2CQ19Q1lp,2stfRO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfRO2O1O1O1Q2Gfaf`f_f^f]Q2HQ2IQ2KQ2Lf\f[fZfYfXfWfVfUOOfTQ2QfSQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfRO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2BfifhfgfffefdfcQ2DfbQ2Zfaf`f_f^f]f\f[fZfYQ2HQ2IQ2KQ2LfXfWfVfUfTfSfRfQOOfPQ2]fOQ2Sp,1mQ2TQ1VO1O7O3f0Q1JQ1\Q1lp,2stfOO2Q1oO2Q1qp,4CE__O1O2Q1IQ1sQ1JQ1\Q1lp,2stfPO2S2fQ1oO2Q1vO2Q1JQ1{Q2fO2O2Q1IQ1BQ1YQ1}Q2fQ1~O2Q1KO3Q21Q1}Q2fQ22O2Q26O2O2O2Q1IQ1sQ1JQ1\Q1lp,2stfQO2S2gQ1oO2Q1vO2Q1JQ1{Q2gO2O2Q1IQ1BQ1YQ1}Q2gQ1~O2Q1KO3Q21Q1}Q2gQ22O2Q26O2O2Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2BfqfpfofnfmflfkQ2DfjQ2CQ19Q1lp,2stfVO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfVO2O1O1O1Q2GfefdfcfbfaQ2HQ2IQ2KQ2Lf`f_f^f]f\f[fZfYOOfXQ2QfWQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfVO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2BfmflfkfjfifhfgQ2DffQ2Zfefdfcfbfaf`f_f^f]Q2HQ2IQ2KQ2Lf\f[fZfYfXfWfVfUOOfTQ2]fSQ2Sp,1mQ2TQ1VO1O7O3f0Q1sQ1JQ1\Q1lp,2stfSO2S2hQ1oO2Q1vO2Q1JQ1{Q2hO2O2Q1IQ1BQ1YQ1}Q1lp,2stfTO2S2iQ1~O2Q1KO3Q21Q1}Q2iQ22O2Q26O2O2Q1IQ1BQ1YQ1}Q1lp,2stfUO2S2jQ1~O2Q1KO3Q21Q1}Q2jQ22O2Q26O2Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2BfuftfsfrfqfpfoQ2DfnQ2CQ19Q1lp,2stfZO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfZO2O1O1O1Q2GfifhfgfffeQ2HQ2IQ2KQ2Lfdfcfbfaf`f_f^f]OOf\Q2Qf[Q2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfZO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2BfqfpfofnfmflfkQ2DfjQ2ZfifhfgfffefdfcfbfaQ2HQ2IQ2KQ2Lf`f_f^f]f\f[fZfYOOfXQ2]fWQ2Sp,1mQ2TQ1VO1O7O3f0Q1BQ1YQ1}Q1lp,2stfWO2Q1~O2Q1KO3Q21Q1}Q1lp,2stfXO2Q22O2Q26O2g03^;p,4CE__p,2mrp,2MWO3Q1IQ1JQ1Kg01LmS2kp,2mrO1O2Q1OQ2kp,2mrO1Q1PQ1RQ1QQ18O1S2lO2S2mO2S2nO2p,2MWg03_dp,2mrO1Q1IQ1IQ1JQ1Kg03aCS2op,2mrO1O2Q1JQ2op,2mrO1Q1QQ1;Q1;Q1;Q1;Q13O1O1S2pO1O1S2qO1S2rO2O2S2sQ1IQ1IQ1JQ1Kg03b_S2tp,2mrO1O2Q1JQ2tp,2mrO1Q1QQ13O1O2S2uO2S2vQ1IQ1IQ1JQ1Kg03d;S2wp,2mrO1O2Q1JQ2wp,2mrO1Q1QQ1;Q2qO1S2xO1O2O2S2yQ1IQ1JQ1Kg03eXS2zp,2mrO1O2Q1OQ2zp,2mrO1Q1PQ1RQ1QQ12Q12Q1;Q23O1S2{O1S2|O1O1S2}O2S2~O2O2S30O2S31O2S32Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bf{fzfyfxfwfvfuQ2DftQ2CQ19Q1lp,2stf`O2O2f2f1Q2EQ2FQ1LQ1Mp,2stf`O2O1O1O1Q2GfofnfmflfkQ2HQ2IQ2KQ2LfjfifhfgfffefdfcOOfbQ2QfaQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Af`O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2BfwfvfuftfsfrfqQ2DfpQ2ZfofnfmflfkfjfifhfgQ2HQ2IQ2KQ2Lfffefdfcfbfaf`f_OOf^Q2]f]Q2Sp,1mQ2TQ1VO1O7O3f0Q2sQ32Q1IQ2vQ31Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bp+01@f~f}f|f{fzfyQ2DfxQ2CQ19Q1lp,2stfdO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfdO2O1O1O1Q2GfsfrfqfpfoQ2HQ2IQ2KQ2LfnfmflfkfjfifhfgOOffQ2QfeQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfdO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bf{fzfyfxfwfvfuQ2DftQ2ZfsfrfqfpfofnfmflfkQ2HQ2IQ2KQ2LfjfifhfgfffefdfcOOfbQ2]faQ2Sp,1mQ2TQ1VO1O7O3f0Q2vQ31Q1IQ2yQ30Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bp+01Dp+01Cp+01Bp+01Ap+01@f~f}Q2Df|Q2CQ19Q1lp,2stfhO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfhO2O1O1O1Q2GfwfvfuftfsQ2HQ2IQ2KQ2LfrfqfpfofnfmflfkOOfjQ2QfiQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfhO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bp+01@f~f}f|f{fzfyQ2DfxQ2ZfwfvfuftfsfrfqfpfoQ2HQ2IQ2KQ2LfnfmflfkfjfifhfgOOffQ2]feQ2Sp,1mQ2TQ1VO1O7O3f0Q2yQ30g03g2p,4CE__Q2op,2mrO1g00gZS33Q1YQ1Lp,2mrO1O2Q1BQ1Yp,1fQ1Lp,2mrO1O3S34eS35Q34Q33Q1YQ1mO2Q1BQ1Yp,1GQ1mO3S36eS37Q36g01foS38Q1RQ2}O2S39Q1OQ1KQ1RO2S3:Q1JQ1KQ2}O2Q1OQ1KQ2~O2pB1000pB1000S3;Q1JQ1KQ1RO2S3<g01gWS3=g01h3S3>Q1RQ2}f1O3pB0000i242HapB0124S3?Q3<Q3=Q1JQ1KQ2~O2pB1000pB1124S3@Q38Q1RQ1SO2S3AQ3:Q1JQ1KQ1SO2Q1OQ1KQ1TO2pB1000pB1000S3BQ3<Q3=Q3>Q1RQ1Sf1O3pB0000pB0124S3CQ3<Q3=Q1JQ1KQ1TO2pB1000pB1124S3DQ38Q1RQ2lO2S3EQ3:Q1JQ1KQ2lO2Q1OQ1KQ2mO2pB1000pB1000S3FQ3<Q3=Q3>Q1RQ2lf1O3pB0000pB0124S3GQ3<Q3=Q1JQ1KQ2mO2pB1000pB1124S3HQ1YQ1fg01hWS3IO1g011^S3JQ3IO1g01iCQ1Yf1O2S3Kg01iaS3LQ1YO1g01j?S3Mg01jcS3NQ1YO1g01kNS3Og01kmS3PQ3Pg01lMS3Qg01lmS3RQ3NQ1YO1Q3OQ3PQ3PQ3Qg01mQS3SQ3NQ1YO1Q3OQ3PQ3PQ3Qg01n5S3TQ1Yg01n`S3UQ1YQ1KO2S3Vg01oCS3Wg01ojS3XQ1YQ13O2S3YO4g020MS3ZO7S3[Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3YQ3WQ3UQ1YQ2rO2O4Q3ZO7O7S3\Q2RQ3PO1Q3\O8g0227Q3NQ1YO1Q3QO2S3]g022Yf0f2Q33Q1CQ1DO2Q1BQ1Cg023Kf0f2O2Q1DO3dg0247Q1YQ1Kf1O3O4S3^i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q1YQ1IQ1JQ1Kf0O2S3_Q1Jf0Q2rO2O2Q1IQ1JQ1Kf1O2S3`Q1Jf1Q2rO2O2pB1000pB1128f0Q2op,2mrO1fBO2i297__arithpB2129i2:7__sat12pB212:i2;7__sat13pB212;i2<7__sat14pB212<i2=7__sat15pB212=i2>7__sat16pB212>i2?7__sat17pB212?i2@5heq_GpB212@i2A5heq_fpB212AO3Q1IQ1OQ1Kg03h[Q2op,2mrO1O1S3aO2Q1OQ3aQ1TO2O2g04Rog01d4S3bp,1fQ3aO2S3cg04>BS3dQ3bQ2tp,2mrO1Q1KO2S3eO1S3ffgO3Q1IQ1BQ1CQ3cQ1DO3S3gQ1BQ1CQ3fQ1DO3S3hO2Q1IQ3gQ3hQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01DQ2Dp+01CQ2CQ19Q1lp,2stfnO2O2f2f1Q2EQ2FQ1LQ1Mp,2stfnO2O1O1O1Q2Gf}f|f{fzfyQ2HQ2IQ2KQ2LfxfwfvfuftfsfrfqOOfpQ2QfoQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfnO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@Q2Df~Q2Zf}f|f{fzfyfxfwfvfuQ2HQ2IQ2KQ2LftfsfrfqfpfofnfmOOflQ2]fkQ2Sp,1mQ2TQ1VO1O7O3f0Q3gQ3hQ1YQ1YQ1IQ1BQ1CQ3bf1f0O2S3iQ1DO3Q1BQ1Yf2f1O3S3jpB1000S3kQ1BQ1Yf1f0O3S3lQ1BQ1CQ3bf2f1O2S3mQ1DO3S3npB1000Q3nQ1BQ1Yf3f2O3S3opB1000g01dQf1f0O2f1n2001000000120000000i2B1mpB012Bi2C1npB012CS3pQ1YQ1YQ3kpB112BpB112CS3qf0p,1fQ3af2O3Q1BQ1Yp,1fQ3aO3Q1CQ1IQ1BQ1CQ3df0O1Q1DO3Q1BQ1Cf1g01YoS3rO3pB1000S3sQ1BQ1Cf0Q3rO3Q1BQ1CQ3df1O1Q1DO3S3tpB1000Q3tQ1BQ1Cf2Q3rO3pB1000g04>`S3uf0O1f1n2001000000120000000i2D1bpB012DQ1CQ3spB112Df0Q3ef3O2Q1BQ1CQ3eQ3rO3Q1YQ1YQ1IQ1BQ1CQ3iQ3rO3g006RS3vQ3jO1pB1000S3wQ3vQ3lO1Q1BQ1CQ3mQ3rO3S3xpB1000Q3xQ3vQ3oO1pB1000g0273f1f0O2f1n2001000000120000000i2E1ypB012Ei2F1xpB012FS3yQ1YQ1YQ3wpB112EpB112FS3zf0Q2tp,2mrO1Q1Kf1O3Q3vQ1BQ1YQ2tp,2mrO1Q1KO3O1g00S`S3{p,4CE__p,4RN__p,2stp,1mp,1gp,2MRp,3MSLO7g00UIS3|Q1Vp,1mQ1mg00V`S3}p,2stQ1Mp,2stp,1gO2O2O4g01e1S3~Q1EQ1Fp,2mrO1Q1EQ3|Q1Vp,1mp,1GQ1Wg01CJS40g01D`S41Q2CQ19g01F6S42p,2stg01GMS43p,2mrO1O2O2O1S44Q1WQ40Q41Q2CQ19Q42p,2stf0O2O2O1Q1WQ40Q41Q2CQ19Q42p,2stg01J=S45p,2mrO1O2O2O1Q1WQ40g01=FS46Q2CQ19g007cS47p,2mrO1O2O1Q1WQ40Q46Q2CQ19p,1fO2S48O1S49Q1WQ40Q41Q2CQ19Q2kp,2mrO1O2S4:O1S4;Q1fQ40O1O3O3O3O3S4<O3O3O4i2G1opB012Gf0Q1GQ1AftO2S4=frO6Q3|Q1Vp,1mp,1GQ1WQ40Q44Q1WQ40Q41Q2CQ19Q42p,2stQ4=O2O2O1Q4<O3O3O4g00Y_S4>p,4CE__p,1fO2Q1IQ1JQ1KQ2Fp,1fO1O2Q1OQ2Fp,1fO1Q2mO2O2Q4>p,4CE__Q3aO2Q1IQ1JQ1KQ2FQ3aO1S4?O2Q1OQ4?Q2mO2O2g00[`Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01QQ2Dp+01PQ2CQ19Q1lp,2stf{O2O2S4@f2f1Q2EQ2FQ1LQ1Mp,2stf{O2O1O1O1S4AQ2Gp+01Kp+01Jp+01Ip+01Hp+01GQ2CQ19Q1QQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1xO1O1O1O1S4BO1O1O1O1O1O1O1O1O1O1O2S4CQ2CQ19Q1\Q1\Q1QQ12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q4BO1O1S4DO1O1S4EO1O1O1O1O1O1S4FQ1`O2S4GQ1dO2S4HO2S4IQ2CQ19Q1QQ12Q12Q12Q1;Q12Q4EO1O1O1O1O1O1S4JO2S4KQ2CQ19Q1\Q4JQ1dO2O2S4Lp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~OOf}Q2Qf|Q2Sf0Q2TQ1VO1O7O3Q1IQ1iQ1WQ1ZQ1[Q1YQ1YQ4HQ1\Q4HQ1cO2S4MO4Q1gO3S4Np,1mf0O3Q1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Af{O2p,2stO3f0O4O2O2S4OO2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01MQ2Dp+01LQ2Zp+01Kp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01CQ4CQ4IQ4KQ4Lp+01Bp+01Ap+01@f~f}f|f{fzOOS4PfyQ2]fxQ2Sp,1mQ2TQ1VO1O7S4QQ2Ag00]7S4RQ1=Q1:g00]gS4SQ1=Q1QQ2{O1S4Tg00^JS4UQ1=Q1QQ1;Q12Q1;Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q2pO1S4VO1S4WO1O1O1O1O1S4XO1O1O1O1O1O1O1O1S4YO1O2O3S4Zg00_=S4[Q48O1S4\g00`OS4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:g00a<Q1:O1S4^Q1GQ1:fzO2Q4^O4Q1GQ1:p+01GO2S4_Q4^O4Q1GQ1:p+01MO2S4`Q4]Q1:Q4^Q1GQ1:Q4LO2Q4^O4S4aO4S4bQ1GQ1:p+01QO2S4cQ4]Q1:Q4]Q1:Q4^Q1GQ1:p+01CO2Q4^O4S4dQ1GQ1:p+01KO2S4eQ4]Q1:Q4^Q1GQ1:f~O2Q4^O4S4fO4O4S4gQ1GQ1:p+01SO2S4hQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q1GQ1:p+01EO2Q4^O4S4iQ1GQ1:p+01LO2S4jQ4]Q1:Q4^Q1GQ1:p+01AO2Q4^O4S4kO4S4lQ1GQ1:p+01OO2S4mQ4]Q1:Q4]Q1:Q4^Q1GQ1:Q2CQ19Q1\Q1QQ12Q12Q12Q12Q12Q1;Q1;Q4DO1O1O1O1O1O1O1O1Q1dO2S4nO2S4oO2Q4^O4S4pQ1GQ1:p+01IO2S4qQ4]Q1:Q4^Q1GQ1:f|O2Q4^O4S4rO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q1GQ1:p+01FO2Q4^O4S4sQ1GQ1:Q2DO2S4tQ4]Q1:Q4^Q1GQ1:p+01BO2Q4^O4S4uO4Q1GQ1:p+01PO2S4vQ4]Q1:Q4]Q1:Q4^Q1GQ1:Q4CO2Q4^O4S4wQ1GQ1:p+01JO2S4xQ4]Q1:Q4^Q1GQ1:f}O2Q4^O4S4yO4O4Q1GQ1:p+01RO2S4zQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q1GQ1:p+01DO2Q4^O4S4{Q1GQ1:Q2ZO2S4|Q4]Q1:Q4^Q1GQ1:p+01@O2Q4^O4S4}O4Q1GQ1:p+01NO2S4~Q4]Q1:Q4]Q1:Q4^Q1GQ1:Q4KO2Q4^O4S50Q1GQ1:p+01HO2S51Q4]Q1:Q4^Q1GQ1:f{O2Q4^O4S52O4O4O4S53O4O5fyQ2CQ19Q1QQ12Q12Q1;Q2\O1O1O1O1O2S54fxQ2Sp,1mQ2TQ1VO1O7S55g00bKS56Q1BQ2>Q1:O1S57g00cHQ4QO1Q2SO3Q1Bg00dNS58Q2<O1g00eVQ1VQ4QO2S59g00fRS5:Q2<Q55O2S5;O3Q33Q57Q2SO2g00h4S5<Q58Q2<O1g00hRQ2TQ1VO1g00inQ1Vg00kIQ2CQ19Q1~O2S5=g00l0S5>g00l\Q1DQ4ZQ4SQ1=Q1QQ1^O1S5?Q4UQ1=Q1QQ4XO1O2O3Q4SQ11Q24O1S5@Q1QQ4WO1S5AQ4UQ5@Q5AO2O3S5BO5S5Cg00mhS5DQ4PfyQ2]fxQ2SO5O3p,1mO3O2Q58Q2<O1Q1BQ58Q2<O1f0Q5:Q2<Q2AQ4RQ1=Q1:Q4ZQ4\Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q52Q51Q4^O4Q4~Q4aO4S5EQ4zQ4]Q1:Q4{Q4jQ4}O4O4S5FQ1GQ1:p+01TO2S5GQ4]Q1:Q4]Q1:Q4sQ4`Q4uO4S5HQ4vQ4]Q1:Q4pQ4xQ4yO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q4_Q4^O4S5IQ4tQ4dO4S5JQ4cQ4]Q1:Q4wQ4eQ4fO4O4Q4hQ4]Q1:Q4]Q1:Q4iQ4|Q4kO4Q4mQ4]Q1:Q50Q4qQ4rO4O4S5KO4S5LO4S5MO5fzQ54fyQ2Sp,1mQ2TQ1VO1O7O2S5NO3pB012BQ5<Q1:g00nQS5OQ2Zg00omS5PQ5@Q5BO2S5QO2Q1:Q1BQ58Q2<O1Q58Q1Xg0115S5RQ2@O2S5SQ58Q2<O1Q2>Q3JQ2?O1S5TQ58Q5SO1S5Ug012>S5VQ1Vp,1mf0g013CS5WQ5WQ5WQ5Wg013bS5XO1O1S5YO1S5ZO1S5[O4S5\Q5:Q5SQ1[Q5RQ2@Q5DQ4RQ1=Q1:Q4Zg014aS5]Q1?Q19g015LS5^Q19g0165S5_Q1?g016SS5`f0O1O4O3S5aQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4rQ4qQ4^O4Q4mQ4aO4S5bQ4hQ4]Q1:Q4iQ4`Q4kO4O4S5cQ1GQ1:p+01UO2S5dQ4]Q1:Q4]Q1:Q5IQ4~Q4dO4S5eQ4cQ4]Q1:Q4]Q1:Q4^Q1GQ1:Q4IO2Q4^O4Q4eQ4fO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q51Q4^O4S5fQ4tQ4{O4S5gQ4zQ4]Q1:Q4wQ4jQ4}O4O4Q5GQ4]Q1:Q4]Q1:Q4sQ4|Q4uO4S5hQ4vQ4]Q1:Q50Q4xQ4yO4O4S5iO4S5jO4O5S5kf{g017SS5lQ19Q2]Q5=O3fzQ2SO5p,1mO4O2Q1CQ5Ug018XS5mQ1Vf0Q5[O3g019`S5nQ5SO1S5og01:hS5pQ5SO1S5qn0100000020000S5ri2H2bsn10112F00021112H01Q1XQ5RQ2@Q58Q2<O1f0Q5:Q2<Q2AQ5RQ1>f1f4i2I1ci2J6c_regsi2K7c_fregsi2L4c_pci2M6c_fcsri2N6c_resvn0112I00015012J12K12L12M12NQ5RQ1>f1f3n0112I00015012J12K12L12M12NQ5RQ1:f1f2n0112I00015012J12K12L12M12NQ5RQ1@f1f1n0112I00015012J12K12L12M12NQ5RQ57f1f0n0112I00015012J12K12L12M12Nf0Q2TQ1VO1O7O2i2O6resultn200112O00012112I120S5sQ5pQ2<O1Q5nQ2<O1i2P1rn10112P00031112O0000Q5NO3pB012DQ5<Q1:Q2CQ19Q1\p,1GQ5QO2O2Q1:Q1BQ58Q2<O1Q58Q5SQ58Q2<O1Q2>Q5TQ5UQ5\Q5:Q5SQ1[Q5RQ2@Q5DQ5kf{Q54fzQ2SO5p,1mO4O2Q5rn10112F00021112H01Q5sQ5pQ2<O1Q5nQ2<O1n10112P00031112O0000Q5NO3pB012DQ5<Q2>Q5TO1S5tQ1GQ5Tg01<0S5uQ49O1O2Q5tQ1BQ58Q2<O1Q58Q5SQ58Q2<O1Q2>Q5TQ5Uf0Q5:Q5SQ1[Q5RQ2@Q5DQ4RQ1=Q1:Q4ZQ5aQ4]Q1:Q4]Q1:Q5cQ5dQ4]Q1:Q5eQ4cQ4]Q1:Q4pQ4eQ4fO4O4O4Q2SQ5jO4O5f{Q54fzQ2SO5p,1mO4O2Q1CQ5UQ5mQ1VQ2CQ19Q1\p,1GQ5AO2O2S5vQ5[O3Q5oQ5qn0100000020000n10112F00021112H01Q5sQ5pQ2<O1Q5nQ2<O1n10112P00031112O0000Q5NO3pB012GQ5<Q1:Q4\Q1:Q1BQ58Q2<O1Q5:Q2<Q2AQ4RQ1=Q1:Q4Zf0Q5MO5fzQ54fyQ2Sp,1mQ2TQ1VO1O7O2Q5NO3pB012DQ33Q58Q2<O1Q5;O2Q5]Q1?Q19Q5^Q19Q5_Q1?Q5`g01>\S5wQ48O1O1O4O3g01?mS5xQ48O1O6Q5VQ1Vp,1mQ5vQ5[O4g01AKS5yQ1Vp,1mp,1GQ1WQ40Q44Q1WQ40Q41Q2CQ19Q1lp,2stfwO2O2S5zO1Q4<O3O3S5{Q5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5[O1O1O1O1S5|O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5}Q49Q5[Q5vf2Q33Q2>Q40O1Q1GQ40Q49O2S5~O2Q1BQ2>Q40O1g01NmS60Q5{Q5}O2Q5~O3eQ33g01PDS61Q5[O2S62Q1BQ61Q5[g01PcS63Q49O1O3eQ33Q1:g01R8S64Q1\p,1Gg01SHS65Q5}O1S66O2O1S67O2Q1BQ1:Q5vQ67O3eO<O6Q2CQ19Q1\g01ShS68Q19Q2ZO2S69Q5QO2O2g01TRS6:p,1GQ5QO2O6Q5lQ19Q2ZQ5]Q5@Q19Q5BO3S6;O3g01V5S6<Q2ZQ5@Q5BO3O6Q59g01WTQ1VQ4PfyQ2]fxQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q12Q12Q4YO1O1O1O1O1O1O1O1S6=Q4UQ1?Q6=O2O3S6>Q5CQ1~Q33Q2>Q1@O1S6?Q1GQ1@Q6>O2S6@O2S6AQ1BQ6?g01XmS6BQ1VQ2]O2Q6@O3dQ33Q1CQ3rO2S6CQ1BQ1Cg01ZOS6DQ6>O1Q3rO3dS6EQ33Q2>Q1Xg01[OS6FQ1YO2S6GO1S6HQ1GQ6GQ1[Q6FQ1YQ5CQ1~O4O2S6IO2Q1BQ6Hg01\;S6JQ6>O1Q6IO3dS6KO>O6O4Q5<Q1:Q2EQ2Fp,1fO1O1S6LQ1:Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4}Q4jQ4^O4Q4zQ4aO4Q1GQ1:p+01VO2S6MQ4]Q1:Q5fQ1GQ1:f2O2S6NQ4{O4O4Q1GQ1:p+01XO2S6OQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q4xQ4^O4S6PQ4cQ4sO4Q5GQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stf|O2O1O1O1O2Q4uO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q4eQ4^O4S6QQ4tQ5IO4Q5dQ4]Q1:Q4wQ1GQ1:f1O2S6RQ4dO4O4Q1GQ1:p+01WO2S6SQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q4qQ4^O4S6TQ1GQ1:Q2CQ19Q1lp,2stf|O2O2O2Q4iO4Q4hQ4]Q1:Q50Q1GQ1:Q2GO2S6UQ4kO4O4O4O4f~Q2Qf}Q2Sf0Q2TQ1VO1O7O3Q1IQ1iQ1WQ1ZQ1[Q1YQ1YQ4nQ1\Q4nQ1cO2O4Q1gO3S6Vp,1mf0O3S6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Af|O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S6XQ2AQ4]Q1:Q4]Q1:Q5FQ5GQ4]Q1:Q5HQ4vQ4]Q1:Q4pQ1GQ1:f0O2S6YQ4yO4O4O4Q2SQ5LO4fzQ54fyQ2Sp,1mQ2TQ1VO1O7O3pB012Dg01\lS6ZQ1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4fQ4eQ4^O4Q4cQ4aO4Q5dQ4]Q1:Q5IQ6NQ4dO4O4Q6SQ4]Q1:Q4]Q1:Q6TQ4vQ4iO4Q4hQ4]Q1:Q4pQ1GQ1:Q4AO2Q4kO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q6PQ4tQ4sO4Q5GQ4]Q1:Q4wQ6RQ4uO4O4Q6MQ4]Q1:Q4]Q1:Q5fQ1GQ1:Q4@O2Q4{O4Q4zQ4]Q1:Q50Q6UQ4}O4O4O4O4f}Q2Qf|Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ4OO2O2pB0120O2pB0121O2pB0122O2pB0123Q4]Q1:Q4]Q1:Q4gQ4hQ4]Q1:Q4lQ4mQ4]Q1:Q4pQ1GQ1:Q6LO2S6[Q4rO4O4S6\O4Q2SQ53O4fyQ54fxQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q18O1O1O1S6]O1S6^O1O1O1O1O1O1O1O1S6_O1O1O1O1O1O1O1O1S6`Q4UQ1?Q6`O2O3S6aQ5>g02JPS6bQ1DQ4SQ1=Q1QQ1wO1S6cQ4UQ1=Q1QQ6_O1O2O3S6dQ4SQ1=Q5?Q4UQ1=Q1QQ6^O1O2O3Q4SQ5@Q1SQ4UQ5@Q1SO2O3S6eO5S6fQ1~Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4bQ4cQ4]Q1:Q4dQ1GQ1:Q4:O2S6gQ4fO4O4Q4hQ6\O4Q2SQ53O4fyQ2CQ19Q1QQ12Q12Q12Q12Q12Q1;Q2[O1S6hO1S6iO1S6jO1O1O1O1O2S6kfxQ2Sp,1mQ2TQ1VO1O7S6lQ33Q6?Q1GQ1@Q6aO2S6mO2Q1BQ6?Q6BQ1VQ54O2Q6mO3dQ6CQ1BQ1CQ6DQ6aO1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ6fQ1~O4O2S6nO2Q1BQ6HQ6JQ6aO1Q6nO3dg02GTS6oQ1VQ2TQ1VO1p,1mQ5lQ19Q2ZQ5]Q5@Q19Q6eO3S6pO3S6qQ5|Q5TQ5^Q19Q5_Q19Q5`f0O1O4pB012HS6rQ4:Q1:Q5:Q5SQ1[Q5RQ2@Q5DQ4RQ1=Q1:Q6df0Q4]Q1:Q4]Q1:Q5FQ5GQ4]Q1:Q5HQ4vQ4]Q1:Q4pQ6[Q4yO4O4S6sO4Q2SQ5LO4O5fzQ5lQ19Q54Q5=O3fyQ2SO5p,1mO4O2pB012FQ5:Q2<Q6lO2S6tg02K<S6uQ1Vp,1mp,1GQ5{Q5WQ5WQ5WQ5WQ5}O1O1O1O1S6vQ4:Q6qf2Q33Q2>Q40O1Q1GQ40Q4;O2O2g02L^S6wQ6qQ1\p,1GQ1SO2S6xQ1\p,1GQ65Q6vO1O2g02:oS6yQ1:Q6qQ2CQ19Q1\Q69Q1SO2O2Q2CQ19Q6xO2Q6<Q2ZQ5@Q6eO3Q6:p,1GQ1SO2O6g02N>S6zp,1GQ1SQ6vQ33Q1YQ1SO2O4O5O:g02I6S6{Q6tO1O;Q5<Q1:g03j6Q4:Q5PQ5@Q6eO2O2Q1:Q1BQ1:f0Q2CQ19g03kRS6|Q68Q19Q4:O2S6}Q1SO2O2S6~O3pB012DQ33Q1:Q6~O2g02:GS70g03l0S71Q4:Q6pO3S72g03l\Q4:Q5@Q6eO3O6Q1BQ1:Q72Q6~Q1:eO3Q6ZQ1VQ6XQ4]Q1:Q4]Q1:Q4]Q1:Q5EQ4zQ4]Q1:Q4{Q6gQ4}O4O4Q5GQ6sO4S73Q2SQ5LO4fzQ6kfyQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q1;Q1;Q1;Q6]O1S74O1O1O1O1O1O1O1O1S75O1O1O1O1O1O1O1O1S76Q4UQ1?Q76O2O3S77g027TS78Q71Q4SQ1=Q1QQ24O1S79Q4UQ1=Q1QQ75O1O2O3Q4SQ1=Q6cQ4UQ1=Q1QQ74O1O2O3Q6eO4S7:Q1~Q2AQ4]Q1:Q73Q2SQ4]Q1:Q4]Q1:Q5JQ4cQ4]Q1:Q4wQ1GQ1:Q6~O2Q4fO4O4Q4hQ5KO4O4fzQ2CQ19Q1QQ12Q12Q1;Q6jO1O1O1O1O2S7;fyQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q77O2S7<O2Q1BQ6?Q6BQ1VQ6kO2Q7<O3dQ6CQ1BQ1CQ6DQ77O1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ7:Q1~O4O2S7=O2Q1BQ6HQ6JQ77O1Q7=O3dg028lS7>Q1:Q1:Q5:Q2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q5bQ4hQ4]Q1:Q4iQ6gQ4kO4O4Q5dQ4]Q1:Q5eQ4cQ4]Q1:Q4pQ6[Q4fO4O4O4S7?Q2SQ4]Q1:Q4]Q1:Q5gQ4zQ4]Q1:Q4wQ6YQ4}O4O4Q5GQ5iO4O4f{Q7;fzQ2Sp,1mQ2TQ1VO1O7O2i2Q1tpB012QQ72Q6~f0O5Q5<Q1YQ2kp,2mrO1Q1YQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4kQ4`Q4^O4Q4hQ4aO4S7@Q6SQ4]Q1:Q6TQ6NQ4iO4O4Q1GQ1:p+01YO2S7AQ4]Q1:Q4]Q1:Q6QQ4zQ5IO4S7BQ5dQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stf}O2O1O1O1O2Q4dO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q4jQ4^O4S7CQ4tQ5fO4S7DQ6MQ4]Q1:Q4wQ6RQ4{O4O4Q6OQ4]Q1:Q4]Q1:Q6PQ1GQ1:Q2CQ19Q1lp,2stf}O2O2O2Q4sO4Q5GQ4]Q1:Q50Q6UQ4uO4S7EO4O4O4p+01@Q2Qf~Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Af}O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S7FQ2AQ4]Q1:Q7?Q2SQ4]Q1:Q4]Q1:Q5gQ4zQ4]Q1:Q4wQ1GQ1:Q2CQ19Q6|f0Q1SO2O2O2Q4}O4O4Q5GQ5iO4O4f{Q7;fzQ2Sp,1mQ2TQ1VO1O7O3i2R1zpB012RQ5<Q1YQ1bQ1SQ2tp,2mrO1O2S7GQ1YQ2;Q1VQ7FQ2AQ4]Q1:Q7?Q2SQ4]Q1:Q4]Q1:Q5gQ4zQ4]Q1:Q4wQ1GQ1:Q2CQ19f0O2S7HO2Q4}O4O4Q5GQ5iO4O4f{Q7;fzQ2Sp,1mQ2TQ1VO1O7O3pB012RQ5<Q1:Q5Og01b0S7IQ5PQ5@Q4SQ5@Q1RQ4UQ5@Q1RO2O3S7JO2S7KO2Q1:Q1BQ1:f0Q2GO3pB012DS7LQ5<Q1:Q2CQ19Q1\Q1KQ7KO2O2Q7LQ33Q1:Q2GO2Q2CQ19Q1\Q68Q19Q2CQ19Q1KO2S7MO2S7NQ7KO2O2Q6:Q1KQ7KO2O6Q70g028@S7OQ7IQ5]Q5@Q19Q7JO3O3S7Pg02;MQ7IQ5@Q7JO3O6Q1BQ1:Q7PQ2GQ1:eO3Q6ZQ1VQ7FQ4]Q1:Q7?Q2SQ4]Q1:Q4]Q1:Q5gQ4zQ4]Q1:Q4wQ1GQ1:Q2CQ19Q7GO2S7QO2S7RQ4}O4O4S7SQ5GQ5iO4O4f{Q7;fzQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q1;Q1;Q1tO1O1O1O1S7TO1O1O1O1O1O1O1O1S7UQ4UQ1?Q7UO2O3S7VQ78Q7OQ4SQ1=Q1QQ4VO1S7WQ4UQ1=Q1QQ7TO1O2O3Q4SQ1=Q1KQ4UQ1=Q2lO2O3Q7JO4S7XQ1~Q2AQ4]Q1:Q7?Q2SQ4]Q1:Q7SQ5GQ4]Q1:Q5hQ4vQ4]Q1:Q50Q6UQ4yO4O4O4O4S7Yf{Q2CQ19Q1QQ12Q12Q12Q1;Q6iO1S7ZO1O1O1O1S7[O2S7\fzQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q7VO2S7]O2Q1BQ6?Q6BQ1VQ7;O2Q7]O3dQ6CQ1BQ1CQ6DQ7VO1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ7XQ1~O4O2S7^O2Q1BQ6HQ6JQ7VO1Q7^O3dQ7>Q1:Q1:Q5:Q2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4yQ4xQ4^O4Q4vQ4aO4Q5GQ4]Q1:Q4sQ6gQ4uO4O4Q6MQ4]Q1:Q4]Q1:Q5fQ4mQ4{O4Q4zQ4]Q1:Q4pQ6[Q4}O4O4O4S7_Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q6TQ4tQ4iO4Q4hQ4]Q1:Q4wQ7RQ4kO4O4S7`Q5dQ4]Q1:Q4]Q1:Q5IQ4|Q4dO4S7aQ4cQ4]Q1:Q50Q6YQ4fO4O4O4O4f|Q7\f{Q2Sp,1mQ2TQ1VO1O7O2pB012QQ7PQ2Gf0O5Q6ZQ1VQ7FQ7Yf{Q7\fzQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q25O1S7bO1O1O1O1O1O1O1O1O1O1O1O1O1O1S7cQ4UQ1?Q7cO2O3S7dg01^JS7eg01_6Q4SQ1=Q79Q4UQ1=Q79O2O3Q4SQ1=Q1KQ4UQ1=Q1KO2O3Q4SQ11Q2{O1S7fQ5AQ4UQ7fQ5AO2O3S7gO4S7hQ1~Q2AQ7Yf{Q1CQ1:g01_hS7iQ19Q7QQ7MO3S7jQ2QQ2CQ19Q1QQ12Q12Q1;Q7ZO1O1O1O1S7kO2S7ln0100000020000S7mfzQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q7dO2S7nO2Q1BQ6?Q6BQ1VQ7\O2Q7nO3dQ6CQ1BQ1CQ6DQ7dO1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ7hQ1~O4O2S7oO2Q1BQ6HQ6JQ7dO1Q7oO3dg01`US7pQ1:Q5:Q2<Q2AQ4]Q1:Q7_Q2SQ4]Q1:Q7`Q5dQ4]Q1:Q7aQ4cQ4]Q1:Q50Q6UQ4fO4O4O4O4f|f0f{Q2Sp,1mQ2TQ1VO1O7O2pB012EQ1CQ1:Q7iQ19Q7QQ7IO3Q5lQ19Q7\Q5]Q7fQ19Q7gO3O3Q5lQ19Q7\Q5=O3n0100000020101Q7mg01bUS7qQ7jQ7[Q2PQ7kQ1~Q7fQ7gQ33Q1YQ2PO2S7rQ33Q1YQ7kO2O9O4Q7jQ1CQ33Q1Cf0O2S7sQ1BQ1CQ7jf0O3S7tQ1CQ7tQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4iQ4cQ4^O4Q6SQ4aO4S7uQ1GQ1:p+01[O2S7vQ4]Q1:Q4]Q1:Q4^Q4`Q4^O4S7wQ6NQ6TO4O4Q1GQ1:p+01]O2S7xQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q4mQ4^O4S7yQ6MQ6QO4S7zQ7AQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01BO2O1O1O1O2Q5IO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q4vQ4^O4S7{Q4tQ7CO4S7|Q1GQ1:p+01ZO2S7}Q4]Q1:Q4wQ6RQ5fO4O4Q1GQ1:p+01\O2S7~Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q4~Q4^O4S80Q1GQ1:Q2CQ19Q1lp,2stp+01BO2O2O2Q6PO4Q6OQ4]Q1:Q50Q6UQ4sO4S81O4O4O4p+01DQ2Qp+01CQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01BO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q7@Q6SQ4]Q1:Q6TQ6gQ4iO4O4Q7AQ4]Q1:Q7BQ5dQ4]Q1:Q4pQ6[Q4dO4O4O4Q2SQ4]Q1:Q4]Q1:Q7DQ6MQ4]Q1:Q4wQ7RQ4{O4O4Q6OQ4]Q1:Q4]Q1:Q6PQ4|Q4sO4Q5GQ7EO4O4O4p+01@Q1CQ1:f1Q2QQ7ln0100000020000f~Q2Sp,1mQ2TQ1VO1O7O3i2S1KpB112Sf1Q1BQ1CQ7jQ1DO3Q33Q1YQ1KO2Q1BQ1YQ1KQ7NO3S82dS83Q82Q5<Q1YQ7NQ1YQ1BQ1CQ3bQ68Q19Q7QO2S84f0O2S85Q1DO3pB012Rf1Q1Kf0O6Q1BQ1CQ3bQ84Q1KO2S86Q1DO3Q3~Q1YQ84Q1YQ1BQ1CQ3bf0Q1KO2S87Q1DO3pB012Rf0Q7Gg03n:Q7Gg03o^Q7GQ39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ1YQ1WQ3Ig03PlS88g03QXS89Q1Yg0416S8:Q1Yg041_Q1YQ1SO2S8;g03PCS8<Q1YQ5WQ5XO1O2O3Q8<Q1YQ5XO2S8=O3g03RAS8>O2Q1WQ3Ig03OWS8?Q8=Q88Q89Q1YQ8=Q8<Q1YQ5ZO2O3Q8>O2O2Q1fQ3IO1O3O3Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3[Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3YQ3WQ3UQ1YQ1QQ13O1O2O4Q3ZO7O7Q2RQ3PO1Q3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3VQ3Wg03T4S8@Q1YQ3UQ1YQ1SO2S8AQ3YO3S8BO4Q3ZO7Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ8Bg020mS8Cg021TS8DQ1YQ3UQ1YQ1RO2S8EQ19O3S8FO4Q3ZO7O7O8Q3]Q3^pB2125pB2126pB2127pB0128Q1YQ1IQ3_Q1Jf0Q1QQ13O1O2O2Q1IQ1JQ1KQ1bQ1Sf1O2S8GO2Q1OQ8GQ2mO2O2pB1000pB1128f0Q2tp,2mrO1fSO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?O2O2S8HO6Q1BQ1CQ3bQ7GQ1KO2S8IQ1DO3Q3pQ3qf0Q7GQ1Kf1O3S8JQ1BQ1YQ7GQ1KO3S8Kg024VS8LQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q6TQ5dQ4^O4Q7vQ4aO4Q1GQ1:p+01_O2S8MQ4]Q1:Q4]Q1:Q4^Q4cQ4^O4S8NQ6NQ7wO4O4Q1GQ1:p+01aO2S8OQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q4hQ4^O4S8PQ7}Q7yO4Q7xQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01FO2O1O1O1O2Q6QO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q5GQ4^O4S8QQ4tQ7{O4Q1GQ1:p+01^O2S8RQ4]Q1:Q4wQ6RQ7CO4O4Q1GQ1:p+01`O2S8SQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q4zQ4^O4S8TQ1GQ1:Q2CQ19Q1lp,2stp+01FO2O2O2Q80O4Q7~Q4]Q1:Q50Q6UQ6PO4O4O4O4p+01HQ2Qp+01GQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01FO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q7uQ7vQ4]Q1:Q7wQ6gQ6TO4O4Q7xQ4]Q1:Q7zQ7AQ4]Q1:Q4pQ6[Q5IO4O4O4Q2SQ4]Q1:Q4]Q1:Q7|Q7}Q4]Q1:Q4wQ7RQ5fO4O4Q7~Q4]Q1:Q4]Q1:Q80Q4|Q6PO4Q6OQ81O4O4O4p+01DQ2Qp+01CQ2Sp,1mQ2TQ1VO1O7O3Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3Hp-0p-0Q1YQ1WQ3IQ88Q89Q1YQ8<Q1YQ5YO2S8UQ8:Q1YQ8;Q8=O3O3Q8>O2Q1fQ3IO1O3Q3JQ3IO1g04CNS8VQ1YQ8VQ1YQ3Kf1g02OWS8WQ1YO1O4f1Q8WQ1YO1O4Q3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ8@Q1YQ8AQ3XQ1YQ14O2S8XO3g04DPS8YQ3VO4Q3ZO7Q2RQ3PO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3VQ3WQ8XO4Q3ZO7g03RmS8ZQ3NQ1YO1Q3OQ3PQ3PQ3Qf3O6S8[O7Q2RQ3PO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3Qg04ClQ3NQ1YO1Q3OQ3PQ3PQ3QQ3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ8XQ8YQ3VO4Q3ZO7O6Q2RQ3PO1Q8ZQ3NQ1YO1Q3OQ3PQ3PQ3Qf4O6O8O8O8Q3]Q3^pB2125pB2126pB2127pB0128i2T4__p1pB012Ti2U4__p2pB012Up-0p-0Q1YQ1BQ1YQ1bQ1Sf0O2Q1KO3Q1IQ3`f2O2Q1BQ1Yf2Q1KO3g03WZS8\pB1000f5pB1000pB1000pB1000pB1128pB112TpB112Uf0Q8\Q2uQ2tp,2mrO1f9fXfGO6pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO2pB212Si2V1HpB212VpB212SpB212SpB212VpB012SQ1BQ1CQ7jQ3rO3Q83Q82Q5<Q1YQ7NQ1YQ1BQ1CQ85Q3rO3pB012Rf1Q1Kf0O6Q1BQ1CQ86Q3rO3Q3~Q1YQ84Q1YQ1BQ1CQ87Q3rO3pB012Rf0Q7GQ8HO6Q1BQ1CQ8IQ3rO3Q3yQ3zQ8JQ3vQ8KO1Q5<Q1:g042HQ2GQ4:O2Q1:Q1BQ1:f0Q2CQ19g043dS8]Q1?g044KS8^Q1RQ1}Q6}Q1SO2O2O2O2S8_O3pB012DQ33Q1:Q8_O2Q5]Q1?Q19g044kS8`g045SS8ag046?S8bQ2GO1Q8bQ4:O1O3O3S8cg046gQ2GQ4:O2O6Q1BQ1:Q8cQ8_Q1:eO3Q6ZQ1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q6PQ6MQ4^O4Q7~Q4aO4Q8SQ4]Q1:Q8TQ6NQ80O4O4Q1GQ1:p+01bO2S8dQ4]Q1:Q4]Q1:Q8QQ7vQ7{O4Q8RQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01GO2O1O1O1O2Q7CO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q5dQ4^O4S8eQ4tQ8NO4Q8MQ4]Q1:Q4wQ6RQ7wO4O4Q8OQ4]Q1:Q4]Q1:Q8PQ1GQ1:Q2CQ19Q1lp,2stp+01GO2O2O2Q7yO4Q7xQ4]Q1:Q50Q6UQ6QO4O4O4O4p+01IQ2Qp+01HQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01GO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4sQ4zQ4^O4Q6OQ4aO4S8fQ7~Q4]Q1:Q80Q6gQ6PO4O4Q8RQ4]Q1:Q4]Q1:Q7{Q6SQ7CO4Q7}Q4]Q1:Q4pQ6[Q5fO4O4S8gO4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q8NQ4tQ7wO4Q7vQ4]Q1:Q4wQ7RQ6TO4O4Q7xQ4]Q1:Q4]Q1:Q7yQ4|Q6QO4Q7AQ4]Q1:Q50Q6UQ5IO4O4O4S8hO4p+01EQ7lp+01DQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q12Q12Q1;Q1yO1O1S8iO1O1O1O1O1O1O1O1S8jO1O1O1O1O1O1O1O1S8kQ4UQ1?Q8kO2O3S8lg048CQ8aQ4SQ1=Q6cQ4UQ1=Q1QQ8jO1O2O3Q4SQ1=Q7WQ4UQ1=Q1QQ8iO1O2O3Q4SQ1=Q6cQ4UQ1=Q6cO2O3S8mO4S8nQ1~Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q8fQ7~Q4]Q1:Q80Q1GQ1:Q8_O2Q6PO4O4Q8RQ8gO4Q2SQ8hO4p+01EQ2CQ19Q1QQ12Q12Q12Q12Q1;Q6hO1S8oO1S8pO1O1O1O1O2S8qp+01DQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q8lO2S8rO2Q1BQ6?Q6BQ1VQ7lO2Q8rO3dQ6CQ1BQ1CQ6DQ8lO1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ8nQ1~O4O2S8sO2Q1BQ6HQ6JQ8lO1Q8sO3dQ7>Q1:Q1:Q5:Q2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q5IQ4hQ4^O4Q7AQ4aO4S8tQ7xQ4]Q1:Q7yQ6YQ6QO4O4Q8MQ4]Q1:Q4]Q1:Q8NQ6OQ7wO4Q7vQ4]Q1:Q4pQ6[Q6TO4O4S8uO4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q8TQ4tQ80O4Q7~Q4]Q1:Q4wQ7RQ6PO4O4Q8RQ4]Q1:Q4]Q1:Q7{Q4|Q7CO4Q7}Q4]Q1:Q50Q6UQ5fO4O4O4S8vO4p+01FQ8qp+01EQ2Sp,1mQ2TQ1VO1O7S8wO2pB012QQ8cQ8_f0O5Q5<Q1YQ2kp,2mrO1Q1YQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q6QQ6SQ4^O4Q7xQ4aO4S8xQ8OQ4]Q1:Q8PQ6NQ7yO4O4Q1GQ1:p+01cO2S8yQ4]Q1:Q4]Q1:Q8eQ7~Q8NO4S8zQ8MQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01HO2O1O1O1O2Q7wO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q6MQ4^O4S8{Q4tQ8TO4S8|Q8SQ4]Q1:Q4wQ6RQ80O4O4Q8dQ4]Q1:Q4]Q1:Q8QQ1GQ1:Q2CQ19Q1lp,2stp+01HO2O2O2Q7{O4Q8RQ4]Q1:Q50Q6UQ7CO4S8}O4O4O4p+01JQ2Qp+01IQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01HO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S8~Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q8tQ7xQ4]Q1:Q7yQ1GQ1:Q2CQ19Q8]Q1?Q8^Q1RQ1}f0Q1SO2O2O2O2O2Q6QO4O4Q8MQ8uO4Q2SQ8vO4p+01FQ8qp+01EQ2Sp,1mQ2TQ1VO1O7O3pB012RQ5<Q1:Q2EQ2FQ1PQ1RQ1\Q1}Q2kp,2mrO1Q1SO2S90Q1QQ13O1O2O2O1O1Q1:Q2;Q1VQ8~Q8wO3pB012DQ5<Q1YQ2op,2mrO1Q1YQ2;Q1VQ8~Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q8tQ7xQ4]Q1:Q7yQ1GQ1:Q2EQ2FQ1PQ1RQ1\f0Q1QQ13O1O2O2O1O1O2Q6QO4O4Q8MQ8uO4Q2SQ8vO4p+01FQ8qp+01EQ2Sp,1mQ2TQ1VO1O7O3pB012RQ5<Q1:g048oQ2EQ2FQ1PQ1RQ1\Q2op,2mrO1Q1QQ13O1O2O2S91O1O1S92Q5PQ5@Q4SQ5@Q1QQ1;Q1;Q1;Q1;Q1;Q1;Q2xO1O1O1O1O1O1S93O1S94Q4UQ5@Q94O2O3S95O2O2Q1:Q1BQ1:f0Q2CQ19Q8]Q1?Q1\Q68Q19Q92O2g04:LQ13O1O2O2O2S96O3pB012DQ33Q1:Q96O2Q5]Q1?Q19Q8`Q7OQ8bQ92O1Q5]Q5@Q1?Q95O3O3O3S97g04:jQ92Q95O2O6Q1BQ1:Q97Q96Q1:eO3Q6ZQ1VQ8~Q4]Q1:Q4]Q1:Q4]Q1:Q8tQ7xQ4]Q1:Q7yQ1GQ1:Q92O2Q6QO4O4Q8MQ8uO4Q2SQ8vO4p+01FQ8qp+01EQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q1;Q1;Q12Q12Q1;Q1;Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q93O1O1O1O1O1S98O1O1O1O1O1O1O1O1S99O1O1O1O1O1O1O1O1S9:Q4UQ1?Q9:O2O3S9;g04<GQ4SQ1=Q6cQ4UQ1=Q1QQ99O1O2O3Q4SQ1=Q6cQ4UQ1=Q1QQ98O1O2O3Q95O3S9<Q1~Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q8tQ7xQ4]Q1:Q7yQ1GQ1:Q96O2Q6QO4O4Q8MQ8uO4Q2SQ8vO4p+01FQ2CQ19Q1QQ12Q12Q1;Q8pO1O1O1O1S9=O2S9>p+01EQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q9;O2S9?O2Q1BQ6?Q6BQ1VQ8qO2Q9?O3dQ6CQ1BQ1CQ6DQ9;O1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ9<Q1~O4O2S9@O2Q1BQ6HQ6JQ9;O1Q9@O3dQ7>Q1:Q1:Q5:Q2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q5fQ5GQ4^O4Q7}Q4aO4S9AQ8RQ4]Q1:Q7{Q6YQ7CO4O4Q8SQ4]Q1:Q4]Q1:Q8TQ7AQ80O4Q7~Q4]Q1:Q4pQ6[Q6PO4O4S9BO4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q8PQ4tQ7yO4Q7xQ4]Q1:Q4wQ7RQ6QO4O4Q8MQ4]Q1:Q4]Q1:Q8NQ4|Q7wO4Q7vQ4]Q1:Q50Q6UQ6TO4O4O4S9CO4p+01GQ9>p+01FQ2Sp,1mQ2TQ1VO1O7S9DO2pB012QQ97Q96f0O5Q5<Q1:Q2EQ2Fg04=3Q91Q1QQ13O1O2O1O1Q1:Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q7CQ6OQ4^O4Q8RQ4aO4Q8dQ4]Q1:Q8QQ6NQ7{O4O4Q1GQ1:p+01dO2S9EQ4]Q1:Q4]Q1:Q8{Q7xQ8TO4Q8SQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01IO2O1O1O1O2Q80O4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q6SQ4^O4S9FQ4tQ8PO4Q8OQ4]Q1:Q4wQ6RQ7yO4O4Q8yQ4]Q1:Q4]Q1:Q8eQ1GQ1:Q2CQ19Q1lp,2stp+01IO2O2O2Q8NO4Q8MQ4]Q1:Q50Q6UQ7wO4O4O4O4p+01KQ2Qp+01JQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01IO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q9DO3pB012DQ6ZQ1VQ8~Q4]Q1:Q4]Q1:Q4]Q1:Q8tQ7xQ4]Q1:Q7yQ1GQ1:Q2EQ4?O1S9GO2S9HQ6QO4O4Q8MQ8uO4Q2SQ8vO4S9Ip+01FQ9>p+01EQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q1;Q1zO1S9JO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S9KQ4UQ1?Q9KO2O3S9LQ7eg04=PQ4SQ1=Q4TQ4UQ1=Q1QQ9JO1O2O3Q8mQ4SQ7fQ1QQ16O1S9MQ4UQ7fQ9MO2O3S9NO4S9OQ1~Q2AQ9Ip+01FQ1CQ1:Q3dQ7iQ19Q6LQ9GO3O1S9PQ2QQ2CQ19Q1QQ12Q12Q12Q1;Q8oO1S9QO1O1O1O1S9RO2S9Sn0100000020000S9Tp+01EQ2Sp,1mQ2TQ1VO1O7Q33Q6?Q1GQ1@Q9LO2S9UO2Q1BQ6?Q6BQ1VQ9>O2Q9UO3dQ6CQ1BQ1CQ6DQ9LO1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ9OQ1~O4O2S9VO2Q1BQ6HQ6JQ9LO1Q9VO3dQ7pQ1:Q5:Q2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q9AQ8RQ4]Q1:Q7{Q9HQ7CO4O4Q8SQ9BO4Q2SQ9CO4p+01Gf0p+01FQ2Sp,1mQ2TQ1VO1O7O2pB012EQ1CQ1:Q9PQ5lQ19Q9>Q5]Q7fQ19Q9NO3O3Q5lQ19Q9>Q5=O3n0100000020101Q9TQ7qQ9PQ9=Q2PQ9RQ1~Q7fQ9NQ7rQ33Q1YQ9RO2O9O4Q9PQ1CQ7sQ1BQ1CQ9Pf0O3S9WQ1CQ9WQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q7yQ7vQ4^O4Q8OQ4aO4S9XQ1GQ1:p+01eO2S9YQ4]Q1:Q9FQ6NQ8PO4O4Q1GQ1:p+01gO2S9ZQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q7AQ4^O4S9[Q8SQ8eO4S9\Q8yQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01LO2O1O1O1O2Q8NO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q7}Q4^O4S9]Q4tQ8{O4S9^Q9EQ4]Q1:Q4wQ6RQ8TO4O4Q1GQ1:p+01fO2S9_Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q6OQ4^O4S9`Q1GQ1:Q2CQ19Q1lp,2stp+01LO2O2S9aO2Q8QO4Q8dQ4]Q1:Q50Q6UQ7{O4S9bO4S9cO4O4p+01NQ2Qp+01MQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01LO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q8xQ8OQ4]Q1:Q8PQ9HQ7yO4O4Q8yQ4]Q1:Q8zQ8MQ4]Q1:Q4pQ6[Q7wO4O4O4Q2SQ4]Q1:Q4]Q1:Q8|Q8SQ4]Q1:Q4wQ7RQ80O4O4Q8dQ4]Q1:Q4]Q1:Q8QQ4|Q7{O4Q8RQ8}O4O4O4p+01JQ1CQ1:f1Q2QQ9Sn0100000020000p+01IQ2Sp,1mQ2TQ1VO1O7O3i2W2K2pB112Wf1Q1BQ1CQ9PQ1DO3g0255S9dQ1BQ1CQ3dQ3bQ68Q19Q6LO2S9eQ68Q19Q9GO2S9fO2S9gO1S9hQ1DO3S9iQ1BQ1CQ9gQ3rO3S9jpB1000Q9jQ9ipB1000Q3uQ9gO1f0O4Q9jQ3yQ3zf0Q9eQ9ff1O3S9kQ3vQ1BQ1YQ9eQ9fO3S9lO1Q3~Q1YQ9eQ1YQ3vQ1BQ1Yf0Q9fO3S9mO1pB012Rf0Q2Fp,1fO1g01eMS9np,4CE__Q2Fp,1fO1Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ1YQ1fQ3IO1Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3[Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3YQ8CQ8FO4Q3ZO7O7S9oQ2RQ3PO1Q9oO8Q3]Q3^pB2125pB2126pB2127pB0128S9pQ1YQ1IQ3_Q1Of0Q2mO2O2Q1IQ3`Q1Of1Q2mO2O2S9qpB1000pB1128S9rf0Q2Fp,1fO1fLO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO3S9sO6Q3vQ1BQ1YQ2Fp,1fO1Q9fO3S9tO1Q3~Q1YQ9fQ1YQ3vQ1BQ1YQ2Fp,1fO1f0O3S9uO1pB012Rf0Q4?Q9np,4CE__Q4?Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ9pQ9rf0Q4?fLO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO3S9vO6Q3vQ1BQ1YQ2Fp,1fO1Q4?O3S9wO1Q8LQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q8PQ8MQ4^O4Q9YQ4aO4Q1GQ1:p+01iO2S9xQ4]Q1:Q4]Q1:Q4^Q7vQ4^O4S9yQ6NQ9FO4O4Q1GQ1:p+01kO2S9zQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q7xQ4^O4S9{Q9EQ9[O4Q9ZQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01PO2O1O1O1O2Q8eO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q8RQ4^O4S9|Q4tQ9]O4Q1GQ1:p+01hO2S9}Q4]Q1:Q4wQ6RQ8{O4O4Q1GQ1:p+01jO2S9~Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q7~Q4^O4S:0Q1GQ1:Q2CQ19Q1lp,2stp+01PO2O2O2Q9`O4Q9_Q4]Q1:Q50Q6UQ8QO4O4O4O4p+01RQ2Qp+01QQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01PO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S:1Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q9XQ9YQ4]Q1:Q9FQ9HQ8PO4O4Q9ZQ4]Q1:Q9\Q8yQ4]Q1:Q4pQ6[Q8NO4O4O4S:2Q2SQ4]Q1:Q4]Q1:Q9^Q9EQ4]Q1:Q4wQ7RQ8TO4O4S:3Q9_Q4]Q1:Q4]Q1:Q9`Q4|Q8QO4Q8dQ9bO4O4O4S:4p+01NQ2Qp+01MQ2Sp,1mQ2TQ1VO1O7O3f0Q5<Q1YQ3aQ1YQ1BQ1YQ2Ff0O1Q4?O3i2X1fpB012XQ33Q1YQ4?O2p,1ffLO6O1O2pB212WpB212WpB212WpB212VpB212WpB012WQ1BQ1CQ9PQ3rO3Q9dQ1BQ1CQ9hQ3rO3S:5Q1BQ1CQ9gQ1DO3S:6pB1000Q:6Q:5pB1000g04?AQ9gO1f0O4Q:6Q3pQ3qQ9kQ9lQ3~Q1YQ9eQ1YQ9mpB012Rf0Q2Fp,1fO1Q9sO6Q9tQ3~Q1YQ9fQ1YQ9upB012Rf0Q4?Q9vO6Q9wQ6ZQ1VQ:1Q:4p+01NQ9Sp+01MQ2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q2MO1O1O1O1O1O1O1O1S:7O1O1O1O1O1O1O1O1S:8Q4UQ1?Q:8O2O3S:9Q5>Q6bQ1DQ4SQ1=Q5?Q4UQ1=Q1QQ:7O1O2O3S::Q4SQ1=Q5?Q4UQ1=Q1QQ2MO1O2O3Q4SQ5@Q1cQ4UQ5@Q1cO2O3S:;O5S:<Q1~Q2AQ4]Q1:Q:2Q2SQ4]Q1:Q:3Q9_Q9cO4O4p+01NQ2CQ19Q1QQ12Q12Q1;Q9QO1O1O1O1O2S:=p+01MQ2Sp,1mQ2TQ1VO1O7S:>Q33Q6?Q1GQ1@Q:9O2S:?O2Q1BQ6?Q6BQ1VQ9SO2Q:?O3dQ6CQ1BQ1CQ6DQ:9O1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ:<Q1~O4O2S:@O2Q1BQ6HQ6JQ:9O1Q:@O3dQ6oQ1VQ2TQ1VO1p,1mQ5lQ19Q2ZQ5]Q5@Q19Q:;O3O3S:AQ5|Q6rQ9aQ1:Q5:Q5SQ1[Q5RQ2@Q5DQ4RQ1=Q1:Q::f0Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q7{Q7~Q4^O4Q8dQ4aO4Q9_Q4]Q1:Q9`Q9HQ8QO4O4Q9}Q4]Q1:Q4]Q1:Q9]Q8OQ8{O4Q9EQ4]Q1:Q4pQ6[Q8TO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q9yQ4tQ9FO4Q9YQ4]Q1:Q4wQ7RQ8PO4O4Q9ZQ4]Q1:Q4]Q1:Q9[Q4|Q8eO4Q8yQ4]Q1:Q50Q6UQ8NO4O4O4O4O5p+01OQ5lQ19Q9SQ5=O3p+01NQ2SO5p,1mO4O2pB012FQ5:Q2<Q:>O2S:BQ6uQ1Vp,1mp,1GQ1WQ40Q44Q1WQ40Q41Q9aO1S:CQ4<O3O3Q5|Q9aQ:AfFQ33Q2>Q40O1Q1GQ40Q:CO2O2Q6wQ:AQ1\p,1GQ1cO2S:DQ1\p,1GQ65Q5|O1S:EO2Q6yQ1:Q:AQ2CQ19Q1\Q69Q1cO2O2Q2CQ19Q:DO2Q6<Q2ZQ5@Q:;O3Q6:p,1GQ1cO2O6Q6zp,1GQ1cQ5|Q33Q1YQ1cO2S:FO4O5O:Q6{Q:BO1O;p,2MRQ2Xp,4CE__p,4RN__p,2stp,1mO4Q1Ig02Xgp,4CE__p,2stO2S:GQ1Ig02ZKp,4RN__p,2stp,1mO3S:HQ1Ig02[mp,4RN__p,1mO2Q1Ig02]Sp,4RN__p,2stp,1mO3Q1Ig02_7p,2stp,1mO2g02`\p,2stp,1mO2O2O2O2S:IO2S:JQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q8eQ8OQ4^O4Q9ZQ4aO4S:KQ9zQ4]Q1:Q9{Q6NQ9[O4O4Q1GQ1:p+01mO2S:LQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q8MQ4^O4S:MQ9_Q9yO4S:NQ9xQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01RO2O1O1O1O2Q9FO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q8SQ4^O4S:OQ4tQ:0O4S:PQ9~Q4]Q1:Q4wQ6RQ9`O4O4Q1GQ1:p+01lO2S:QQ4]Q1:Q4]Q1:Q9|Q1GQ1:Q2CQ19Q1lp,2stp+01RO2O2O2Q9]O4Q9}Q4]Q1:Q50Q6UQ8{O4O4S:RO4O4p+01TQ2Qp+01SQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01RO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q8NQ7xQ4^O4Q8yQ4aO4Q9ZQ4]Q1:Q9[Q9HQ8eO4O4Q9xQ4]Q1:Q4]Q1:Q9yQ8dQ9FO4Q9YQ4]Q1:Q4pQ6[Q8PO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q:0Q4tQ9`O4Q9_Q4]Q1:Q4wQ7RQ8QO4O4Q9}Q4]Q1:Q4]Q1:Q9]Q1GQ1:Q2CQ19Q1lp,2stp+01NO2O2O2Q8{O4Q9EQ4]Q1:Q50Q6UQ8TO4O4O4O4p+01PQ:=p+01OQ2Sp,1mQ2TQ1VO1O7O3f0Q:GQ:JQ1IQ:HQ:IQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q9[Q9YQ4^O4Q9zQ4aO4S:SQ1GQ1:p+01oO2S:TQ4]Q1:Q4]Q1:Q4^Q8OQ4^O4S:UQ6NQ9{O4O4Q1GQ1:p+021O2S:VQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q8yQ4^O4S:WQ9~Q:MO4S:XQ:LQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01VO2O1O1O1O2Q9yO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q9EQ4^O4S:YQ4tQ:OO4S:ZQ1GQ1:p+01nO2S:[Q4]Q1:Q4wQ6RQ:0O4O4Q1GQ1:p+020O2S:\Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q8dQ4^O4S:]Q1GQ1:Q2CQ19Q1lp,2stp+01VO2O2O2Q9|O4Q:QQ4]Q1:Q50Q6UQ9]O4O4S:^O4O4p+01XQ2Qp+01WQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01VO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q:KQ9zQ4]Q1:Q9{Q9HQ9[O4O4Q:LQ4]Q1:Q:NQ9xQ4]Q1:Q4pQ6[Q9FO4O4O4Q2SQ4]Q1:Q4]Q1:Q:PQ9~Q4]Q1:Q4wQ7RQ9`O4O4Q:QQ:RO4O4p+01TQ:=p+01SQ2Sp,1mQ2TQ1VO1O7O3f0Q:HQ1IQ3|Q1Vp,1mQ1]g02bAp,4RN__p,2stO2O4S:_Q1Ig02ciS:`Q1Vp,1mQ1ag02e=S:ap,2stO1O4S:bQ1IQ:`Q1Vp,1mQ1\Q1]Q1QQ12Q12Q12Q12Q1;Q4VO1O1O1O1O1O1O2g02f[p,2stO1O4Q1Ig02h8S:cQ1Vp,1mQ1\Q1]Q1QQ12Q12Q12Q12Q1;Q2|O1O1O1O1O1O1O2g02iKp,2stO1O4Q1IQ:cQ1Vp,1mQ1\Q1]Q1QQ12Q12Q12Q12Q1;Q1;Q2{O1O1O1O1O1O1O1O2g02jlp,2stO1O4Q3|Q1Vp,1mQ1\Q1]Q1QQ12Q12Q12Q12Q1;Q4WO1O1O1O1O1O1O2g02lKp,2stO1O4O2O2O2S:dO2S:eQ:IQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q9{Q9xQ4^O4Q:TQ4aO4S:fQ1GQ1:p+023O2S:gQ4]Q1:Q4]Q1:Q4^Q9YQ4^O4S:hQ6NQ:UO4O4Q1GQ1:p+025O2S:iQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q9ZQ4^O4S:jQ:[Q:WO4S:kQ:VQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01ZO2O1O1O1O2Q:MO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q9}Q4^O4S:lQ4tQ:YO4S:mQ1GQ1:p+022O2S:nQ4]Q1:Q4wQ6RQ:OO4O4Q1GQ1:p+024O2S:oQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q9_Q4^O4S:pQ1GQ1:Q2CQ19Q1lp,2stp+01ZO2O2O2Q:]O4Q:\Q4]Q1:Q50Q6UQ9|O4O4S:qO4O4p+01\Q2Qp+01[Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01ZO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q:SQ:TQ4]Q1:Q:UQ9HQ9{O4O4Q:VQ4]Q1:Q:XQ:LQ4]Q1:Q4pQ6[Q9yO4O4O4Q2SQ4]Q1:Q4]Q1:Q:ZQ:[Q4]Q1:Q4wQ7RQ:0O4O4Q:\Q:^O4O4p+01XQ:=p+01WQ2Sp,1mQ2TQ1VO1O7O3pB1000f0Q:_Q:eQ1IQ:bQ:dQ:IQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:UQ:LQ4^O4Q:gQ4aO4Q1GQ1:p+027O2S:rQ4]Q1:Q4]Q1:Q4^Q9xQ4^O4S:sQ6NQ:hO4O4Q1GQ1:p+029O2S:tQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q9zQ4^O4S:uQ:nQ:jO4Q:iQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01^O2O1O1O1O2Q:WO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q:QQ4^O4S:vQ4tQ:lO4Q1GQ1:p+026O2S:wQ4]Q1:Q4wQ6RQ:YO4O4Q1GQ1:p+028O2S:xQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q9~Q4^O4S:yQ1GQ1:Q2CQ19Q1lp,2stp+01^O2O2S:zO2Q:pO4Q:oQ4]Q1:Q50Q6UQ:]O4O4O4O4p+01`Q2Qp+01_Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01^O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q:fQ:gQ4]Q1:Q:hQ9HQ:UO4O4Q:iQ4]Q1:Q:kQ:VQ4]Q1:Q4pQ6[Q:MO4O4O4Q2SQ4]Q1:Q4]Q1:Q:mQ:nQ4]Q1:Q4wQ7RQ:OO4O4Q:oQ:qO4O4p+01\Q:=p+01[Q2Sp,1mQ2TQ1VO1O7O3pB1000f0Q:bQ:dQ:Ig02n0Q1Vp,1mQ1aQ:ap,2stO1p,2scQ4If2Q5<Q61Q5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ5WQ6vO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S:{Q61Q1IQ1JQ1Kp,2scO2S:|Q1Op,2scQ65f0O1O2O2pB012CQ35Q34Q37Q36g02oMS:}Q1IQ:|Q1Op,2scQ65Q:{O1S:~O2S;0O2Q1IQ:|Q1Op,2scQ1QQ7bO1S;1O2S;2O2g0308S;3Q:|Q;0Q:|Q;2g030aS;4Q:|Q:|Q33p-0Q:|O2O3g031GS;5Q1YQ1YQ1OQ1Yf0pB012FQ1OQ1YQ1Yg031lS;6Q1Of1f0O2O1pB012EpB012Fp,2scp,2scQ33Q1Yp,2scO2Q:~Q;1g032JS;7Q61Q1YQ1YQ1YQ65Q65Q1Yf0pB012FQ1Yf0pB012FQ61Q33Q1YQ65f0O1O2pB012FS;8Q:{Q;1Q33Q1YQ;1O2O<O<O6Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ1YQ1fQ3IO1Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3[Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3YQ8CQ3UQ1YQ;1O2O4Q3ZO7S;9O7S;:Q2RQ3PO1Q;:O8Q3]Q3^pB2125pB2126pB2127pB0128Q1YQ1IQ3_Q1Of0Q;1O2S;;O2Q1IQ3`Q1Of1Q;1O2O2pB1000pB1128f0p,2scp,2SCO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?O4pB212@pB212Ag032oS;<Q1:Q:ap,2stO1O2g033Op,4CE__p,2stO2O6Q33Q1:Q4IO2Q1BQ1:Q4IQ64Q1eO1S;=O3eO9Q1BQ1Cg0354S;>Q1Vp,1mQ4IQ5|O4S;?Q1DO3Q5<Q1:Q5OQ4oQ5PQ5@Q4SQ5@Q1KQ4UQ5@Q1KO2O3S;@O2S;AO2Q1:Q1BQ2>Q2@O1S;BQ1CQ;BQ;>Q1Vp,1mf0Q5|O4Q1GQ2@g0364S;Cp,1mf0g0378S;DQ5|Q68Q19Q2CQ19Q1lp,2stp+01_O2O2S;EO2O2S;FO3O2Q2RQ2@O1S;Gn0100000020100Q1GQ2@Q;Cp,1mQ4og0385S;HQ;EO1O3S;IO2S;JO3pB012DS;KQ5<Q1:Q2CQ19Q1\Q4nQ;AO2O2Q;KQ5<Q1YQ4nQ1YQ1BQ;BQ1CQ;BQ;>Q1Vp,1mQ7HQ5|O4Q1GQ2@Q;Cp,1mQ7HQ;FO3O2Q;Gn0100000020100Q;JO3pB012RQ5<Q5TQ;HQ:zO1S;LQ5TQ1BQ;BQ1CQ;BQ;>Q1Vp,1mQ4oQ5|O4Q1GQ2@Q;Cp,1mQ4of0O3O2Q;Gn0100000020100Q;JO3i2Y1lpB012YQ5<Q1CQ1DQ1CQ1BQ;BQ1CQ;Bf0Q;JQ;Gn0100000020100Q;JO3pB012DQ33Q;BQ1GQ2@Q;Cp,1mQ4oQ;LO3O2S;MO2Q;?f0O6Q;DQ5|Q68Q19Q:zO2O2S;Ng039FQ:zO1O6Q1\Q4nQ1KO2g02=HQ4nO1O6Q2CQ19Q1\Q68Q19Q4oO2Q;AO2O2Q6:Q4nQ;AO2O6Q5lQ19Q4oQ5]Q5@Q19Q;@O3O3S;OQ6<Q4oQ5@Q;@O3O6Q1BQ;Bg03:cQ1Vp,1mQ;OQ5|Q;NO5S;PQ;MO3eQ1BQ;BQ;PQ;MQ;BeO3Q6ZQ1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:pQ:nQ4^O4Q:xQ4aO4Q1GQ1:p+02<O2S;QQ4]Q1:Q4]Q1:Q4^Q:[Q4^O4S;RQ6NQ:yO4O4Q1GQ1:p+02>O2S;SQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q:\Q4^O4S;TQ:rQ:vO4Q1GQ1:p+02:O2S;UQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01cO2O1O1O1O2Q:lO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q:VQ4^O4S;VQ4tQ4]Q1:Q4^Q:LQ4^O4S;WO4Q1GQ1:p+02;O2S;XQ4]Q1:Q4wQ6RQ:sO4O4Q1GQ1:p+02=O2S;YQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q:TQ4^O4S;ZQ1GQ1:Q2CQ19Q1lp,2stp+01cO2O2O2Q:uO4Q:tQ4]Q1:Q50Q6UQ:jO4O4O4O4p+01eQ2Qp+01dQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01cO2S;[p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:]Q:[Q4^O4Q:oQ4aO4Q:xQ4]Q1:Q:yQ9HQ:pO4O4Q;UQ4]Q1:Q4]Q1:Q:vQ:gQ:lO4Q:wQ4]Q1:Q4pQ6[Q:YO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q;WQ4tQ:sO4Q:rQ4]Q1:Q4wQ7RQ:hO4O4Q:tQ4]Q1:Q4]Q1:Q:uQ1GQ1:Q;EO2Q:jO4Q:iQ4]Q1:Q50Q6UQ:WO4O4O4O4S;\p+01aQ:=p+01`Q2Sp,1mQ2TQ1VO1Q4SQ1?Q1QQ1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q1;Q12Q1;Q1^O1S;]O1O1O1O1S;^O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S;_Q4UQ1?Q;_O2O3S;`g03<CQ6bQ4SQ1=Q1QQ;]O1Q4UQ1=Q1QQ;^O1O2O3Q4SQ1=Q5?Q4UQ1=Q5?O2O3Q;@O4S;aQ1~Q2AQ;\p+01aQ2CQ19Q1QQ12Q12Q12Q2OO1O1O1O1O2S;bp+01`Q2SQ;IQ2TQ1VO1O7S;cQ33Q6?Q1GQ1@Q;`O2S;dO2Q1BQ6?Q6BQ1VQ:=O2Q;dO3dQ6CQ1BQ1CQ6DQ;`O1Q3rO3dQ33Q6HQ1GQ6GQ1[Q6FQ1YQ;aQ1~O4O2S;eO2Q1BQ6HQ6JQ;`O1Q;eO3dg03<oQ1VQ2TQ1VO1p,1mQ;OQ5|Q;FQ;IQ2@Q5:Q5SQ1[Q5RQ2@Q5DQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:WQ:TQ4^O4Q:iQ4aO4Q:tQ4]Q1:Q:uQ9HQ:jO4O4Q;XQ4]Q1:Q4]Q1:Q;WQ:oQ:sO4Q:rQ4]Q1:Q4pQ6[Q:hO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q;RQ4tQ:yO4Q:xQ4]Q1:Q4wQ7RQ:pO4O4Q;UQ4]Q1:Q4]Q1:Q:vQ1GQ1:Q2CQ19Q1lp,2stp+01`O2O2S;fO2Q:lO4Q:wQ4]Q1:Q50Q6UQ:YO4O4O4O4p+01bQ5lQ19Q:=Q5=O3p+01aQ2SO5f0O4O2pB012FQ5:Q2<Q;cO2S;gf0Q6{Q;gO1O;g03>Rp,4CE__p,4RN__p,2stp,1mp,2scQ1GQ1Ap+01_O2S;hp,2MRp,2SCO8Q2Xp,4CE__p,4RN__Q2Yp,2scQ;hp,2stO3Q;Cp,1mQ;=Q;Hg02D\S;ip,2stQ;hO2O1O3O4Q33Q2@Q;Cp,1mQ4oQ;HQ;fO1O3S;jO2Q1BQ2@Q;Cp,1mQ64Q4HO1S;kQ;HQ;ip,2stQ1GQ1Ap+01`O2O2O1O3Q;jO3Q3~Q2@Q;Cp,1mQ;kQ;HQ;ip,2stQ1GQ1Ap+01aO2O2O1S;lO3Q2@Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:sQ:iQ4^O4Q;XQ4aO4Q1GQ1:p+02?O2S;mQ4]Q1:Q;VQ6NQ;WO4O4Q1GQ1:p+02AO2S;nQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q:gQ4^O4S;oQ;UQ;ZO4Q;YQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01fO2O1O1O1O2Q:uO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q:oQ4^O4S;pQ4tQ;TO4Q;SQ4]Q1:Q4wQ6RQ:vO4O4Q1GQ1:p+02@O2S;qQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q:nQ4^O4S;rQ1GQ1:Q2CQ19Q1lp,2stp+01fO2O2O2Q;RO4Q;QQ4]Q1:Q50Q6UQ:yO4O4O4O4p+01hQ2Qp+01gQ2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01fO2S;sp,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q:hQ:VQ4^O4Q:rQ4aO4Q;XQ4]Q1:Q;WQ9HQ:sO4O4Q;YQ4]Q1:Q4]Q1:Q;ZQ:wQ:uO4Q:tQ4]Q1:Q4pQ6[Q:jO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q;TQ4tQ:vO4Q;UQ4]Q1:Q4wQ7RQ:lO4O4Q;QQ4]Q1:Q4]Q1:Q;RQ1GQ1:Q2CQ19Q1lp,2stp+01bO2O2O2Q:yO4Q:xQ4]Q1:Q50Q6UQ:pO4O4O4O4p+01dQ;bp+01cQ2Sf0Q2TQ1VO1O7O3pB012GQ33Q1YQ65Q;<Q2?Q;lO2O1S;tO2Q1BQ1YQ;tQ;tO3Q1BQ61Q;<Q2?Q;HQ;ip,2stQ1GQ1Ap+01bO2O2S;uO1O2S;vQ5|O3g03@;Q1YQ1Yp-0pB1000pB112Fg03@jS;wQ1YQ1Yp-0pB1000Q1BQ1YO1Q;wQ1Yp-0Q1BQ1YO1g03AQS;xO4S;yO4Q1BQ1YO1g03AjQ1YQ1BQ1YO1g03BSQ1YQ1BQ1YO1g03CEQ1YO1O3O3Q;wQ1YQ1Yp-0pB1000Q1BQ1YO1Q;wQ1Yp-0Q1BQ1YO1g03D6S;zO4S;{O4Q3Zg03DTS;|Q1YQ1Yp-0pB1000Q1BQ1YO1Q1BQ1YO1g03EGQ1YQ1BQ1YO1O2S;}Q;yQ;{Q;|Q1Yp-0Q1BQ1YO1Q1BQ1YO1Q;}Q;xQ;zg03F4O8O8Q65Q;<Q2?Q;HQ;ip,2stQ;[O2S;~O1O2S<0O1S<1Q:Eg03FeS<2Q61Q1YpB112CQ;wQ61Q1YQ1BQ61O1Q1BQ1YO1O4S<3g03GRQ61Q1YpB112CQ<3g03HHQ61Q1YQ1BQ1YO1g03I?Q1YO1O4O3S<4Q65Q<0Q5|f0O7Q<1Q<1g03InQ1YQ<1O2O=i2Z5lemmapB012Zg03JZS<5Q;uO1f0O2Q1BQ1YQ:EQ65Q;vO1O3Q1BQ61Q<0Q5|O3g03L2Q1YQ1BQ1YO1g03LeQ1YO1Q:EQ65Q;<Q2?Q;HQ;ip,2stQ1GQ1Ap+01dO2O2O1S<6O2S<7O1Q:EQ<2Q61Q1YpB112CQ<3Q<4Q65Q<7Q5|f0O7O7pB012ZQ<5Q;~O1f0O2Q1BQ1YQ:EQ:EO3S<8g03MUQ4Np,1mp,1mQ4HQ<6p+01^Q35Q34Q37Q36g03O0Q<8Q1BQ1YQ1cQ1cO3S<9Q;5Q1YQ1YQ1BQ1YO1Q1Yf0pB012FQ1BQ1YO1Q1YQ1YQ;6Q3lO1pB012EpB012FQ:EQ1Yf0pB012FQ1cO1S<:Q;7Q61Q1YQ1YQ1YQ65Q65Q1Yf0pB012FQ1Yf0pB012FQ;8Q5|Q1cQ:FO<S<;Q:EQ<:Q<;O<f2O4S<<Q<9Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3Hp-0Q1YQ1WQ3IQ8?Q8=Q88Q89Q1YQ8=Q8UO3Q8>O2O2Q1fQ3IO1O3S<=Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3[Q8[O7S<>Q2RQ3PO1Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3VQ3Wg03SQS<?Q1YQ<?Q1YQ3UQ1YQ4FO2Q3UQ1YQ1`O2O3Q8@Q1YQ3UQ1YQ1cO2S<@Q3YO3O3S<AO4Q3ZO7O8Q3]Q3^pB2125pB2126pB2127pB0128pB012Tp-0Q1YQ1IQ3_f1O2S<BQ1JQ1KQ1\Q4GQ1bQ1cf1O2O2S<CO2pB1000pB1128pB112Tf0Q;2p,2scp,2SCO3pB2129pB212:pB212;pB212<pB212=pB212>pB212?i2[4LEN0pB212[pB212@pB212AQ1JQ1KQ4HO2eQ3~Q1YQ:EQ1YQ1JQ1\Q4Hf0O2Q2mO2pB012RQ35Q34Q37Q36Q:}Q1JQ1\Q4HQ:EO2S<DQ2mO2S<EQ1JQ4MQ2mO2Q;5Q1YQ1YQ1JQ1Yf0pB012FQ1JQ1YQ1YQ;6Q1Jf1f0O2O1pB012EpB012FS<FQ<DQ4Mg03TWQ1YQ1YQ1YQ1YQ1YQ1YQ1\Q1Yf0pB012FQ1Yf0pB012FQ1Yf0pB012FQ1\Q1YQ1YQ33Q1Yg03U=Q1YQ1Yg03U`Q1\f1f0O2O4O2pB012BpB012CQ4HQ4HQ33Q1YQ4HO2Q:EQ1cQ<;OBS<GQ2mQ2mQ33Q1YQ2mO2O<Q<<Q<9Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3Hp-0Q1YQ<=Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ8[Q;9O7Q2RQ3PO1Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ<?Q1YQ<AQ<@O3S<HQ3WQ8FO4Q3ZO7O8Q3]Q3^pB2125pB2126pB2127pB0128pB012Tp-0Q1YQ1If1Q;;O2Q1JQ1\Q<CQ1cO2Q2mO2pB1000pB1128pB112Tf0Q:|p,2scp,2SCO3pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212[O4pB212@pB212AQ<EeQ:Ef0O6Q3~Q1YQ:EQ1Yg03VDS<IQ4NQ4Hf0O3pB012RQ35Q34Q37Q36Q:}Q1sQ1IQ1JQ4HQ4HO2S<JQ1JQ<DQ4MO2S<KO2S<LQ8\O2Q1sQ1IQ<JQ1JQ4MQ4MO2S<MO2S<NQ8\O2g03X7Q<LQ8\Q<NQ8\Q;3Q<JQ<KQ<JQ<MQ;4Q<JQ<JQ33p-0Q<JO2O3Q;5Q1YQ1YQ1JQ1Yf0pB012FQ1JQ<FQ<DQ4MQ<GQ4MQ4MQ33Q1YQ4MO2O<O6Q;6Q8\O1O6Q<<Q<9Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3Hp-0Q1YQ1fQ3IO1Q3JQ3IO1Q3KQ3LQ1YO1g03X_Q3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ<AQ3WQ<AO4Q3ZO7Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ<HQ3WQ<HO4Q3ZO7O7Q8[O7Q3]Q3^pB2125pB2126pB2127pB0128pB012Tp-0Q1YQ1sQ1IQ1JQ1\Q4GQ1bQ1cf0O2O2S<OQ<OO2Q1JQ1\Q<OQ1cO2S<PQ<PO2O2f1O2pB1128pB112Tf0Q8\p,2scO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212[O4pB212@pB212AQ<IQ4NQ4HQ:EO3S<QeQ<QeQ:Ef0O6O9Q1iQ4Np,1mQ;Cp,1mQ;kQ<6O3O3g03YCQ1Vp,1mp,1mQ;kQ;HQ;ip,2stQ1GQ1Ap+01eO2O2O1S<Rp+01^O6Q1jQ1Vp,1mQ;Cp,1mQ;kQ<RO3O3g03Z^Q1Vp,1mQ;kQ;HQ;ip,2stQ;sO2O1S<Sp+01af8O6Q1UQ1VQ;Cp,1mQ;kQ<SO3O2Q;Cp,1mQ;kQ;HQ;ip,2stQ1GQ1Ap+01gO2O2O1O3Q2@Q33Q2@f0O2Q1BQ2@f0Q;Cp,1mQ;kQ;HQ;ip,2stQ1GQ1Ap+01hO2O2O1O3O3g04SRp,2stp,2scQ1GQ1Ap+01iO2S<Tp+01ip+01fO5Q1HQ2Yp,2scQ<Tp,2stO3p+01iO2Q3{p,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01jO2p,2stO3S<Uf2p+01jf:f0O7Q3|Q1Vf2Q1lQ<Up+01jO2Q3}Q<UQ1MQ<Up+01jO2O2O4Q3~g04U@S<VQ1MQ2Yp,2scQ1GQ1Ap+01kO2S<Wp,2stO3S<Xp+01kO2Q<VQ3|Q1Vf4Q1lQ2Yp,2scQ1GQ1Ap+01lO2S<Yp,2stO3S<Zp+01lO2S<[Q1WQ40Q41Q2CQ19Q42Q<ZQ43f0O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<ZQ1Ff0O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<ZQ45f0O1O2O2O1Q1WQ40Q46Q2CQ19Q47f0O1O2O1Q1WQ40Q46Q2CQ19Q1Lf0O1O2O1Q1WQ40Q41Q2CQ19Q2kf0O1O2O1Q1fQ40O1O3O3O3O3O3O3O4pB012Bf0Q1Mp,2stp+01kO2S<\g04VXp,2stp,2scQ<Wp+01kO4O6Q3|Q1Vf3Q1lQ<Xp+01kO2Q1WQ40Q41Q2CQ19Q42Q<XQ43Q<\O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<XQ1FQ<\O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<XQ45Q<\O1O2O2O1Q1WQ40Q46Q2CQ19Q47Q<\O1O2O1Q1WQ40Q46Q2CQ19Q1LQ<\O1O2O1Q1WQ40Q41Q2CQ19Q2kQ<\O1O2O1Q1fQ40O1O3O3O3O3O3O3O4Q3~Q1YQ<[Q1YQ3|Q1Vf5f0Q1WQ40Q41Q2CQ19Q42Q2Yp,2scQ1GQ1Ap+01mO2p,2stO3S<]Q43Q1Mp,2stp+01mO2S<^O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<]Q1FQ<^O1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<]Q45Q<^O1O2O2O1Q1WQ40Q46Q2CQ19Q47Q<^O1O2O1Q1WQ40Q46Q2CQ19Q1LQ<^O1O2S<_O1S<`Q1WQ40Q41Q2CQ19Q2kQ<^O1O2O1Q1fQ40O1O3O3O3O3O3O3S<aO4pB012Rf0Q1lp,2stp+01lO2S<bg04X@p,2stp,2scQ<Yp+01lO4O6Q3|Q1Vf4Q<bQ1WQ40Q41Q2CQ19Q42Q<ZQ43Q1Mp,2stp+01lO2S<cO1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<ZQ1FQ<cO1O2O2O1Q1WQ40Q41Q2CQ19Q42Q<ZQ45Q<cO1O2O2O1Q1WQ40Q46Q2CQ19Q47Q<cO1O2O1Q1WQ40Q46Q2CQ19Q1LQ<cO1O2O1Q1WQ40Q41Q2CQ19Q2kQ<cO1O2O1Q1fQ40O1O3O3O3O3O3O3O4Q5<Q1:Q5OQ2CQ19Q1lp,2stp+01mO2S<dO2S<eQ5QO2Q1:Q1BQ57Q2>Q5TQ57Q5VQ1Vf6f0Q5[O4Q1GQ1:Q5aO2S<fQ2Sn10112F00021112H00Q1GQ1:Q4[Q2CQ19Q1LQ1Mp,2stp+01nO2O1S<gO2O1S<hO2S<iO3pB012DS<jQ5<Q1:Q2CQ19Q1\Q<dQ5QO2O2Q<jQ5<Q5tQ1GQ5TQ5uQ<`O1O2Q5tQ1BQ57Q2>Q5TQ57f0Q<fQ2Sn10112F00021112H00Q<iO3pB012GQ5<Q1:Q4[Q<_O1S<kQ1:Q1BQ57Q6YQ<iO3pB012DQ33Q57Q1GQ1:Q<kO2S<lO2Q5]Q1?Q19Q5^Q19Q5_Q1?Q5`Q5wQ<_O1O1O4O3Q5xQ<_O1O6Q5VQ1Vf5Q2CQ19Q1\Q<dQ5AO2O2S<mQ5[O4Q5yQ1Vf5Q<dQ<aQ5}Q<`Q5[Q<mf0Q33Q2>Q40O1Q1GQ40Q<`O2S<nO2Q1BQ2>Q40O1Q60Q<aQ5}O2Q<nO3eQ62Q1BQ61Q5[Q63Q<`O1O3eQ33Q1:Q64Q1\Q<dQ66O2O1S<oO2Q1BQ1:Q<mQ<oO3eO<O6Q2CQ19Q1\Q68Q19Q<eO2Q5QO2O2Q6:Q<dQ5QO2O6Q5lQ19Q<eQ6;O3S<pQ6<Q<eQ5@Q5BO3O6Q1BQ57g02F5Q1Vf5Q<pQ5[Q5TQ5apB012HS<qO5S<rQ<lO3eQ1BQ57Q<rQ<lQ57eO3Q6ZQ1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q:iQ4^O4S<sQ;nQ4^O4Q1GQ1:p+02GO2S<tQ4aO4Q1GQ1:p+02KO2S<uQ4]Q1:Q4]Q1:Q4^Q;YQ4^O4S<vQ6NQ4]Q1:Q4^Q:tQ4^O4S<wO4O4Q1GQ1:p+02MO2S<xQ4]Q1:Q4]Q1:Q4]Q1:Q4^Q;mQ4^O4S<yQ1GQ1:p+02FO2S<zQ4]Q1:Q4^Q;XQ4^O4S<{O4Q1GQ1:p+02IO2S<|Q4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+022O2O1O1O1O2Q4]Q1:Q4^Q:rQ4^O4S<}O4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q;qQ4^O4S<~Q4tQ4]Q1:Q4^Q;QQ4^O4S=0O4Q1GQ1:p+02JO2S=1Q4]Q1:Q4wQ6RQ4]Q1:Q4^Q:xQ4^O4S=2O4O4Q1GQ1:p+02LO2S=3Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q;SQ4^O4S=4Q1GQ1:Q2CQ19Q1lp,2stp+022O2O2O2Q4]Q1:Q4^Q;UQ4^O4S=5O4Q1GQ1:p+02HO2S=6Q4]Q1:Q50Q6UQ4]Q1:Q4^Q:wQ4^O4S=7O4O4O4O4p+024Q2Qp+023Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+022O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S=8Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q;VQ;YQ4^O4Q1GQ1:p+02CO2S=9Q4aO4Q<tQ4]Q1:Q<wQ9HQ<sO4O4S=:Q<|Q4]Q1:Q4]Q1:Q<{Q1GQ1:p+02BO2S=;Q<}O4S=<Q1GQ1:p+02EO2S==Q4]Q1:Q4pQ6[Q;oO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q=0Q4tQ=2O4Q<zQ4]Q1:Q4wQ7RQ;pO4O4Q=6Q4]Q1:Q4]Q1:Q=5Q1GQ1:Q2CQ19Q1lp,2stp+01nO2O2S=>O2Q=7O4Q1GQ1:p+02DO2S=?Q4]Q1:Q50Q6UQ;rO4O4O4S=@O4p+020Q;bp+01oQ2Sf6Q2TQ1VO1Q6>Q5CQ1~Q2AQ4]Q1:Q4]Q1:Q=:Q<|Q4]Q1:Q=<Q==Q4]Q1:Q4pQ<iQ;oO4O4O4Q2SQ=@O4p+020Q2Qp+01oQ2Sf6Q2TQ1VO1O7S=AQ6AQ1BQ6?Q6BQ1VQ;bO2Q6@O3dQ6EQ6KQ6oQ1VQ2TQ1VO1f6Q5lQ19Q=>Q6;O3Q5[Q<qQ<hQ1:Q5:Q5SQ1[Q5RQ2@Q5DQ4RQ1=Q1:Q4Zf0Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q;rQ;SQ4^O4Q=?Q4aO4Q=6Q4]Q1:Q=5Q9HQ=7O4O4S=BQ=1Q4]Q1:Q4]Q1:Q=0Q=9Q=2O4S=CQ<zQ4]Q1:Q4pQ6[Q;pO4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q<vQ4tQ<wO4Q<tQ4]Q1:Q4wQ7RQ<sO4O4Q<|Q4]Q1:Q4]Q1:Q<{Q1GQ1:Q2CQ19Q1lp,2stp+01oO2O2O2Q<}O4Q==Q4]Q1:Q50Q6UQ;oO4O4O4S=DO4O5p+021Q5lQ19Q;bQ5=O3p+020Q2SO5f7O4O2pB012FQ5:Q2<Q=AO2S=Ef0Q6{Q=EO1O;Q5<Q1:Q2EQ2FQ<gO1O1S=FQ1:Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q=7Q=;Q4^O4Q=6Q4aO4Q=3Q4]Q1:Q=4Q6NQ=5O4O4Q1GQ1:p+02NO2Q4]Q1:Q4]Q1:Q<~Q<tQ=0O4Q=1Q4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+023O2O1O1O1O2Q=2O4O4O4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4^Q;nQ4^O4Q4tQ<vO4Q<uQ4]Q1:Q4wQ6RQ<wO4O4Q<xQ4]Q1:Q4]Q1:Q<yQ1GQ1:Q2CQ19Q1lp,2stp+023O2O2O2Q<{O4Q<|Q4]Q1:Q50Q6UQ<}O4O4O4O4p+025Q2Qp+024Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+023O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ4]Q1:Q4]Q1:Q=BQ=1Q4]Q1:Q=CQ<zQ4]Q1:Q4pQ6YQ;pO4O4O4Q2SQ=DO4p+021Q2Qp+020Q2Sf7Q2TQ1VO1O7O3pB012Dg02?oQ1VQ=8Q2AQ4]Q1:Q4]Q1:Q=:Q<|Q4]Q1:Q=<Q==Q4]Q1:Q4pQ1GQ1:Q=FO2Q;oO4O4O4Q2SQ=@O4p+020Q2Qp+01oQ2Sf6Q2TQ1VO1O7S=Gg03\9S=HQ1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q;pQ;qQ4^O4Q<zQ4aO4S=IQ=1Q4]Q1:Q=0Q9HQ=2O4O4Q=3Q4]Q1:Q4]Q1:Q=4Q==Q=5O4Q=6Q4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+021O2O1O1O1O2Q=7O4O4S=JO4Q2SQ4]Q1:Q4]Q1:Q4]Q1:Q<yQ4tQ<{O4S=KQ<|Q4]Q1:Q4wQ7RQ<}O4O4Q<uQ4]Q1:Q4]Q1:Q<vQ1GQ1:Q2CQ19Q1lp,2stp+021O2O2O2Q<wO4Q<tQ4]Q1:Q50Q6UQ<sO4O4S=LO4O4p+023Q2Qp+022Q2Sf9Q2TQ1VO1O7Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q=IQ=1Q4]Q1:Q=0Q6NQ=2O4O4Q=3Q=JO4Q2SQ4]Q1:Q4]Q1:Q=KQ<|Q4]Q1:Q4wQ6RQ<}O4O4Q<uQ=LO4O4p+023Q2Qp+022Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+021O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122Q9GQ=HQ1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<Q2AQ4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q4]Q1:Q;oQ;mQ4^O4Q==Q4aO4Q<|Q4]Q1:Q<{Q9HQ<}O4O4Q<uQ4]Q1:Q4]Q1:Q<vQ=?Q<wO4Q<tQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+020O2O1O1O1O2Q<sO4O4O4S=MQ2SQ4]Q1:Q4]Q1:Q4]Q1:Q=4Q4tQ=5O4S=NQ=6Q4]Q1:Q4wQ7RQ=7O4O4Q=1Q4]Q1:Q4]Q1:Q=0Q1GQ1:Q2CQ19Q1lp,2stp+020O2O2O2Q=2O4Q<zQ4]Q1:Q50Q6UQ;pO4O4S=OO4O4p+022Q2Qp+021Q2Sf8Q2TQ1VO1O7Q2AQ4]Q1:Q=MQ2SQ4]Q1:Q4]Q1:Q=NQ=6Q4]Q1:Q4wQ6RQ=7O4O4Q=1Q=OO4O4p+022Q2Qp+021Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+020O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121Q7QQ=HQ2@Q2@Q1IQ1BQ2<Q2AQ4]Q1:Q4]Q1:Q=BQ=1Q4]Q1:Q=CQ<zQ4]Q1:Q4pQ1GQ1:Q2EQ2FQ1LQ1Mp,2stp+01oO2O1O1O1O2Q;pO4O4O4Q2SQ=DO4S=Pp+021Q2Qp+020Q2Sf7Q2TQ1VO1O7Q2AQ=Pp+021Q2Qp+020Q2Sf0Q2TQ1VO1O7O3Q1IQ6WQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01oO2p,2stO3f0O4O2O2O2O2pB0120f6Q56Q1BQ2<Q=GQ=GO3Q1IQ1iQ6Vp,1mf6O3S=QQ1IQ1jQ1Vp,1mf6O3S=RQ1IQ1UQ1Vf6O2S=SQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Ap+01nO2p,2stO3f6O4S=TO2S=UO2S=VO2Q33Q2<Q=GO2Q56Q=QQ=Vf9Q56Q=RQ=Uf8Q56Q=SQ=Tf7f>O4O4O4O4O4O4O4O4Q4[Q2EQ<gO1O1g02AFS=Wp,4CE__Q<gQ35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ1YQ1fQ3IO1Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ3RQ3NQ1YO1Q3OQ3PQ3PQ3QQ3[Q3SQ3NQ1YO1Q3OQ3PQ3PQ3QQ3TQ1YQ3YQ8CQ8DQ1YQ8EQ1?O3O4Q3ZO7O7Q2RQ3PO1Q9oO8Q3]Q3^pB2125pB2126pB2127pB0128S=XQ1YQ1IQ3_Q1Of0Q1TO2O2Q9qpB1000pB1128S=Yf0Q1LQ1Mp,2stp+027O2O1p+023O2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO3O6OBi2\3sfEpB212\i2]2CHpB212]pB212]pB212]i2^4MSn2pB212^i2_3Em'pB212_i2`2m0pB212`i2a2MIpB212ai2b2WMpB212bi2c2MUpB212ci2d3LENpB212dpB212dpB212dQ;Cp,1mQ4oQ;HQ2CQ19Q1lp,2stp+01aO2O2O1O3f0O6pB212Vi2e3MR2pB212eOBpB212\i2f3SOKpB212fi2g3_H2pB012gi2h3_H1pB012hi2i4ACTSpB012if1f0O2n2011000010121000000pB012Vi2j3_H0pB012jf1f0O2n2011000010121000000pB012Vf1f0O2n2001000010121000000pB012Vi2k2_HpB012kf1f0O2n2001000010121000000pB212VOBpB212WpB212WpB212WpB212VpB212WpB012Wn0112D01020101f0O1pB212WpB212DOBQ96g04E7p,4CE__Q91O2O6OBpB212\Q90g04F_p,4CE__p,2mrp,2MWO3O6Q2CQ19Q8]Q1?Q8^Q1RQ90O2O2O2g04HHp,4CE__Q2kp,2mrO1Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3Hp-0Q1YQ1fQ3IO1Q3JQ3IO1Q3KQ3LQ1YO1Q3MQ3NQ1YO1Q3OQ3PQ3PQ3QQ<>Q2RQ3PO1Q3[O8Q3]Q3^pB2125pB2126pB2127pB0128pB012Tp-0Q1YQ<BQ3`pB1000pB1128pB112Tf0Q2nQ2kp,2mrO1faO3pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO3O6Q6}g04ImS=ZQ2kp,2mrO1Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ9pQ9rf0Q2kp,2mrO1faO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO2O6OBpB212\pB212SpB212VpB212SpB212SpB212VpB012Sn0112D01020101f0O1pB212SpB212DOBOBpB212\Q6|Q2kp,2mrO1Q1SO2g04KJp,4CE__p,2mrp,2MWO3O6Q6}Q=ZQ2kp,2mrO1Q35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ9pQ9rf0Q2kp,2mrO1fWO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO2O6OBpB212\OBQ4[Q2Ep,1fO1O1Q=Wp,4CE__p,1fQ35Q34Q37Q36Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ=XQ=Yf0p,1fp,3FRRO2pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212AO3O6O6i2l2RMpB212li2m2RFpB212mpB212]pB212]Q2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2AQ2Bp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01MQ2Dp+01LQ5zf2f1Q2EQ2FQ1LQ1Mp,2stfwO2O1O1O1Q2Gp+01Gp+01Fp+01Ep+01Dp+01CQ2HQ2IQ2KQ2Lp+01Bp+01Ap+01@f~f}f|f{fzOOfyQ2QfxQ2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1AfwO2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ2Bp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01IQ2Dp+01HQ2Zp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~Q2HQ2IQ2KQ2Lf}f|f{fzfyfxfwfvOOfuQ2]ftQ2Sp,1mQ2TQ1VO1O7O3ei2n4FBNZpB212npB212VpB212npB212Vi2o3FEQpB212opB212VpB012npB012of1f0O2n2001000010121000000i2p3FSKpB212pi2q3MURpB212qi2r2MLpB012ri2s3SCRpB012sf1f0O2n2001000010121000000pB012Vi2t2FBpB012tf1f0O2n2001000010121000000pB012Vi2u2LIpB012uf1f0O2n2011000010121000000pB212Vi2v3MWRpB212vpB012jpB012kf1f0O2n2001000010121000000pB012Vi2w2NIpB012wf1f0O2n2111000010121000000pB012Vi2x2NCpB012xf1f0O2n2011000010121000000pB012Vi2y4NpospB012yf1f0O2n2011000010121000000pB212VpB012jpB012kf1f0O2n2001000010121000000pB012Vi2z2GIpB012zf1f0O2n2111000010121000000pB012Vi2{2GCpB012{f1f0O2n2011000010121000000pB012Vi2|4GpospB012|f1f0O2n2011000010121000000pB212VpB212bpB212cQ2;Q1VQ2<Q2=Q1:Q1:Q2=Q1:Q1:Q2=Q2@Q2@Q1IQ1BQ2<f3Q2Ag04M6S=[p,2scfTfSfRfQfPfOfNfMQ2CQ19Q1lp,2stf9O2O2f2f1Q2EQ2FQ1LQ1Mp,2stf9O2O1O1O1Q2GfHfGfFfEfDfCfBfAf@f?f>f=f<OKf;Q2Qf:Q2Sf0Q2TQ1VO1O7O3Q1IQ2UQ1IQ2VQ1IQ2WQ2Xp,4CE__p,4RN__Q2Yp,2scQ1GQ1Af9O2p,2stO3f0O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q2AQ=[p,2scfPfOfNfMfLfKfJfIQ2ZfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8OKf7Q2]f6Q2Sp,1mQ2TQ1VO1O7O3epB012ai2}3FNRpB012}i2~3MSnpB012~i302GNpB0130pB012pi312mnpB0131i322fcpB0132i331FpB0133i342t6pB0134i352t5pB0135i362t4pB0136i372t3pB0137i383s11pB0138i393s10pB0139i3:2s9pB013:i3;2s8pB013;i3<2s3pB013<i3=2s2pB013=i3>2a7pB013>i3?2a6pB013?i3@2a5pB013@i3A2a4pB013Ai3B2a3pB013Bi3C2a2pB013Ci3D2a1pB013Di3E2s1pB013Ei3F2t2pB013Fi3G2t1pB013Gi3H2t0pB013Hi3I2tppB013Ii3J2gppB013Ji3K2sppB013Ki3L2rapB013Li3M<CEIL_RANGE__pB213Mo").
Qed.
End M.
End WithCeiling0.
