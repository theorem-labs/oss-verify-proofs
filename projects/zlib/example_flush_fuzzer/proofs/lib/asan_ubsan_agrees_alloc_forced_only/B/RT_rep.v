(* reloc-zl14c 07dc6b665d79c73123a51c1d62b25a33 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (compress) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require NodesA_madv.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state TopA_iodefs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_rep_r2 () := "C46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3sndK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem5State8m_kernelC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep8iv_apartC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem3RunAsegments_reservedC47Corelib4Init9Datatypes3appC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init9Datatypes3fstK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic2ex00C4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesC4ELinuxProcessSemantics?LinuxProcessSem5State8vdso_topC56Stdlib6ZArith6BinInt1Z3subC4ELinuxProcessSemantics?LinuxProcessSem5StateApage_round_down_ZC56Stdlib6ZArith6BinInt1Z3minK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem5State=vdso_reservedC46Stdlib5Lists4List4inclC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem5State;KernelBuild00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AK47Corelib4Init9Datatypes3nat01C4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC46Stdlib5Lists4List9incl_reflC46Stdlib5Lists4List9incl_applC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5batchK99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface6rt_sig01C46Stdlib5Lists4List6filterK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state4vposC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List9filter_InI46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List7existsbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS>BackingAlgebra7coveredC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z6ltb_geC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3lebC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A6Shadow4shadC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5rt_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state3layc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep:consts_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep8prim_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep9cache_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep9chunk_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7sec_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep8quar_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state3depc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7dep_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep6fs_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep6ia_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep:shadow_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state9rtA_allowc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7vis_repC47Corelib4Init5Logic5proj1I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep5ART_AI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state4rtsA00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state6creditC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state8chargeΣC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state<rt_wf_chargeC56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state6reg_wfc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7shw_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B;R_prim_defs2rbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B;R_prim_defs2faC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state7r_muserC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state<reg_wf_muserc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep<shad_le_monoc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7stk_subI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5regst00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state7USERWIN".
Ltac2 kr_t_RT_rep () := "C46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5batchK99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface6rt_sig01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C46Stdlib5Lists4List6filterI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state4vposC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02C47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2K47Corelib7Numbers7BinNums1Z01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallI47Corelib4Init5Logic3and00C46Stdlib5Lists4List9filter_InI46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List7existsbI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS>BackingAlgebra7coveredC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3powC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A6Shadow4shadC47Corelib4Init5Logic3notK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5rt_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state3layc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep:consts_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep8prim_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep9cache_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep9chunk_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7sec_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep8quar_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state3depc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7dep_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep6fs_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep6ia_repc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep:shadow_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state9rtA_allowc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7vis_repC47Corelib4Init5Logic5proj1I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep5ART_AI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state4rtsA00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state6creditC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state8chargeΣC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state<rt_wf_chargeC56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state6reg_wfc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7shw_repC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B;R_prim_defs2rbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B;R_prim_defs2faC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state7r_muserC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state<reg_wf_muserc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep<shad_le_monoc99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_rep7stk_subI99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5regst00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state7USERWIN".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cpw (c i : Z) : word := Z_to_bv 64 ((i * ClassSize c) / 16).

Definition icells_rep (L : layoutA) (m : mem) : Prop :=
  rw_cells bsegs m (l_T L + 0xc60) [C1 (Z_to_bv 8 0)]
  /\ ro_cells bsegs m 0x15925d [C1 (Z_to_bv 8 0)] /\ ro_cells bsegs m 0x159264 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xbe5e8 [C8 (Z_to_bv 64 0xc4e38)] /\ ro_cells bsegs m 0xbe618 [C8 (Z_to_bv 64 0xc0450)]
  /\ ro_cells bsegs m 0xc0450 [C8 (Z_to_bv 64 0xb7708)] /\ ro_cells bsegs m 0xc4e55 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xc833c [C4 (Z_to_bv 64 30)] /\ ro_cells bsegs m 0x15918a [C1 (Z_to_bv 8 1)]

  /\ ro_cells bsegs m 0xbf268 [C8 (Z_to_bv 64 0xbe320)] /\ ro_cells bsegs m 0xbf280 [C8 (Z_to_bv 64 0x61a658)]

  /\ ro_cells bsegs m 0xbf158 [C8 (Z_to_bv 64 0xc8319)] /\ ro_cells bsegs m 0xc8319 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xc0458 [C8 (Z_to_bv 64 0xb7b0c)] /\ ro_cells bsegs m 0xc0318 [C8 (Z_to_bv 64 0xb760c)]
  /\ ro_cells bsegs m 0xc0400 [C8 (Z_to_bv 64 0xb7f94)] /\ ro_cells bsegs m 0xc02f8 [C8 (Z_to_bv 64 0xb7d58)]
  /\ ro_cells bsegs m 0x159263 [C1 (Z_to_bv 8 1)]

  /\ rw_cells bsegs m 0xc4df8 [C8 (Z_to_bv 64 (2 ^ 40))] /\ rw_cells bsegs m 0xc4e00 [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells bsegs m 0x1498a2 [C1 (Z_to_bv 8 0)] /\ rw_cells bsegs m 0x15918a [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xbe5e8 [C8 (Z_to_bv 64 0xc4e38)] /\ rw_cells bsegs m (0xc4e38 + 44) [C4 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m (0xc4e38 + 52) [C4 (Z_to_bv 64 190)] /\ rw_cells bsegs m (0xc4e38 + 85) [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (0x5fa618 + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xbf248 [C8 (Z_to_bv 64 16)]
  /\ rw_cells bsegs m 0x159100 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xc6e9c [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (l_TCX L + 8) [C4 (Z_to_bv 64 0)]
  /\ stk bsegs m (l_T L + 2768) (l_T L + 3168)

  /\ rw_cells bsegs m (l_T L) [C8 (Z_to_bv 64 (l_TCX L))]

  /\ rw_cells bsegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)]
  /\ rw_cells bsegs m (g_asan_flags + 48) [C4 (Z_to_bv 64 0)]

  /\ rw_cells bsegs m 0xbe630 [C8 (Z_to_bv 64 1)] /\ rw_cells bsegs m 0x159243 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0x15925c [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m 0xbf280 [C8 (Z_to_bv 64 0x61a658)]
  /\ rw_cells bsegs m 0x61a8d8 [C8 (Z_to_bv 64 4096)]

  /\ Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro.

Definition consts_rep (L : layoutA) (m : mem) : Prop :=
  inst_cells (l_SB L) m /\ mm_gcells m /\ thread_cells (l_TCX L) (l_T L) m /\ m2s_cells m /\ ps_cells m
  /\ stack_cells (l_T L) (l_top L) (l_top L - 0x800000) m /\ client_consts m /\ icells_rep L m.

Definition shw_rep (SB c : Z) (m : mem) : Prop :=
  stk bsegs m (shad (rb SB c)) (shad (rb SB c + USERWIN)) /\ stk bsegs m (shad (fa SB c)) (shad (rb SB c + 2 ^ 32)).

Definition reg_rep (SB c : Z) (r : regst) (m : mem) : Prop :=
  let R := rinfo (RIS_of SB) c in
  let auser := ClassSize c * Z.of_nat (length (r_st r)) in
  ri_lock m R 0 /\ ri_core m R (Z.of_nat (length (r_fl r))) (r_mfa r) auser (r_muser r)
  /\ (exists rand exh pad nal nfr r0 r1 r2 r3, ri_tail m R rand exh pad nal nfr r0 r1 r2 r3)
  /\ (exists ws, fl_arr m SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r))
  /\ stk bsegs m (rb SB c + auser) (rb SB c + r_muser r)
  /\ bytes_at bsegs m (shad (rb SB c + auser)) (farun ((r_muser r - auser) / 8))
  /\ shw_rep SB c m.
Definition prim_rep (Σ : rtsA) (m : mem) : Prop := forall c, 1 <= c <= 31 -> reg_rep (l_SB (lay Σ)) c (pr Σ c) m.

Definition pclass_rep (T c : Z) (init : bool) (l : list Z) (m : mem) : Prop :=
  pc_cells m (pc_addr T c) (Z.of_nat (length l)) (if init then MaxCount c else 0) (if init then ClassSize c else 0)
  /\ exists chs, u32arr bsegs m (pc_addr T c + 16) chs /\ length chs = 16%nat /\ firstn (length l) chs = map (cpw c) l.
Definition cache_rep (Σ : rtsA) (m : mem) : Prop :=
  forall c, 1 <= c <= 31 -> pclass_rep (l_T (lay Σ)) c (ca_init Σ) (ca Σ c) m.

Definition pchunk (SB c : Z) (i : nat) (st : ckst) (m : mem) : Prop :=
  let AB := p_abeg SB c i in let S := ClassSize c in
  match st with
  | CkIdle => stk bsegs m AB (AB + S) /\ pshadow_idle m AB S
  | CkBatch => pshadow_idle m AB S
  | CkAlloc n => wr_at bsegs m AB S /\ ahdr m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                 /\ pshadow_alloc m AB S n
  | CkQuar n => wr_at bsegs m AB S /\ qhdr3 m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                /\ pshadow_quar m AB S n
  end.

Definition schunk (k : nat) (s : secst) (m : mem) : Prop :=
  let mb := s_mb s in let msz := smsz (s_n s) in let AB := mb + 4096 in let M := AB + 2032 in let n := s_n s in
  shdr m mb msz (needed n + rz_size n) (Z.of_nat k) /\ wr_at bsegs m mb msz /\ lch m AB M
  /\ (if s_quar s then qhdr3 m M n else ahdr m M n)
  /\ stk bsegs m (shad mb) (shad (mb + msz))
  /\ bytes_at bsegs m (shad mb) (farun ((4096 + 2048) / 8))
  /\ bytes_at bsegs m (shad (AB + 2048)) (if s_quar s then fdrun (ru8 n / 8) else ushadow n)
  /\ bytes_at bsegs m (shad (AB + 2048 + ru8 n)) (farun ((msz - 4096 - 2048 - ru8 n) / 8)).
Definition chunk_rep (Σ : rtsA) (m : mem) : Prop :=
  (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk (l_SB (lay Σ)) c i st m)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk k s m).

Definition sec_rep (Σ : rtsA) (m : mem) : Prop :=
  sec_core m (l_PAB (lay Σ)) (sec_nres Σ) (Z.of_nat (length (sec Σ))) /\ sec_pad m
  /\ (exists ws, u64arr bsegs m (l_PAB (lay Σ)) ws /\ Z.of_nat (length ws) = sec_nres Σ
                 /\ firstn (length (sec Σ)) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ))
  /\ sec_page m /\ sec_range m (l_PAB (lay Σ)) /\ sec_junk m /\ name_cells m     .

Definition quar_rep (Σ : rtsA) (m : mem) : Prop :=
  qcache_rep m (qcacheT (l_T (lay Σ))) (ql Σ) /\ qcache_rep m i_q_global (qg Σ)
  /\ rw_cells bsegs m i_q_cmutex [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)].

Definition dep_rep (L : layoutA) (d : depot) (m : mem) : Prop := depot_rep d (DEP_BK (hash_of (d_hs d) 1)) (l_DNB L) (l_SSB L) m.

Definition fs_cls_rep (FSB c : Z) (f : fsst) (m : mem) : Prop :=
  fs_hint FSB c m (fss_hint f) /\ fs_flags FSB c m (fss_flags f) /\ fs_free_frames FSB c m (fss_flags f).

Definition fs_busy (L : layoutA) (frs : list (Z * nat)) (m : mem) : Prop :=
  Forall (fun fk => exists p, fst fk = frame_addr (l_FSB L) (Z.of_nat (snd fk)) p
            /\ wr_at bsegs m (fst fk) (fs_size (snd fk)) /\ wr_at bsegs m (shad (fst fk)) (fs_size (snd fk) / 8)
            /\ rw_cells bsegs m (fst fk + fs_size (snd fk) - 8) [C8 (Z_to_bv 64 (fl_base (l_FSB L) (Z.of_nat (snd fk)) + p))]) frs.
Definition fs_rep (Σ : rtsA) (m : mem) : Prop :=
  let L := lay Σ in let FSB := l_FSB L in
  fs_const FSB m /\ fs_cls_rep FSB 0 (fs0 Σ) m /\ fs_cls_rep FSB 2 (fs2 Σ) m /\ fs_cls_rep FSB 1 (fs4 Σ) m
  /\ rw_cells bsegs m tpA [C8 (Z_to_bv 64 FSB)]
  /\ (exists dtvbeg, 0 < dtvbeg < 2 ^ 64 /\ tga_cells (l_DTV L) dtvbeg m)
  /\ (exists tb te, ttls_cells (l_T L) m tb te)
  /\ fs_busy L (frames Σ) m.

Definition ia_rep (Σ : rtsA) (m : mem) : Prop := exists b, ia_state b m.

Definition CS_W : list (Z * Z) :=
  [(0xbe260, 0xbe300); (0xbe320, 0xbe370); (0xbe3a0, 0xbe3c0); (0xbe3e0, 0xbe400); (0xbe420, 0xbe440); (0xc2b68, 0xc3fd8); (0x5e9c90, 0x5f9c90); (0x5f9c90, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8); (0x5f9d00, 0x5fa5c0); (0x5fa5c8, 0x5fa610); (0x5fa630, 0x5fa638); (0x5fa648, 0x61a8d8); (0x61a8e0, 0x61b9c0); (0x61b9c8, 0x61bef8)].

Definition CS_ACC : list (Z * Z) :=
  [(0xbe260, 0xbe300); (0xbe320, 0xbe370); (0xbe3a0, 0xbe3c0); (0xbe3e0, 0xbe400); (0xbe420, 0xbe440); (0xc2b68, 0xc2ea0); (0xc3f60, 0xc3fd8); (0x5e9c90, 0x5f9c90); (0x5f9c90, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8); (0x5f9d00, 0x5fa5c0); (0x5fa5c8, 0x5fa610); (0x5fa630, 0x5fa638); (0x5fa648, 0x61a8d8); (0x61a8e0, 0x61b9c0); (0x61b9c8, 0x61bef8);

   (0x20f60, 0x20f64); (0x20f80, 0x20f8e); (0x20fa0, 0x20fac); (0x20fc0, 0x20fd0); (0x20fe0, 0x20ff0); (0x21000, 0x2100b); (0x21020, 0x2102c); (0x21040, 0x21048); (0x21060, 0x2106c); (0x21080, 0x210b2); (0x210e0, 0x210eb); (0x21180, 0x21190); (0x211a0, 0x211ab); (0x211c0, 0x211c1); (0x211e0, 0x211eb); (0x21200, 0x2120d); (0x21220, 0x2122b); (0x21240, 0x21254); (0x21280, 0x2128d); (0x212a0, 0x212b5); (0x21320, 0x21720); (0x21820, 0x22820); (0x22c60, 0x22e60); (0x22ee0, 0x22fe0); (0x23020, 0x234a0); (0x235c0, 0x23638); (0x23660, 0x236d4); (0x23700, 0x23778); (0x237a0, 0x237ec); (0x23820, 0x23833); (0x23860, 0x238d4); (0x23900, 0x23978); (0x23a60, 0x23a86); (0x23ac0, 0x23ad7); (0x23b00, 0x23b1b); (0x23b40, 0x23b54); (0x23b80, 0x23b99); (0x23bc0, 0x23bd4); (0x23c00, 0x23c13); (0x23c40, 0x23c5d); (0x23c80, 0x23ca4); (0x23ce0, 0x23cf9); (0x23d20, 0x23d3a); (0x23d60, 0x23d85); (0x23dc0, 0x23ddc); (0x23e00, 0x23e16); (0x23e40, 0x23e5c); (0x23e80, 0x23e96); (0x23ec0, 0x23ede); (0x23f00, 0x23f15); (0x23f40, 0x23f57); (0x23fc0, 0x23ffe); (0x24020, 0x2405e); (0x24080, 0x240c0); (0x240e0, 0x24120); (0x24140, 0x24940); (0x24b40, 0x24bc0); (0x24c20, 0x24c3e); (0x24c60, 0x24c76); (0x24ca0, 0x24cbc);

   (0x10b6c, 0x10b76); (0x1483e, 0x14842); (0x158c2, 0x158d3); (0x158c0, 0x15940); (0x19788, 0x197a9); (0x1d837, 0x1d84c); (0x1d84c, 0x1d863); (0x1f9c0, 0x1fa40); (0x2079f, 0x207a6); (0x261c8, 0x261d8); (0x5e9c80, 0x5e9c90); (0xbe4e8, 0xbe4f0)].

Definition static_acc (m : mem) : Prop := Forall (fun r => acc bsegs m (fst r) (snd r - fst r)) CS_ACC.

Definition shadow_rep (L : layoutA) (m : mem) : Prop :=
  bytes_at bsegs m (shad (l_ACEIL L)) (zrun ((2 ^ 47 - l_ACEIL L) / 8))
  /\ stk bsegs m (shad (l_ACEIL L)) (shad (2 ^ 47))
  /\ stk bsegs m (pg_dn (shad 0x10000)) (shad SEGTOP_A)
  /\ static_acc m.

Definition shreg (z : Z) : Prop := (K_LOW_SHADOW_lo <= z < K_LOW_SHADOW_hi) \/ (K_HIGH_SHADOW_lo <= z < K_HIGH_SHADOW_hi).

Definition vis_rep (L : layoutA) (A : list (Z * Z)) (m : mem) : Prop :=
  forall a : word, shreg (bv_unsigned a) -> page_allowedb A (page_base a) = true ->
    bv_unsigned a < shad (pg_dn (l_ACEIL L)) ->
    (forall e, In e (l_maps0 L) -> ~ (shad (bv_unsigned (fst e)) <= bv_unsigned a < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
    m a <> None.

Lemma vis_rep_wmono : forall {L} A (m m' : mem), vis_rep L A m -> wmono bsegs m m' -> vis_rep L A m'.
Proof.
  intros L A m m' H WM a Hs Hp Hlo Hx. pose proof (H a Hs Hp Hlo Hx) as Ha.
  assert (NS : find_segment bsegs (bv_unsigned a) 1 = None).
  { unfold bsegs, Tgt_example_flush_fuzzer_both.M.loaded_segments, Tgt_example_flush_fuzzer_both.Tgt_example_flush_fuzzer_both_loaded_segments.
    cbn [find_segment].
    unfold Tgt_example_flush_fuzzer_both.Tgt_example_flush_fuzzer_both_segment_000, Tgt_example_flush_fuzzer_both.Tgt_example_flush_fuzzer_both_segment_001,
      Tgt_example_flush_fuzzer_both.Tgt_example_flush_fuzzer_both_segment_002, Tgt_example_flush_fuzzer_both.Tgt_example_flush_fuzzer_both_segment_003.
    cbn [seg_base seg_size]. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
    destruct Hs as [Hs|Hs];
      repeat match goal with |- context [Z.leb ?x ?y] =>
        first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]; cbn [andb] end; reflexivity. }
  assert (W0 : wview bsegs m a <> None) by (unfold wview; destruct (m a); [discriminate | congruence]).
  pose proof (WM a W0) as W1. unfold wview in W1. destruct (m' a) eqn:E; [discriminate|]. rewrite NS in W1. exact W1.
Qed.

Definition ART_A (Σ : rtsA) (m : mem) : Prop :=
  rt_wf Σ /\ consts_rep (lay Σ) m /\ prim_rep Σ m /\ cache_rep Σ m /\ chunk_rep Σ m /\ sec_rep Σ m /\ quar_rep Σ m
  /\ dep_rep (lay Σ) (dep Σ) m /\ fs_rep Σ m /\ ia_rep Σ m /\ shadow_rep (lay Σ) m /\ vis_rep (lay Σ) (rtA_allow Σ) m.

Definition lazy_in_maps_A (mo : Model) : Prop :=
  forall iv, In iv (m_vm_lazy mo) -> 0 < bv_unsigned (snd iv) ->
    exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
              /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e).
Definition iv_apart (p q : word * word) : Prop :=
  bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q) \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).
Lemma artm_res_keep : forall mo mo' : Model,
  vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo) ->
  m_kernel mo' = m_kernel mo ->
  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) ->
  vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo')) ->
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  (exists rx, vm_reserved (m_vmmaps mo') = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo') (vdso_top (m_vmmaps mo'))) (vm_reserved (m_vmmaps mo'))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo'))) (vm_maps (m_vmmaps mo'))).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "p'0h02ivh12rxh21Hh31bh42E1h52E2h62E3h72E4h82Eth92H1h:2H2h;2H3h<2H4h=2H5h>2HMh?2_Hh@1khA1lhB2mohC3mo'hD1zi001xp;1p;2p;3p;6p;4p-1R0p10000p4p710p8P0g000GR1p4p710p8P0g000hR2p4p710p8P0P2p4p7210p8g001Ej17Tg001jj1^Tg002Hj1\Tg002kj2jTg003Kj1hTg003kj34Tg004Ej1:Tg005<j11Tg0063j1ITg006nj1HTg007gj1ZTP1j30Tg009Nj12Tg00:Hj1gTg00;Fj3LTP2j3bTg00;cj2ATg00<Mj2`Tg00<ij3_Tg00=Fj1JTg00=dj2WTg00>Dj2VTg00>aj1OTg00?Fj2]Tg00?cj2RTg00@?j1UTg00@^R2j2>Tg00A8j1GTg00B1j1DTg00Bhj2TTg00CEj1@Tg00DEj2NTg00Dbj2iTg00E<j6MTg00EZj2FTg00FVj3BTg00Foj1PTg00GeR1j23Tg00H@j4KTg00H[j4dTg00I5j2eTg00IUj2aTf0R0#7#7#7#7p=<%10#2p=6f2R3f1R4%P030p=Q%70#7p=S%O0#Op=81R34/30p=Ef3R5?434/30p=[1340,33p=C1e34/a0p=9%G4/R0p=?f7R6f6R7f5R8#:f4R9#D'F;B5%P09034'3'3p==A48951340,33'3p=5%:8%D9'F=B75%P09034'3p=;%:3/F4=B50p=YAB534/30p=f1340,33,35,39p=X%:5/F3=B94/30p=cg00IoR:g00Je#7R;#7#<R<#^R=#\R>/j>R?#hR@%60%6434g00KJRA%:4%:334%13#I%15RB#I54>%HB%19RB#H54>%Z0RC%6750?X0?=Q?BP@%16RB#2RDg00LF#gRE=L?0RFg00MlRGAb>>0,A=RH'`g00NJRIA_>>0,A=RJ%S<#<R<#JRK'W;4GPI1WHKPGg00Nh%7<#8#8#8#8#8#8#8#8#7#S#<#<#<#J/VK1VJH%J;%O;R;#O#8#J']'R7EJ7EJC[3CX0?RJ=0?0RHg00PQ#U#URK99?0R<%S;#<#<#<#JR;,?0RGP?P6PBPDP?f8RD#1RL#2RM90?CX0?PBG=E5X1@,>@P2P@P@PMPFPHP<PGP?PDPLPMP?f9RM#690?CX0?PLG=E5X1@RL1>@LP0P@f:RL#1R2#2RBPFPHP<PGP?PLP2PBP?f;RB#1RN#2RO90?CX0?P2G=E5P1AL?E494@OA0?J4A9?4K%G4P?PBPNPOP?f<RO#1R2#2RP90?CX0?PNF;7E;3CP@PPPFPHP<PGP?POP2PPP?f=RP#6RN90?CX0?P2G=E5X1@,>@P0AL?E594@NA0?J9A9?9K%G9P?f>R9%19RN%2NP?f?R5#1R2#2RQ90?CX0?PNF;7E;3CP1A0?J8A9?8K1?8;P?P5P2PQP?f@RQ#1R8#2RN90?CX0?P2F;3CP@PNPFPHP<PGP?PQP8PNP?fA#690?CX0?P8G=E5X1@,>@P0A0?J6A9?DK1?D;P?fBRD%1DR6%26P?fCR8#1RN#2RQ90?CX0?P6F;3CP1A9?MK%GMP?P8PNPQP?fDRQ#1R8#2RM90?CX0?PNF;7E;P@PMPFPHP<PGP?PQP8PMP?fE#690?CX0?P8G=E5X1@,>@P0A9?BK%GOP?fFRO%1ORB%2BP?fGR8#1RM#2RQ90?CX0?PBF;7E;P11?P;P?P8PMPQP?fHRQ#1RP#2RB90?CX0?PMF;P@PBPFPHP<PGP?PQPPPBP?fI#690?CX0?PPG=E5X1@,>@P01?5;P?fJR5%15RP%2PP?fKRB#1RQ#2RM90?CX0?PPF;P1P?PB%DQPMCYfLRM#1R1#2RP90?CX0?=Q?QP@PPPFPHP<PGP?PMP1PPP?fMRP#1RM#2RQ90?CX0?P1G=E5X1@,>@P0P?PP%DMPQCYfORQ#1RM#2R190?CX0?fNRN#1R65Q?P>%IMR21A=0RR%HMRS,A=g00Q0RT'T#@RU'N#@fPRV#1RW#I,A=RX%HW,A=/TT#@'N#@RY54IX3>P>PS1TRT#@,NX#@=4IYX3>1A=2/NU#@,iI%H6P5EM%I6PBEM%D6%DMR654IRBePBP@P@%2WRBPFPHP<%:VRV%DWR<'FRH=B?BRFfQRU#6R290?CX0?R=%PWRW50?5CGE5X1@POP@PBP@P0AL?E8RGA0?J8R>A9?8KRY1?8;R8AB?H0A0?C4X0?=0?W3CE5XA@PAPVA4@2GRGP>PYP8P?1F0<P2fR#690?CX0?=0?WRWCfDXX@APIP<PGP>PYP8P?PUP0P2PWDcDXXDIAL?EO94@BA0?JORJA9?OKRK1?O;ROAQ?=MR=,3FRM'3R?'3R;'3PDPJP;P9PKP?PLPOPMP7PFP=P3P5CKCKCKCKCKP6P0EM%:QPPEMP1PNEMCdb8W?W=P4P0O2n2001000010121000000W2W<P4P0O2n2001000010121000000W2W;P4P0O2n2001000010121000000W2W:P4P0O2n2101000010121000000W2W9P4P0O2n2011000010121000000W2X1@P4P0O2n2011000010121100000W2W>W7W6W5W4XC:WBo"). Qed.
Lemma artm_res_mres : forall mo : Model,
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "p'0h02ivh11Hh22rxh32HMh42_Hh53_H0h63_H1h73_H2h83_H3h92moi001xp;1p;2p;3g001Ej16Tg001jj1WTg002Hj1STg002kj2[Tg003Kj1XTg005<j10Tg009Nj12Tg00:Hj1UTg00;Fj3FTg003kj3;Tg000hj3QTg00;cj2JTg00<Mj2ZTg00<ij3YTg00=Fj1@Tg00=dj2NTg00?cj2DTg00>Dj2MTg00>aj1CTg00?Fj2VTg000Gj31Tg00I5j2<Tg00@?j1LTg00IUj2:Tg007gj1TTg00@^R0j2RTg00A8j1>Tg004Ej1BTg00B1j1ETg00GeR1j2ATg00EZj2ITg00FVj3GTg00Foj1OTf0R2#6#6#6#6p=9%62#6p=H%C2#Cp=7f2R3f1R4'D/A2p=?1A42,A3p=3%>4/D2p==f6R5f5R6#Bf4R7#E'If3R83G%O29134'Ap=4%229134p=5%O29134p=8%B8%E3'I=G74/A2p=P1I34=G82p=Kg00Iog00Je#6R9#6#9R:#WR;#SR</[<R=#XR>%04R?#2R@g00LF#URA=F=2RB5;>g00MlRCAQ<<2,J;RD'Zg00NJREAY<<2,J;R;%H:#9R:#@R<'N;;C1ND<=;ECg00Nh/D;%6:#7#7#7#7#7#7#7#7#6#H#9#9#9#@/M<1M;D%@9%C9R9#C#7#@'V'D7?;3333X0=R;=1=2RD1<=2g00PQ#L#LR<':R:%H9#9#9#9#@R9,=2REP=P4P?P@P=%T2R@%03RC#2RF51=X0=P?F43333X2>'RP0P>A;>FBP=P3PCPF%0895=@X0==8=CRCDP93:E73DX2>PCP2%07RC#2RF=;>BP=P7PCPFP=%06RF#2RB91=@X0=PCF493:E73DP1AF=A49;>BA1=;41<=4/:<%>4P=P6PFPBP=%05R595=@X0=PFF47?933f7RF#0#2RB91=@X0==8=5P2AF=A89;>BA1=;71<=7/:<%>7P=f8R7%07RB%2BP=f9RA#0R8#2R591=@X0=PBF47?933P1A1=;61<=6/:<1=69P=PAP8P5P=f:#0R595=@X0=P8F433f;R8#095=@X0==8=5P2A1=;F1<=7/:<1=79P=f<R7%07RF%2FP=f=R;#0R5#2R691=@X0=PFF433P11<=A/:<%>AP=P;P5P6P=f>#0R695=@X0=P5F47?9f?R5#095=@X0==8=6P21<=8/:<%>7P=f@R7%07R7%27P=fAR<#0R8#2R691=@X0=P7F47?9P11=;9P=P<P8P6P=fB#0R695=@X0=P8F4fC#095=@X0==8=6P21=59P=fDR5%05R5%25P=fER9#0R6#2R891=@X0=P5F4P1P=%B9%E6P8CKfF#0R895=@X0==8=6fGR6#0R9#2R191=@X0==8=8P2P=%B6%E9P1CKfI#095=@X0=fH#058=P2W3W8P4P2O2n2001000000120000000W1W7P4P2O2n2001000000121000000W1W6P4P2O2n2001000000121000000W1W5P4P2O2n2101000000121000000W1W4P4P2O2n2011000000121000000W1X2>P4P2O2n2011000000121100000W1W9o"). Qed.
Lemma artm_res_segs : forall (mo : Model) (rx : list (word * word)),
  vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx ->
  incl (segments_reserved bsegs) (vm_reserved (m_vmmaps mo)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h01Hh11lh22moh32rxp;1p;2p;3p;5p;6g001Ej10Tg001jj1=Tg002Hj16Tg002kj24Tg003Kj1<Tg005<j13Tg009Nj12Tg00:Hj15Tg00;Fj31Tg003kj37Tg00FVj38Tg00Qmj29Tg00RKj5:Tg00E<j6;Tg00Iog00Je#0#0#0#0#0#0#=#6R0/40R0#<R1f1R2#3#2g00LF#5R3f0R4510571P1A1032A8034X11P0P3P2P31903D:f2#3#2P4E;W0W3W2o"). Qed.

Definition confined0 (Σ : rtsA) (mo : Model) : Prop :=
  forall z, BackingAlgebra.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) z = true -> BackingAlgebra.covered (l_maps0 (lay Σ)) z = true.

Definition shadow_lazy (mo : Model) : Prop :=
  forall a : word, shreg (bv_unsigned a) ->
    page_in_ranges (page_base a) (m_vm_lazy mo) = true /\ BackingAlgebra.covered (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) = false.

Definition maps_zbound (mo : Model) : Prop :=
  Z.of_nat (length (vm_maps (m_vmmaps mo))) <= Z.of_nat (length (List.filter vpos (vm_maps (m_vmmaps mo)))) + 1.
Definition artm_sys (Σ : rtsA) (mo : Model) : Prop :=
  BackingAlgebra.model_ivs_wf mo /\ lazy_in_maps_A mo /\ ForallOrdPairs iv_apart (vm_maps (m_vmmaps mo))
  /\ bv_unsigned (vm_init_sp (m_vmmaps mo)) = l_sp0 (lay Σ) /\ confined0 Σ mo /\ shadow_lazy mo /\ maps_zbound mo

  /\ NodesA_madv.noaccess_pos mo.

Definition ARTM_A (Σ : rtsA) (mo : Model) : Prop :=
  Permutation (List.filter vpos (vm_maps (m_vmmaps mo))) (rt_maps Σ)
  /\ (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        (* (M1): every map is apart from every reserved range (the passed rows' am_mres; the core's cs_ok co_mres;
           iv_apart above is APS.iv_disjoint's body): what a MAP_FIXED request inside one of the runtime's own maps
           needs to miss the launch's tail, wherever the kernel put that map *)
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)))
  /\ VMLIMIT <= vm_limit (m_vmmaps mo) /\ eager_used mo <= E0_MAX + rt_eager Σ /\ artm_sys Σ mo.


(* (2) Its last part by name: every map is apart from every reserved range. *)

(* (3) The image's ranges are in the reserved list (what the old equation gave its users). *)

Definition RTA : rt_sig := mkRTS rtsA ART_A ARTM_A rtA_live rtA_frames rtA_allow rtA_sp0 rtA_credit.

Lemma filter_map_remove : forall (l : list (word * word)) (a : word), List.filter vpos (map_remove l a) = map_remove (List.filter vpos l) a.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "p'0h02Evh11bi001bh21ph31lh42Ebh52IHh61ah71ep;1p;2p;3p;6p;5p100Rip4p70p100TOp4p710p8g001Ej17Tg001jj1BTg002Hj1=Tg002kj2<Tg003Kj1ATg00<ij35Tg00V8j31Tg003kj30Tg00VSj1;Tg00Dbj29Tg00W3j34Tg00WSR0j18Tg00E<j66Tg00Y8j5@Tg00YZj2:Tg00ZSj3>Tg00[@j1?Tf2R1f1R2f0R33>#?p=3A1203p=2g00Je#7#7#7#7#7#7#BR0#=R4/<4R5#AR6P5A5443R7=301X25R8=153,251253R99158506X36A3072X25%;5,25515,96f3R89307X25R:=153,25A15:9506A5441=308g00[^R:19:3R9A5448f4R;530=0:3P:f5R<9544f6R=530=0:3P:P6P2f8R>9307X25R?=15<R@945=P@n0100000020000,25P:P6%8=R@125<RA945=PAn0100000020000915?506]4P2A544;=30<R?g00\>RA50:%8<R<P:P9A0:@3R@P:%8>RB=0:3RCf9RDf;9307X25RE=15>RF545,25P:P6P2125>RG945DPGn0100000020000915ERH506]0P2f7RI#8RJ=0:ARKP:PAP:P6%8D125FRF945DRLPFn0100000020000P:P6P3A15EGRG945DREPGn0100000020000RM506X1:P:PAP:P6P3PLPFn0100000020000RL=06EX1:P6f:9307X25RA125IRN515ROA45D3=06EX36A45>O,96A15AIRI,25REP=E6PBP3E6A544>=30DRDP8E6A45>I,25RIA45>N915ARA506eW0g00\^RN90:JRJP:PNA06LGX1:P6POA063GX36196OPEP=E6R=PBP3E6A06IOeW0n0110001020101P3O1b0b1W4A0:?NP<P:P9P@P:A06FH^0CP2P:PNA06FMX1:P=PDP8E6A06EAeX0KP=A06EOeX0Jn0110001020101P3O1b0b1W4n0110001020101P3O1b4b1A307;X25R;A4512R1515,251251915;506eW5X36X75P2D@1:23,251252/:3506eX64W3o"). Qed.

Lemma filter_cons_pos : forall (e : word * word) (l : list (word * word)), 0 < bv_unsigned (snd e) -> List.filter vpos (e :: l) = e :: List.filter vpos l.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h01eh11Hh21bh31lp;1p;2p;3p;4p;6g001Ej10Tg001jj1@Tg002Hj19Tg002kj28Tg003Kj1?Tg000hj35Tg00;cj24Tg00<Mj27Tg00]>j26Tg00V8j32Tg00W3j33Tg003kj31Tg00Dbj2:Tg00][j2>Tg00^;j4=Tg00E<j6<Tg00WSR0j1;Tg00Je#0#0#0#0#0#0#@R1#9R2/82R3%?3R4g00MlR5f1R69522,41'7g00[^R7g00\>R8P7P4f0R9f3R:A5229,41,65X03R;f2R<523R=533R>P=n0100000020000=14>X27A23;6933<,:4A522<,41R;,65R>A17>8A522:,41R1,75[175;1651=178[1>5;P9C=E<P7P4%;<A2306R7933<R9P7n0100000020000=149eA33<69230=149eW1W3W0o"). Qed.

Lemma filter_vpos_pos : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) (List.filter vpos l).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h01lh11Ah22Heh31xh41Hh51Ph61eh71fh81mh91nh:2_Hp;1p;2p;3p;4g001Ej12Tg001jj1BTg002Hj1>Tg002kj2<Tg003Kj1:Tg000Gj39Tg00^Vj30Tg00^mj3=Tg000hj37Tg00;cj26Tg00<Mj23Tg00V8j34Tg00GeR0j25Tg00_Oj4ATg00WSR1j18Tg00]>j2;Tg00][j2@Tg003kj3?Tg00[^R2f0R3g00\>3?p=1g00Je#2#2#2#2#2#2#BR4#>R5/<5R6#:g00_mp4p710R7p-0\3R8f1R9#:R:P0f2R;?993f3R<f4R=?03;P=P9O1[]3R>[A0<39P<P9O1[^3;A9<;9[R?A9=<;\>A=;93P3n2001000000120000000W0W5W1P?^0:^58^17P3P6g00MlR7A7553,64'3X66A4619A461;9063g00`Jp4p710R8P2\3R2%:;R:P0A4<;390<9A0=;9P<P;O1#1'5[R?A0<93P;P9O1#1'5A4=<990=;R>[f5R@?0<;P=P<O1#1'5\>P<P;P9P3CAP9n2001000000120000000W0X39W7W1P?^0:^39^72^18P3P6P1P;P=P9O5A06;=%8;#1'5P0A06<@%8<#1A755=,64,37P3f7906@f6#8#1g00NJR@P01;93#113;9[R013931;;9#1R=[13<;\=1@93P9n2001000000120000000X8@W9P0^8@^9@P3P7f89755,64R4P9O31374P3b2b4W2W:P9P3O2n2001000000120000000b2b4W2X66O4b4W0o"). Qed.

Lemma covered_filter_vpos : forall (l : list (word * word)) (z : Z), BackingAlgebra.covered (List.filter vpos l) z = BackingAlgebra.covered l z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "p'0h02E2h11ch21bi001bh32E1h42Evh51mh61nh71xh81Hh94__p1h:4__x1h;1lh<1yh=2Hah>7__arithh?4__ffh@6__sat1hA8__varmaphB5__withC4__x2hD1zhE2HrhF3Hr0hG2IHhH6__sat0hI1ep&0p;1p;2p;3p;6p;4p;<p;7p;5p;Bp;8g001Ej1ATg001jk100Tg002Hj1hTg002kj2`Tg003Kj1WTg00V8j3HTg00`fj21Tg00VSj1PTg00Dbj22Tg00WSR0j1GTg00W3j3CTg00bUj2BTg00`Jj37Tg00dBj2FTg00E<j6STg00]>j24Tg00?cj28Tg00d_j2jTg000hj3@Tg00;cj2<Tg00e?j2eTg00f2j1cTg00<MR1j23Tg00GeR2j2ITg00=Fj1RTg00f[R3j1QTg00?FR4j2KTg003kj3:Tg00g9j3_Tg00g_j1^Tg00h=j4]Tg00h`l<ZTg00iEj6YTg00inj4XTg00jUj2~Tg00k=j3}Tg00kaj2|Tg00lBj2UTg00l`j1{Tg00m>j1zTg00mij2uTg00nLj2OTg00noj7qTg00oSj1pTg0105j4NTg010`j2oTg011Bj2nTg011nj3lTg012Mj4kTg013?j26Tg00>Dj2MTg013\j2>Tg014:j2iTg00][j2mTg014Zj1gTg0158j4VTg00>aj1fTg015Vj3rTg0169j6sTg00Y8j5dTg016Ul<vTg017:lBwTg017`j7bTg018Dj6xTg018hj8yTg00<ij3aTg00[^R5f1R6f0R73:p=0g00\>R89:57p=9g00\^R99:57p=Dg00MlR:/87p==g019LR;g00NJR<P<P<P3P3f5R3f4R=f3R>f2R?P6P7M<vp=\P<P<P<P<P<P<P4P7P6P?P4P>P=P3f6R4f7R@f8RAf9RBMBwp=[P<P6g019jP7CNp=LP6g01:QRCg01;0RDPDg01;PREP7g01<0Fbp=EP6PCPDPDPEP7Exp=TP>PCPDPDPEP?P6P7Gyp=JAa?67,<>p=51>?6/F79:5>p=;1M7:p=?1F679:5?p=tg00JeRF#ARG#ARH#A#A#A#ARI$00RJ#hRK/`KRL#WRMPLAHL07RN/161176'0X;M%PL/17,2511N?117?'0%G?P51257RN%G>/07P5%G3/07P5PMP6AHL03RO9CL4POn0100000020000/1@ACL43/1@'0]4P6%G=RO#9P51B7@X1LRP=7L=RQ1B4@RR/F71B7AX1L=7L3,FRRR'0X251B34/FQ,25AHL0=RS97LPRTP>ESACL3SRU97LPACL3=R397LPRP'0e11U41134R3'0eW4%DOP5PQ107RX25P21467RR#D186?RQ[RO187614?6RU#DRV[18?>\V1j67P6n2001000000120000000X<<X7<PO^<<^7<P7P:A@KK4,<JROP6O318O:A@KK@RO,eJ1<JORO#=%cJ,3O'IA@KKA,<JRO#=RV%RGRG%QJRW'KRX,3ORY'I%RIRI,KGRZ,3O,IVR[PVPYPVP7X7<RYPIO1R\,KGR],3Op-0R^/2VA:^VVe9_VVP<P<P1PYP11367R1#^X<<X7<POPO12<OPXP]PYPYPYP<P<g01<P1K67C],2<X5<X6<PGPG12<GPWP\PYPY%Q7,2<X7;PJPI12<IE\M:[M<ZEYP7CXP[1~GI13:GR[%=I13:Z[R;[%=GRYg01=4R\A}GI6UW=%=Z\\^=YP6g01=P1|:G'2P[eO1P;g01>6R;#PR[%W;R;1U<6RG%{<RY%z<R\P\PCPDPDPE1u<:RC1O<FRI'L,E\1T\>Fq%pDRDP\1LIC,E\PDP<PCg01>bPICN,E\CJCJ1o\EREP7P?12581n7?#9dAl<:6CkRIb?bAbBX:<X9^%=7/I6186:A:<:?[[^:<^9^P7f=RW9@KK,<JR]/3ZP]P=P4O4b>b@bHb@bFA:<:OP<P:PJPKPKP7C5R:f<RO'6A@KK7,<J,M:R],4O'>X1L=7LBRZPJPKPKf:RXC5RVf;R_'6R`1MV7,4_PZC;XD<PJPKPKPBC5/6XP5PN10`7P5PJPKPKPOC5R`/6W/07f?RZ,6:14Z]'>X1L=7LORVP6f>RaPJPKPKPWC5#?'4RbPVC;]3P6PJPKPKP_C5/6ORO#9%?`,4WRWP5PN10b7RbP5f@R`PJPKPKPZC5#?'4/07R_fBRV,6:14V]'>X1L=7LZRcP8P6PcC;]0P6PJPKPKPaC5#?,4ZRZ#9RdP21667#918?6[Re186716?6#9Rf[18>?\f1i67P6n2001000000120000000X5<X6<Pe^5<^6<P7PJPKPKP`C5R`fAReP=O318`eP2%9R13?6[RR%9URU\113>?\U1m67P6n2001000000120000000X5<X6<PR^5<^6<P7fCRRPJPKPKPVC5#?RVP>O313RVP[P;P<P<1U<?P?%g<CVP?PGCVPYP\P<1O<HRHg01?I%fF,O<RF=r<CCN,E\PDP\1LFH,E\PD1T\=CJCJPEPIb?bAbBX:<XC<X9^%?7,36P=\Q[^:<^C<^9^P7fFR^,6:14^]'>X1L=7LR#9fEPJPKPKfDC5P6P>O5b>b0b8b3b816:e14e]'>X1L=7LaRaP8P8PaC;eW0%DZRZ125aRePaP8P9PaC;eW0n0110001020101P7O1b0b2W3%DOPWP5PNPbP5PcP9P6PcC;^0_P6PePaP9P8PaC;eX0dPePaP9P9PaC;eX0Zn0110001020101P7O1b0b2W3n0110001020101P7O1b3b2A@KKB,<JP7Esb81B7XX1L=7L@R@1BAB;t@ebEb4b8PTP>ES10TPe11S4/03eW4n0110000020101P7O1b4b2ACL?6R?9HL0/1>11?>'0eWGX;MXILP6DdXD<W;o"). Qed.

Lemma vis_premise_filter : forall (l : list (word * word)) (x : Z),
  (forall e, In e (List.filter vpos l) -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
  forall e, In e l -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e))).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "p'0h01xh12Evh24__x1h31yh42H0h52Hah67__arithh74__ffh84__p1h96__sat1h:8__varmaph;5__with<4__x2h=1eh>1zh?1Hh@2HehA2HrhB3Hr0hC6__sat0hD1bi001bhE1lhF1mhG1np;1p;2p;3p;4p;<p;6p;Bp;7p;8g001Ej1:Tg001jj1vTg002Hj1]Tg002kj2VTg003Kj1MTg00V8j3DTg00^Vj38Tg00<ij3?Tg00;cj22Tg01@0j15Tg00?cj24Tg000hj37Tg00>Dj2=Tg00<MR0j20Tg00GeR1j21Tg01ASj1@Tg00WSR2j1;Tg00Dbj23Tg003kj36Tg00_Oj4_Tg00H@j4^Tg00^;j4\Tg00]>j2GTg00d_j2YTg00e?j2XTg00f2j1WTg00=Fj1FTg00f[R3j1JTg00?FR4j2>Tg00g9j3UTg00g_j1TTg00h=j4OTg00h`l<NTg00iEj6RTg00inj4STg00jUj2uTg00k=j3tTg00kaj2sTg00VSj1rTg00lBj2KTg00l`j1qTg00m>j1gTg00mij2fTg00nLj2ITg018Dj6dTg00oSj1cTg0105j4CTg010`j2bTg011Bj2eTg011nj3aTg012Mj4`Tg014Zj1hTg0158j4iTg01Alj6jTg01BPj1kTg00E<j6lTg0169j6mTg016Ul<nTg017:lB[Tg017`j7oTg00noj7pTg018hj8ZTg00[^R5f0R6g00\>R736p=Ag00\^9656p=Eg00MlR8/46p=9g019LR9g00NJR:P:P:P3P3f5R3f4R;f3R<f2R=f1R>P6M<np=PP:P:P:P:P:P:P4P6P>P=P4P<P;P3f6R4f7R?f8R@f9RAMB[p=QP:P>g019jP6CCp=BP>g01:QRBg01;0RCPCg01;PRDP6g01<0Fop=<P=PBPCPCPDP>P6Fpp=HP<PBPCPCPDP=P>P6GZp=Lg00JeRE#:RF#:#:#:#:#:RG#vRH#]RI/VIRJ#MADJ2=98J6A?II>,2HRK#5/4=A7II>,2H,=K#5,0='1#@[^=JA8J6<%;>P51356%;==656P5%;;RK=656A?II3,2HRL#5/4?A7II3,2HRM,=L#5,0?'1#@]1P>%;<RL#AP3P;ADJ2?98J;A8J3@%;3#A'1[A8J;?RN%AKRK'1ADJ2@98J3[PJP2P;P?C_PNPKP<P6C^C\O2W1%ELP11G>6#E14>=[R1146>RL1G=>#ERK[14=<\K1Y>6P>n2001000000120000000X3:X0:P1^3:^0:P6P8PMP>O314M8A7II4RM,XH12HMRM#9%WH,0M'1A7II?,2HR?#9RM%FFR1%JHRK'>RN,0?R2'1%FGRG,>1R3,0?,1MROPMP2PMP6X0:R2PGO1RP,>1RQ,0?p-0RR/3MA6RMMe9UMMP:P:P0P2P010>6R0#TX3:X0:P?P?13:?PNPQP2P2P2P:P:g01<P1>>6CO,3:XF:XG:P1P113:1PKPPP2P2%J6,3:X09PHPG13:GEPM:QM<NERP6CSPO1u1G1081RO%9G1083[R9[%91R2g01=4RPAt1G>UW5%93\P^52P>g01=P1s81'3POeO1P9g01>6R9#rRO%M9R91K:>%q:R1%g:R21f:8RP1I:ERE'B,<2P2PBPCPCPDP<Ed5H2%cCR<P21BEP,<2P<P:PPg01>bPECC,<2CLCL1b2DRPP6P=13571e6=#AdAa:8>C`R7b7b:b;X2:X8R%96/1>14>8A6:8=[[^2:^8RP6f<97II,2HRR/03PRP;P4O4b6b9bCb9bBA6:8?P:P8A?IIA,2HRA#5R?f;R4'4R;1=A6#5,04'1#@X>:P:A?II@,2HRA%56,04,1;#@X>:POP9P:1K:=P>%h:CiP1P2PBPCPCPD1I:FRF,BE,<2P:PFg01?IPECC,<25H2EjPPP7b7b:b;X2:X<:11L0g01C1[^2:^<:P6P4P?O2b61=A8%kAElA7II@,2HP6Emb4bAb1b4W1n0110000020101P6O1b1bDW@X=JW?X0:WEo"). Qed.

Section Proj.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
Lemma ART_wf : rt_wf Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;1p;2p;3g01CNj1ATg01E4j1@Tg01FXj23Tg01HAj22Tg01Ihj2?Tg01KPj2;Tg01M8j2:Tg01N^j24Tg01PEj15Tg01Qij36Tg01SOj27Tg01U4j28Tg01VYj29Tg01XBj1>Tg01Ylj3=Tg01[Rj3<Tg00Gej21Tf2f1f0'1'1p=0p,2ΣR0#A%@0R1p,1mR2'312021?021;021:021402%50=612170218021912%>0==123030303030p,2HA3<o"). Qed.
Lemma ART_consts : consts_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;1p;2p;3g01E4j1BTg01FXj2ATg01HAj23Tg01Ihj22Tg01KPj2@Tg01M8j2;Tg01N^j2:Tg01PEj14Tg01Qij35Tg01SOj26Tg01U4j27Tg01VYj28Tg01XBj19Tg01Ylj3?Tg00Gej20Tg01CNj1<Tg00^;j3=Tg01[Rj3>Tf2f1f0'0'0p=1p,2ΣR0#BR1p,1mR2'AR3130212021@021;021:02%40=512160217021812%90=?12'031313131R2%<01032p,2HA3=3>o"). Qed.
Lemma ART_prim : prim_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01HAj2ATg01Ihj2@Tg01KPj23Tg01M8j22Tg01N^j2?Tg01E4j1;Tg01PEj1:Tg01Qij34Tg01SOj25Tg01U4j26Tg01VYj27Tg01XBj18Tg01Ylj39Tg00Gej20Tg01FXj2>Tg01CNj1<Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR21@01130112011?01%;0R3%:0;41150116011731%80=931'0'0'0'0'0'0'0'0R41>31R31024R4%<01034p,2HA31313=o"). Qed.
Lemma ART_cache : cache_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01Ihj2ATg01KPj2@Tg01M8j23Tg01N^j22Tg01E4j1?Tg01PEj1:Tg01Qij39Tg01SOj24Tg01U4j25Tg01VYj26Tg01XBj17Tg01Ylj38Tg00Gej20Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR21@0113011201%?0R3%:0;91140115011631%70=831'0'0'0'0'0'0'0R41>01R51024R41<31R31054R4%;01034p,2HA3131313=o"). Qed.
Lemma ART_chunk : chunk_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01KPj2ATg01M8j2@Tg01N^j23Tg01E4j12Tg01PEj1?Tg01Qij3:Tg01SOj28Tg01U4j24Tg01VYj25Tg01XBj16Tg01Ylj37Tg00Gej20Tg01Ihj29Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR21@011301%20R3%?0;:1180114011531%60=731'0'0'0'0'0'0R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA313131313=o"). Qed.
Lemma ART_sec : sec_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01M8j2ATg01N^j2@Tg01E4j13Tg01PEj12Tg01Qij3?Tg01SOj2:Tg01U4j27Tg01VYj24Tg01XBj15Tg01Ylj36Tg00Gej20Tg01KPj28Tg01Ihj29Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR21@01%30R3%20;?11:0117011431%50=631'0'0'0'0'0R41801R51024R41901R21054R41>01R51024R41<31R31054R4%;01034p,2HA31313131313=o"). Qed.
Lemma ART_quar : quar_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01N^j2ATg01E4j1@Tg01PEj13Tg01Qij32Tg01SOj2?Tg01U4j2:Tg01VYj26Tg01XBj14Tg01Ylj35Tg00Gej20Tg01M8j27Tg01KPj28Tg01Ihj29Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR2%@0R3%30;211?011:011631%40=531'0'0'0'0R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA3131313131313=o"). Qed.
Lemma ART_dep : dep_rep (lay Σ) (dep Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;1p;3p;2g01E4j1ATg01PEj1@Tg01Qij33Tg01SOj22Tg01U4j2?Tg01VYj2:Tg01XBj15Tg01Ylj34Tg00Gej20Tg01N^j26Tg01M8j27Tg01KPj28Tg01Ihj29Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0#AR1%@0p,1mR233R312021?021:12%50=412'0'0'0R41602R51034R41702R31054R41802R51034R41902R31054R41>02R51034R41<12R21054R4%;01024p,2HA313131313131313=o"). Qed.
Lemma ART_fs : fs_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01SOj2ATg01U4j2@Tg01E4j13Tg01VYj22Tg01XBj1?Tg01Ylj3:Tg00Gej20Tg01PEj14Tg01Qij35Tg01N^j26Tg01M8j27Tg01KPj28Tg01Ihj29Tg01HAj2>Tg01FXj2<Tg01CNj1;Tg00^;j31Tg01[Rj3=Tp,2ΣR0p,1mR1'AR21@01%30R3/21%?0=:31'0'0R4%40=531R51024R41601R21054R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA31313131313131313=o"). Qed.
Lemma ART_ia : ia_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;2p;1p;3g01U4j2BTg01E4j1ATg01VYj24Tg01XBj13Tg01Ylj3@Tg00Gej20Tg01SOj2;Tg01PEj15Tg01Qij36Tg01N^j27Tg01M8j28Tg01KPj29Tg01Ihj2:Tg01HAj2?Tg01FXj2>Tg01CNj1=Tg00^;j32Tg01[Rj3<Tf4f3f2f1f03232p=1p,2ΣR0p,1mR1'BR2%A0R3/41%30=@31'0R41;01R51024R4%50=631R21054R41701R51024R41801R21054R41901R51024R41:01R21054R41?01R51024R41>31R31054R4%=01034p,2HA32D1D1D1D13<o"). Qed.
Lemma ART_shadow : shadow_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;1p;2p;3g01E4j1BTg01VYj2ATg01XBj14Tg01Ylj33Tg01U4j2@Tg00Gej20Tg01SOj2;Tg01PEj15Tg01Qij36Tg01N^j27Tg01M8j28Tg01KPj29Tg01Ihj2:Tg01HAj2?Tg01FXj2>Tg01CNj1=Tg01[Rj3<Tg00^;j32Tf4f3f2f1f03232p=1p,2ΣR0#BR1p,1mR2'AR3%40=312R41@02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41?02R31054R41>12R21034R4%=01024p,2HAD1D1D1D1D13<o"). Qed.
Lemma ART_vis : vis_rep (lay Σ) (rtA_allow Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) ["Proj"] "p;1p;2p;3g01E4j1ATg01VYj2@Tg01XBj14Tg01Ylj33Tg01U4j2?Tg00Gej20Tg01SOj2;Tg01PEj15Tg01Qij36Tg01N^j27Tg01M8j28Tg01KPj29Tg01Ihj2:Tg01HAj2>Tg01FXj2=Tg01CNj1<Tg00^;j32Tf4f3f2f1f03232p=1p,2ΣR0#AR1p,1mR2'@R3%40=312R41?02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41>02R31054R41=12R21034R4%<01024p,2HA32D1D1D1D1D1o"). Qed.
End Proj.

Lemma ART_intro : forall Σ m, rt_wf Σ -> consts_rep (lay Σ) m -> prim_rep Σ m -> cache_rep Σ m -> chunk_rep Σ m ->
  sec_rep Σ m -> quar_rep Σ m -> dep_rep (lay Σ) (dep Σ) m -> fs_rep Σ m -> ia_rep Σ m -> shadow_rep (lay Σ) m ->
  vis_rep (lay Σ) (rtA_allow Σ) m -> ART_A Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h01mh12Σp;1p;2p;3p;4g001Ej11Tg001jj1DTg002Hj1;Tg01[mj1ETg01CNj1CTg01E4j12Tg01FXj2<Tg01HAj2:Tg01Ihj27Tg01KPj26Tg01M8j25Tg01N^j28Tg01PEj19Tg01Qij3BTg01SOj2ATg01U4j2@Tg01VYj2=Tg01XBj1>Tg01Ylj3?Tg00Gej20Tg00H@j44Tg01\Oj2FTf6R0f5R1f4R2f3R3f2R4f1R5f0R6C4C4p=3g01^3g00Je#1#1#1R7#1#1#1#D#;%D7#;#E[%C5%24/<51:34172316121501f7R7/80f8R8#2%98;B7f9R9/A8f:R:/@9f;R;#2/=:f<R<#2%><;?;f=R=#C%2=R>/<<R?1:=<R@17=<RA16=<RB15=<RC18=<RD%9==B><RE1A=<RF1@=<RG1=><RH%>==?><R>'0RI'0RJ'0RK'0RL'0RM'0RN'0RO'0RP'0RQ'0P;P?PQP:P@PPP9PAPOP8PBPNP7PCPMP0PDPLP1PEPKP2PFPJP3PGPIP4PHP>P5P6C4F3F3F3F3F31F=<eUUUUUUUUUUUUW0W1o"). Qed.

Lemma ART_charge : forall Σ m k, ART_A Σ m -> 0 <= k <= credit Σ -> ART_A (chargeΣ Σ k) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h01Hh12HAh22Hkh34RESTh41Wh51kh61mh72Σp;1p;2p;3p;4g001Ej11Tg001jj1FTg002Hj1DTg01[mj1HTg01\Oj2CTg00?cj2GTg01_Zj1KTg00GeR0j20Tg01CNj17Tg01E4j16Tg01FXj23Tg01HAj28Tg01Ihj29Tg01KPj2BTg01M8j2?Tg01N^j2<Tg01PEj1;Tg01Qij3=Tg01SOj2>Tg01U4j2:Tg01VYj2@Tg01XBj15Tg01Ylj34Tg01aAj2ETg01bjj4JTg00H@j4ITf2R1f1R2f0R3'0'0p=Af4R4f3R51023,01'0'0p=2g01^3g00Je#1#1#1R6#1#1#1#F#D%F6#D#H[g00NJ1C12g00Ml/G2%K5,G2'0P21C45P0f5R0#7%60R5/34180419041B041?041<04%;0==541>041:041@54%50=4543AD2D2f6/E4/C0P3f7R4#7f8R5#6R1/34185419541B541?541<54%;5==141>541:541@14%55=4143AD2D2f9R1/E4R6#7%66R7/35186519651B651?651<65%;6==751>651:651@75%56=4753AD2D2P1P4P2P0CJP3CIW3W4P2P3O2n2001000000120000000b0W2W1W5W6W7o"). Qed.

Lemma shad_le_mono : forall x y, x <= y -> shad x <= shad y.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h07__arithh14__ffh28__varmaph35__with44__x1h54__x2h61mh71nh81ph91Hh:2H0h;1xh<1yp;2p;3p;1p;4p;8p;5p;7g00?cj20Tg00>Dj21Tg01dWj3=Tg001Ej12Tg00=Fj1LTg01e>j25Tg00VSj1>Tg003Kj1<Tg014Zj1;Tg00l`j1:Tg00m>j19Tg00mij26Tg0105j43Tg010`j2KTg00Dbj2JTg011Bj2HTg003kj3GTg011nj3CTg012Mj4?Tg00<Mj2@Tg00lBj2ATg0158j4BTg00nLj24Tg00oSj1DTg018hj8ETg01e[j5FTg01@0j17Tg017`j7ITf1R0g01:QR1g01;0R2P2g01;PR3f0R4g01<0FIp=8g00NJR51004g00Gef2R6/00f3R7/101160'0[R811641104'01076R9[f4R:/161176'0\9A=604P0n2001000000120000000X85X65X75P8^85^65^75P4g00JeR8#2R9#2#2#LR;,57156;g01f@P7P6P;g01>6R<#>R=%<<R<%;5R>%:5R?%95R@P5g00MlRA,65g01?I165;C3'81K@3RBP4P6g00[^RCg00\>RD'J1H46=GCDdAC5A0C?RDb1b2b31@A;P4b0P=P<P51A56P0P>CBP?P@P1P2P2P3P51458g019j1459C3,8@R@%D2P@GEPBPDb1b2b3X45X5510401006[^45^55P4P7P:P6O3b0DFO4b:%76%70'0eW9X<5W;o"). Qed.

Lemma stk_sub : forall (m : mem) lo hi lo' hi', stk bsegs m lo hi -> lo <= lo' -> hi' <= hi -> stk bsegs m lo' hi'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h06__sat4h14__x1h24__x2h31ah41bh52Hah67__arithh74__ffh86__sat3h98__varmaph:5__with;2H0h<4__x3h=4__x4h>4__x5h?1Hh@2H1hA2H2hB2HbhC2HxhD2hihE3hi'hF2lohG3lo'hH1mp;1p;4p;2p;3p;7p;8g001Ej18Tg001jj1RTg002Hj1KTg01[mj1VTg01gbj4FTg00=Fj1LTg00?Fj2ZTg00<Mj24Tg01iEj1ITg01jej3?Tg00oSj1GTg003kj31Tg01ASj1>Tg01kbj3<Tg01mCj2_Tg00@^j2;Tg00GeR0j25Tg00?cj20Tg00jUj2\Tg00k=j3[Tg00kaj2YTg00Dbj2JTg00@?j1ATg01mej2:Tg01nNj39Tg01o7j2DTg00VSj1XTg00W3j3CTg003Kj1WTg00lBj2BTg014Zj1UTg0158j4@Tg00l`j1TTg00m>j1STg00nLj2=Tg00mij2HTg010`j2dTg011Bj2cTg011nj3bTg012Mj4aTg00>aj1PTg01ocj3`Tg0105j4ETg00H@j4NTg017`j7QTg018hj8^Tg00noj7]Tg00MlR1f0R2'0p=7f2R3f1R4'0/52p=3P3g01:QR5g01;0R6P6g01;PR7g00NJR8P4g019jP2CEg01<0R9FQp=2f3R:P5P6P6P7P3P4P2G^p=6P4P5P6P6P7P2P9FQp=OP3P5P6P6P7P4P2F]p=Mg00JeR5#8R9#8R;#8R<#8#8#8R=#RR>#K%R<#KR<#VR?[g00LFR@f4RAP:P3CFP0%7A%L9RB%L=R='ZRCf5RD142A732f7RE%I4RF5?@%G<RG51?#>f8RH%I3RI5<@1_<2RJ51?X4<,;<'5[^3853:10D:RK10:DP@PHPDPACF[[P2f6RL#7142E93H2f:RM=?@F=1?G#>f;RN=<@I=1?JX4<,;<'5[^3893LCP010ECf9R0142H732A?@NF=1?G#>f<RO=<@I=1?JX4<,;<'5[^38100E10E0P@POP0PHCF[[P2100C142N93O2f>=?@F=1?G#>f?R0=<@I=1?JX4<,;<'5[^3810OM10MO%7O10NCRMf=142O732ROfARH=?@F=1?G#>fBRG=<@I=1?JX4<,;<'5[^38R<'51\B=RJ141BR?%7=141C[RI[R@%7BRFg01=4RPA[B=4UW5R=%7C\P^5FRFP4g01=P1Y1B'JP?eO1R?PIg01>6RPg00PQRQ#ARR#ARS,:8RT1:8R1:8QRQ598RR598g020FRU'D%XPRV3CRW%WPRXP81B83RYP4%U8RZC@%T8R[%S8R\1=89R]1=85R^52\%G6R6P\1H81R_=2\]P6A2\_^C6C61d\7R7P2P3g00[^R_g00\>R`'J1c23=1_`dAb814CaR1b7b9b:X18X281042%73R`P`[[^18^28P2PGf@PDPNO4b6b0b8b0PMP<PJP@P=PFP?PIPWPXP8PZP4PYC@P[P\%P5,=8R592\^P6P\1H8B=`8>R>92\5P6A2\^>C6C6P7P1b7b9b:X18X281024103CRCPC[[^18^28P2PHP0PAPEO4b6b0b8b0PAP4PJP@P=PFP?PI%ASRS,:8A98TQ598/DU%AS,:8=98R/DU=CPV5CPPXP8P81B8AP3PZC@P4P81B8DP:PZC@C@P[P\1=8;R;=2\]P8P]g01?IR[%P9,=8R9CE,O\5M\P6P\A2\95P6P\A2\^;P6A2\^]P8P]P[P5CE,O\5M\C6C6C6P7P1b7b9b:X18X28X<8X=8X>8144A93:4103D14AD93:A[\K[^18^28^<8^=8^>8P2PHPGfCPDfDPAPLPEO8b6b0b8b0O2XCOX38CNCNWBW5W?WAP4P2O2n2001000000121000000W;W@P4P2O2n2001000000121000000W;XE8XG8XD8XF8WHo"). Qed.

Lemma shw_user : forall SB c r m, 1 <= c <= 31 -> reg_wf c r -> shw_rep SB c m ->
  stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r)) /\ stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r + 2 ^ 16)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep_r2 ()) [] "h06__sat3h14__x1h24__x2h34__x3h47__arithh54__ffh66__sat2h78__varmaph85__with91Hh:2Hah;2HWh<2Hch=2M0h>2M1h?2SBh@1UhA2_HhB1chC1mhD1rp;1p;2p;3p;4p;8p;7g001Ej17Tg001jj1@Tg002Hj1BTg01[mj1NTg00=Fj18Tg00?cj22Tg00>aj1:Tg00GeR0j2<Tg0212j2XTg022Yj3UTg024?j25Tg01@0j11Tg00>Dj20Tg025ej2JTg00?Fj2GTg027Kj13Tg0293j4\Tg00jUj2[Tg00<Mj2CTg00k=j3ZTg00kaj2YTg00Dbj2ATg00VSj1WTg003Kj1VTg00lBj2?Tg00l`j1TTg00m>j1QTg00nLj2>Tg010`j2MTg011Bj2LTg003kj3OTg011nj3PTg012Mj4KTg0158j4RTg00mij2STg01ocj3bTg015Vj3=Tg00oSj1aTg02:`j3HTg02<Kj8DTg00H@j4`Tg01gbj4FTg0105j4_Tg017`j7^Tg018hj8]Tg00LFR1f2R2f1R3f0R4#1CFp=4g00MlR5/24p=6P1P2P3P4CFp=Eg00NJR1P3g019jP4C_p=9P3g01:QR6g01;0R7P7g01;PR8P4g01<0F^p=;f3R9P6P7P7P8P2P3P4G]p=Ig02>1g00JeR6#7R:#7#7R;#7R<#7R=#7#@#B%@;#B#N[%86/22%:6R;#:#:#:#8,22'<1X92f5R>f4R?;U2P0f6R@/5>RA#1g02?YRB,0A5491J@>#1%8:RC%8='GR=,0A549f7RA/5@RD#1RE%3>,0DRD54?%8<RF,GCRG,0D94?E'<P4f8RE/5ARA#110AB54>f9RA/JE#115AE/0=54@PAPEP@P>C\%3ERE#610EG/2B'<P0%3AR0#6100G/2Bf<R0f;RE'5R>#1R=f:#3,0>R>54A10>G94A='<P4%3E#6%30/0G/2Bf?f>'5RE#1R=f=#3,0ERA#1R>5E010AGRD#1RH9E0=P0P=10EBRE#1RIP=P>P@1[CFR>1C5CRJ%6F1C5G[RK[RL%6CRMg01=4RNAZCF3UW:RF%6G\N^:MRMP3g01=P1Y5C'APJeO1RJPKg01>6RN#WRO%VNRN1?13%T1RP%Q1RQ1>16R6/96';1MQ8R8P4P2g00[^RRg00\>RS'A1L42=ORSdAP153CKR5b5b7b8X111244^11P4fCfB'5RS#1O1b4b0b6b0RRP>PLPFPMPJPKPOPNP11?12P31?19CRRTPPPQ1>1:R:1S1C%@<5b1R<5=11>1;R;'9,;QRC%a7R7A=16:R:A=16;R;'9,;QCIP8P5b5b7b8X11X21X31103G/22R61032R21039R9'2[^11^21^31P4PBfA#3PSP?O4R?b4b0b6b09HAEGDP0P=PIP=PHP@PRP>PLPFPMPJPKPOPNPTPPPQPCP7A=1:</9;,;QCIP8P5b5b7b8X11X21X31102G/29\6^11^21^31P?b4b0b6b09HDEGDC`W>W=P3P4O2n2001000000121000000b9WAW@P3P4O2n2001000000121000000W9W;W<WCWDXB1X?1o"). Qed.

