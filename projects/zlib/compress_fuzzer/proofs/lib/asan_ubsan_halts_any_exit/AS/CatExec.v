(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/CatExec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 3 of its 623 lines of code are new or changed and 69 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ExitSim PropExec CatSim.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_c_CatExec () := "K47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init3Nat;of_num_uintK47Corelib4Init6Number4uint01K47Corelib4Init7Decimal4uint04K47Corelib4Init7Decimal4uint02K47Corelib4Init7Decimal4uint0;K47Corelib4Init7Decimal4uint09K47Corelib4Init7Decimal4uint03K47Corelib4Init7Decimal4uint07K47Corelib4Init7Decimal4uint01".
Ltac2 kr_t_CatExec () := "C47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00I46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List6nth_okI47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec7seg_romI47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsAms_read_bytes_auxK47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memK47Corelib4Init9Datatypes6option01K47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitions6bv_addK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes6option02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics;memory_readC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteK47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes7nat_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec3rdnI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01K47Corelib4Init5Logic4True01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecEms_read_bytes_aux_rdnC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ms_read_bytesC45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec6wbytesK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec9u64_rangeC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6u_add1C45stdpp9bitvector;definitions4BvWfC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07C47Corelib4Init9Datatypes8list_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec<wbytes_aboveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec7rdn_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec<wbytes_belowI47Corelib4Init5Logic2or00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec@rdn_wbytes_belowc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecCrdn_wbytes_disjointC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC56Stdlib6ZArith6BinInt1Z6shiftrc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecDlength_Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@word_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics5Riscv5Instr5instr07K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec4getrC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec4mkstC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsDdecode_exec_accessesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=fetch_word_ovC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>fetch_tail_anyC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=fetch_failureK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsBdrop_access_reportC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_regC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01C45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsCinterp_eff_accessesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<access_valueC4ELinuxProcessSemantics5Riscv3Sem6c_regsC4ELinuxProcessSemantics5Riscv3Sem7c_fregsC4ELinuxProcessSemantics5Riscv3Sem4c_pcC4ELinuxProcessSemantics5Riscv3Sem6c_resvC4ELinuxProcessSemantics5Riscv3Sem6c_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics?accessed_rangesC4ELinuxProcessSemantics5Riscv7DecodeCBis_defined_illegalC4ELinuxProcessSemantics5Riscv3Sem5is_x0C4ELinuxProcessSemantics5Riscv3Sem7reg_getC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec7fp_regsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6fp_csrK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec=bv_eqb0_is_x0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6b_npc4c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecCwrite_to_mem_wbytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec9b_addsextC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5ms_pcK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report01I4ELinuxProcessSemantics5Riscv3Sem4core00I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=memory_accessC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_gtK46Stdlib9micromega7EnvRing5PExpr04C4ELinuxProcessSemantics?LinuxProcessSem3RunAentry_stack_imageC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec8wrap_memI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8PhdrInfo00I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9EntryDraw00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecBstack_max_size_valC46Stdlib5Lists4List8flat_mapC46Stdlib5Lists4List9app_assocC47Corelib5Lists7ListDef3nthC47Corelib5Lists7ListDef5skipnC47Corelib4Init5Peano2ltC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib5Lists7ListDef6firstnC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec=flat_map_app'c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec9skipn_nthC46Stdlib5Lists4List<firstn_skipnC47Corelib7Classes9MorphismsCeq_rewrite_relationC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec>flat_map_splitC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8word_le8C47Corelib4Init3Nat3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecCtotal_arg_bytes_natI47Corelib4Init5Peano2le00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecDtotal_arg_bytes_consC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6NArith6BinNat1N6of_natC56Stdlib6NArith6BinNat1N2leI47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib6ZArith4Znat7nat_N_ZC56Stdlib6ZArith4Znat3N2Z6inj_leK47Corelib4Init7Decimal4uint03K47Corelib4Init7Decimal4uint09K47Corelib4Init7Decimal4uint02K47Corelib4Init7Decimal4uint05K47Corelib4Init6Number4uint01C47Corelib4Init3Nat;of_num_uintK47Corelib4Init7Decimal4uint01K47Corelib4Init7Decimal4uint04K47Corelib4Init7Decimal4uint07K47Corelib4Init7Decimal4uint0;C4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<string_addrsC47Corelib4Init9Datatypes3fstC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec:word_add_0C4ELinuxProcessSemantics?LinuxProcessSem6BvBase;nat_to_wordC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecEnat_to_word_add_mergeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec<len_word_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecJstring_addrs_fst_structureC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec9word1_natc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec?cat_string_basec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec@nth_string_addrsc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec<cat_argv_ptrc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec<cat_env_baseC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout=at_random_ptrC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:auxv_bytesC47Corelib4Init3Nat3mulC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr05C4ELinuxProcessSemantics?LinuxProcessSem;StackLayoutAlength_auxv_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec@length_n_to_le_8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecGlength_string_addrs_fstC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecClength_flat_map_le8C46Stdlib5Lists4List:length_appc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecAcat_struct_prefixc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec?cat_struct_sizeC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9auxv_sizeC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?flatten_stringsC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib5Lists7ListDef6repeatC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9ed_randomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?at_random_bytesI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecAstring_addrs_pairC4ELinuxProcessSemantics?LinuxProcessSem;StackLayoutAbuild_stack_bytesc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec?bsb_argv_prefixc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecCflat_map_le8_decompc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec9bsb_ptr_kC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<stack_to_memC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecDread_at_offset_imageC46Stdlib5Lists4List@firstn_length_lec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecAbsb_strings_splitc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecFflatten_strings_decompC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecFlength_flatten_stringsc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecHlength_cat_struct_prefixc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec:bsb_byte_kC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecBread_byte_at_imageC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses:impl_morphc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExecCcat_argv_ptr_offsetC46Stdlib5Lists4List8app_nth1c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec7byte_atC47Corelib4Init3Nat3subC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC47Corelib4Init5Peano2geC56Stdlib6ZArith6BinInt1Z2geC46Stdlib5Lists4List8app_nth2C56Stdlib6ZArith4Znat5Nat2Z6inj_geK46Stdlib9micromega=RingMicromega3Op204C46Stdlib5Lists4List2InC46Stdlib5Lists4List6nth_Inc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7CatExec>nth_lt_byte_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec>nth_app0_boundC4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_argvC4ELinuxProcessSemantics?LinuxProcessSem3Run?total_arg_bytesC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei>path_has_slashC4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC46Stdlib5Lists4List2tlC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei;dotdot_pathC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib5Lists4List=Forall_forallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenAopenat_plain_nameC47Corelib4Init9Datatypes3orbC47Corelib4Init9Datatypes4negbC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi8dot_pathC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec8u8_rangeC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitionsCbv_wrap_bv_unsignedC45stdpp9bitvector;definitionsCbv_wrap_add_idemp_lC45stdpp9bitvector;definitions?bv_add_unsignedC45stdpp9bitvector;definitions@Z_to_bv_unsignedC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6regupdC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec:bv_eqb_neqC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8set_gpr0C4ELinuxProcessSemantics?LinuxProcessSem3Run@advance_past_svc".
 Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithFP.
Context {fx : FPState}.

Lemma ms_read_bytes_aux_rdn : forall segs ms n addr,
  ms_rom ms = seg_rom segs ->
  ms_read_bytes_aux ms addr n = rdn segs (ms_mem ms) addr n.
Proof.
  intros segs ms n. induction n as [|n IH]; intros addr Hrom; [reflexivity|].
  cbn [ms_read_bytes_aux rdn]. unfold ms_read_byte. rewrite Hrom.
  destruct (ms_mem ms addr) as [b|].
  - rewrite IH by exact Hrom. reflexivity.
  - unfold seg_rom. destruct (memory_read segs addr 1) as [[|b r]|];
      try reflexivity; rewrite IH by exact Hrom; reflexivity.
Qed.

Lemma ms_read_bytes_rdn : forall segs ms addr len,
  ms_rom ms = seg_rom segs ->
  ms_read_bytes ms addr len = rdn segs (ms_mem ms) addr (word_to_nat len).
Proof. intros. unfold ms_read_bytes. apply ms_read_bytes_aux_rdn; assumption. Qed.

Fixpoint wbytes (m : word -> option byte) (addr : word) (bs : list byte)
    : word -> option byte :=
  match bs with
  | [] => m
  | b :: rest => wbytes (fun a => if bv_eqb a addr then Some b else m a) (addr+1) rest
  end.

Lemma wbytes_above : forall bs m (addr x : word),
  (bv_unsigned addr + Z.of_nat (length bs) <= bv_unsigned x)%Z ->
  wbytes m addr bs x = m x.
Proof.
  induction bs as [|b rest IH]; intros m addr x Hle; [reflexivity|].
  cbn [wbytes length] in *.
  pose proof (u64_range x) as Hx.
  assert (Hu1 : bv_unsigned (addr + 1) = (bv_unsigned addr + 1)%Z)
    by (apply u_add1; lia).
  rewrite IH by lia.
  cbv beta.
  assert (Hne : bv_eqb x addr = false)
    by (unfold bv_eqb; apply Z.eqb_neq; lia).
  rewrite Hne. reflexivity.
Qed.

Lemma rdn_wbytes_disjoint : forall segs bs m (addr a : word) n,
  (bv_unsigned addr + Z.of_nat (length bs) <= bv_unsigned a)%Z ->
  (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
  rdn segs (wbytes m addr bs) a n = rdn segs m a n.
Proof.
  intros segs bs m addr a n Hle Hnw. apply rdn_ext; [exact Hnw|].
  intros x Hx. apply wbytes_above. lia.
Qed.

Lemma wbytes_below : forall bs m (addr x : word),
  (bv_unsigned addr + Z.of_nat (length bs) <= 2^64)%Z ->
  (bv_unsigned x < bv_unsigned addr)%Z ->
  wbytes m addr bs x = m x.
Proof.
  induction bs as [|b rest IH]; intros m addr x Hnw Hlt; [reflexivity|].
  cbn [wbytes length] in *.
  assert (Hne : bv_eqb x addr = false)
    by (unfold bv_eqb; apply Z.eqb_neq; lia).
  destruct rest as [|b' rest'].
  - cbn [wbytes]. rewrite Hne. reflexivity.
  - assert (Hu1 : bv_unsigned (addr + 1) = (bv_unsigned addr + 1)%Z)
      by (apply u_add1; cbn [length] in Hnw; lia).
    rewrite IH by lia.
    cbv beta. rewrite Hne. reflexivity.
Qed.

Lemma rdn_wbytes_below : forall segs bs m (addr a : word) n,
  (bv_unsigned a + Z.of_nat n <= bv_unsigned addr)%Z ->
  (bv_unsigned addr + Z.of_nat (length bs) <= 2^64)%Z ->
  rdn segs (wbytes m addr bs) a n = rdn segs m a n.
Proof.
  intros segs bs m addr a n Hle Hnw.
  pose proof (u64_range addr) as Ha.
  apply rdn_ext; [lia|].
  intros x Hx. apply wbytes_below; [exact Hnw|lia].
Qed.

Lemma rdn_wbytes_out : forall segs bs m (addr a : word) n,
  (bv_unsigned a + Z.of_nat n <= bv_unsigned addr
   \/ bv_unsigned addr + Z.of_nat (length bs) <= bv_unsigned a)%Z ->
  (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
  (bv_unsigned addr + Z.of_nat (length bs) <= 2^64)%Z ->
  rdn segs (wbytes m addr bs) a n = rdn segs m a n.
Proof.
  intros segs bs m addr a n [Hb|Hd] Hnw Hnw'.
  - apply rdn_wbytes_below; [exact Hb | exact Hnw'].
  - apply rdn_wbytes_disjoint; [exact Hd | exact Hnw].
Qed.

Lemma length_Z_to_le_bytes : forall n z, length (Z_to_le_bytes n z) = n.
Proof.
  induction n as [|n IH]; intro z; [reflexivity|].
  cbn [Z_to_le_bytes length]. rewrite IH. reflexivity.
Qed.

Lemma length_N_to_le_bytes : forall n (v : word), length (word_to_le_bytes n v) = n.
Proof. intros. unfold word_to_le_bytes. apply length_Z_to_le_bytes. Qed.

Lemma write_to_mem_wbytes : forall bs (m : word -> option byte) (addr : word),
  write_to_mem m addr bs = wbytes m addr bs.
Proof.
  induction bs as [|b rest IH]; intros m addr; [reflexivity|].
  cbn [write_to_mem wbytes]. apply IH.
Qed.

Lemma step_sd : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ8 rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) 8%nat = true ->
  exists bs, length bs = 8%nat /\
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm)) bs) rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  exists (word_to_le_bytes 8 (getr regs rs2)). split; [reflexivity|].
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hok; rewrite ?bv_eqb0_is_x0 in Hok.
  rewrite b_addsext.
  rewrite Hok; cbv beta iota.
  rewrite write_to_mem_wbytes, b_npc4. reflexivity.
Qed.
Lemma launch_string_base_arith : forall v inp mbase (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned sp
   + Z.of_nat (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp)
                 (in_envp inp))
   + Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                 (in_execfn inp))
   + 8 <= bv_unsigned (ed_top draw))%Z.
Proof.
  intros v inp mbase sp brk draw Hlaunch.
  cbn [entry_launch_ok_va] in Hlaunch.
  destruct Hlaunch as (_ & (_ & _ & Hhi) & _).
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                   (in_execfn inp))) 16 ltac:(lia)).
  lia.
Qed.
Lemma launch_sp_le_ed_top : forall v inp mbase (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned sp <= bv_unsigned (ed_top draw))%Z.
Proof.
  intros v inp mbase sp brk draw Hlaunch.
  pose proof (launch_string_base_arith v inp mbase sp brk draw Hlaunch).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  pose proof (Nat2Z.is_nonneg
    (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp))).
  lia.
Qed.


Lemma stack_max_size_val : stack_max_size = 8388608%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma wrap_mem_below :
  forall v inp mbase ph entry (sp brk : word) draw (addr : word),
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned addr < bv_unsigned sp - stack_max_size)%Z ->
  wrap_mem inp mbase ph entry sp draw addr = None.
Proof.
  intros v inp mbase ph entry sp brk draw addr Hlau Hlt.
  pose proof stack_max_size_val as Hsms.
  pose proof (launch_sp_le_ed_top v inp mbase sp brk draw Hlau) as Htop.
  pose proof (Z.le_max_l (bv_unsigned (ed_top draw) - stack_max_size)
                (bv_unsigned mbase + stack_guard_gap_bytes (in_kernel inp))) as Hmax.
  unfold wrap_mem, stack_to_mem.
  assert (Hsp : Z.leb (bv_unsigned sp) (bv_unsigned addr) = false)
    by (apply Z.leb_gt; lia).
  rewrite Hsp.
  assert (Hgate : Z.leb (stack_window_lo (in_kernel inp) mbase draw)
                        (bv_unsigned addr) = false)
    by (apply Z.leb_gt; unfold stack_window_lo in *; lia).
  rewrite Hgate. reflexivity.
Qed.

Lemma flat_map_app' : forall {A B : Type} (f : A -> list B) l1 l2,
  flat_map f (l1 ++ l2) = flat_map f l1 ++ flat_map f l2.
Proof.
  intros A B f l1 l2. induction l1 as [|x xs IH]; cbn; [reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma skipn_nth : forall {A : Type} (l : list A) k d, (k < length l)%nat ->
  skipn k l = nth k l d :: skipn (S k) l.
Proof.
  induction l as [|x xs IH]; intros k d Hk; [cbn in Hk; lia|].
  destruct k as [|k']; [reflexivity|].
  cbn [skipn nth]. apply IH. cbn in Hk; lia.
Qed.

Lemma flat_map_split : forall {A B : Type} (f : A -> list B) l k d, (k < length l)%nat ->
  flat_map f l = flat_map f (firstn k l) ++ f (nth k l d) ++ flat_map f (skipn (S k) l).
Proof.
  intros A B f l k d Hk.
  rewrite <- (firstn_skipn k l) at 1.
  rewrite flat_map_app'.
  rewrite (skipn_nth l k d Hk). reflexivity.
Qed.

Lemma flat_map_le8_decomp : forall (l : list word) k, (k < length l)%nat ->
  flat_map word_le8 l =
  flat_map word_le8 (firstn k l) ++ word_le8 (nth k l (Z_to_bv 64 0))
    ++ flat_map word_le8 (skipn (S k) l).
Proof. intros l k Hk. apply (flat_map_split word_le8 l k (Z_to_bv 64 0) Hk). Qed.

Lemma flatten_strings_decomp : forall strs k, (k < length strs)%nat ->
  flatten_strings strs =
  flatten_strings (firstn k strs) ++ (nth k strs [] ++ [Z_to_bv 8 0])
    ++ flatten_strings (skipn (S k) strs).
Proof.
  intros strs k Hk.
  apply (flat_map_split (fun s => s ++ [Z_to_bv 8 0]) strs k [] Hk).
Qed.

Lemma total_arg_bytes_cons : forall s l,
  total_arg_bytes_nat (s :: l) = (length s + 1 + total_arg_bytes_nat l)%nat.
Proof. reflexivity. Qed.

Lemma total_arg_bytes_firstn_le : forall k l,
  (total_arg_bytes_nat (firstn k l) <= total_arg_bytes_nat l)%nat.
Proof.
  induction k as [|k IH]; intros l.
  - change (total_arg_bytes_nat (firstn 0 l)) with 0%nat. lia.
  - destruct l as [|s rest]; [cbn; lia|].
    cbn [firstn]. rewrite !total_arg_bytes_cons. specialize (IH rest). lia.
Qed.
Lemma total_arg_bytes_firstn_within : forall (l : list (list byte)) k,
  (k < length l)%nat ->
  (total_arg_bytes_nat (firstn k l) + length (nth k l []) + 1
   <= total_arg_bytes_nat l)%nat.
Proof.
  intros l. induction l as [|s rest IH]; intros k Hk; [cbn in Hk; lia|].
  destruct k as [|k'].
  - cbn [firstn nth]. change (total_arg_bytes_nat []) with 0%nat.
    rewrite total_arg_bytes_cons. lia.
  - cbn [firstn nth]. rewrite !total_arg_bytes_cons.
    specialize (IH k' ltac:(cbn in Hk; lia)). lia.
Qed.


Lemma natN_le : forall n m, (n <= m)%nat -> (N.of_nat n <= N.of_nat m)%N.
Proof. intros n m H. lia. Qed.

Lemma of_nat_131071 : Z.of_nat 131071 = 131071%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma of_nat_2097152 : Z.of_nat 2097152 = 2097152%Z.
Proof. ltac2:(KReplay.run1 (kr_c_CatExec ()) [] "p%1g0000g000JS10g000hg001FS11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11g001kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S12O2g002PQ10g002jg003Jg003ig004FS13g004dg005Bg005`g006>g006\Q13g007:O1O1O1O1O1O1O1O1O1O1Q12O3do").
Qed.
Lemma u_Z2bv_lt : forall z, (0 <= z)%Z -> (z < 2 ^ 64)%Z ->
  bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z H0 H1. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  apply Z.mod_small. lia.
Qed.
Lemma word_add_nat_Z2bv : forall (a : word) (n : nat),
  a + nat_to_word n = Z_to_bv 64 (bv_unsigned a + Z.of_nat n).
Proof.
  intros a n. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zplus_mod_idemp_r.
Qed.
Lemma word_sub_nat : forall (a : word) (n : nat),
  a - nat_to_word n = Z_to_bv 64 (bv_unsigned a - Z.of_nat n).
Proof.
  intros a n. apply bv_eq. unfold nat_to_word.
  rewrite bv_sub_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.


Definition cat_struct_size (av ev : list (list byte)) : nat :=
  (8 * block_items av ev)%nat.

Definition cat_string_base (top : word) (av ev : list (list byte))
    (execfn : list byte) : word :=
  string_base_addr top av ev execfn.

Definition cat_env_base (top : word) (av ev : list (list byte))
    (execfn : list byte) : word :=
  cat_string_base top av ev execfn + nat_to_word (total_arg_bytes_nat av).

Definition cat_argv_ptr (top : word) (av ev : list (list byte))
    (execfn : list byte) (k : nat) : word :=
  nth k (fst (string_addrs (cat_string_base top av ev execfn) av)) (Z_to_bv 64 0).
Definition cat_string_off (rseq : bool) (sp top : word)
    (av ev : list (list byte)) (execfn : list byte) : nat :=
  (block_head_size rseq av ev + block_pad_len rseq sp top av ev execfn)%nat.


Lemma nth_string_addrs : forall strs (base : word) k, (k < length strs)%nat ->
  nth k (fst (string_addrs base strs)) (Z_to_bv 64 0)
  = base + nat_to_word (total_arg_bytes_nat (firstn k strs)).
Proof.
  induction strs as [|s rest IH]; intros base k Hk; [cbn in Hk; lia|].
  rewrite string_addrs_fst_structure.
  destruct k as [|k'].
  - cbn [nth firstn]. change (total_arg_bytes_nat []) with 0%nat.
    rewrite word_add_0. reflexivity.
  - cbn [nth]. rewrite (IH (base + len_word s + 1) k' ltac:(cbn in Hk; lia)).
    cbn [firstn]. rewrite total_arg_bytes_cons.
    rewrite len_word_nat, word1_nat, !nat_to_word_add_merge.
    f_equal. f_equal. lia.
Qed.

Lemma cat_argv_ptr_offset : forall top av ev execfn k, (k < length av)%nat ->
  cat_argv_ptr top av ev execfn k
  = cat_string_base top av ev execfn
    + nat_to_word (total_arg_bytes_nat (firstn k av)).
Proof. intros. unfold cat_argv_ptr. apply nth_string_addrs. assumption. Qed.
Lemma u_cat_string_base : forall v inp mbase (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  bv_unsigned (cat_string_base (ed_top draw) (in_argv inp) (in_envp inp)
                 (in_execfn inp))
  = (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                   (in_execfn inp)))%Z.
Proof.
  intros v inp mbase sp brk draw Hlaunch.
  pose proof (launch_string_base_arith v inp mbase sp brk draw Hlaunch) as HA.
  pose proof (u64_range sp). pose proof (u64_range (ed_top draw)).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  unfold cat_string_base, string_base_addr. rewrite word_sub_nat.
  assert (Hz : (0 <= bv_unsigned (ed_top draw)
                     - Z.of_nat (8 + launch_string_bytes (in_argv inp)
                                       (in_envp inp) (in_execfn inp))
                < 2 ^ 64)%Z).
  { rewrite Nat2Z.inj_add. change (Z.of_nat 8) with 8%Z. lia. }
  rewrite (u_Z2bv_lt _ (proj1 Hz) (proj2 Hz)).
  rewrite Nat2Z.inj_add. change (Z.of_nat 8) with 8%Z. lia.
Qed.
Lemma cat_string_base_offset : forall v inp mbase (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  cat_string_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp)
  = sp + nat_to_word (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
                        (in_argv inp) (in_envp inp) (in_execfn inp)).
Proof.
  intros v inp mbase sp brk draw Hlaunch.
  pose proof (launch_string_base_arith v inp mbase sp brk draw Hlaunch) as HA.
  pose proof (u_cat_string_base v inp mbase sp brk draw Hlaunch) as Hu.
  pose proof (u64_range sp). pose proof (u64_range (ed_top draw)).
  apply bv_eq. rewrite Hu, word_add_nat_Z2bv.
  unfold cat_string_off, block_pad_len.
  rewrite u_Z2bv_lt
    by (rewrite Nat2Z.inj_add; rewrite Z2Nat.id by lia; lia).
  rewrite Nat2Z.inj_add. rewrite Z2Nat.id by lia. lia.
Qed.


Definition cat_struct_prefix (top : word) (av ev : list (list byte))
    (execfn : list byte) : list byte :=
  word_le8 (len_word av)
  ++ flat_map word_le8 (fst (string_addrs (cat_string_base top av ev execfn) av))
  ++ word_le8 (Z_to_bv 64 0)
  ++ flat_map word_le8 (fst (string_addrs (cat_env_base top av ev execfn) ev))
  ++ word_le8 (Z_to_bv 64 0).

Lemma length_cat_struct_prefix : forall top av ev execfn,
  length (cat_struct_prefix top av ev execfn) = cat_struct_size av ev.
Proof.
  intros top av ev execfn.
  unfold cat_struct_prefix, cat_struct_size, block_items.
  rewrite !length_app, !length_flat_map_le8, !length_string_addrs_fst,
    !length_n_to_le_8.
  lia.
Qed.
Definition cat_block_head (la : LaunchAuxv) (ph : PhdrInfo)
    (entry sp top : word) (av ev : list (list byte)) (execfn : list byte)
    (uid gid hw : word) (draw : EntryDraw) : list byte :=
  block_below_random la ph entry sp top av ev execfn uid gid hw
  ++ at_random_bytes (ed_random draw)
  ++ repeat (Z_to_bv 8 0) (block_pad_len (la_rseq la) sp top av ev execfn).
Lemma length_cat_block_head :
  forall la ph entry sp top av ev execfn uid gid hw draw,
  length (cat_block_head la ph entry sp top av ev execfn uid gid hw draw)
  = cat_string_off (la_rseq la) sp top av ev execfn.
Proof.
  intros la ph entry sp top av ev execfn uid gid hw draw.
  unfold cat_block_head, block_below_random, cat_string_off. cbv zeta.
  rewrite (string_addrs_pair av). cbv beta iota.
  rewrite (string_addrs_pair ev). cbv beta iota.
  rewrite !length_app, !repeat_length, !length_flat_map_le8,
    !length_string_addrs_fst, length_auxv_bytes, length_at_random_bytes,
    !length_n_to_le_8.
  unfold block_head_size, block_items. lia.
Qed.


Lemma bsb_argv_prefix : forall inp mbase ph entry (sp : word) draw, exists tail,
  entry_stack_image inp mbase ph entry sp draw =
    word_le8 (len_word (in_argv inp))
    ++ flat_map word_le8
         (fst (string_addrs
                 (cat_string_base (ed_top draw) (in_argv inp) (in_envp inp)
                    (in_execfn inp))
                 (in_argv inp)))
    ++ tail.
Proof.
  intros inp mbase ph entry sp draw.
  rewrite entry_stack_image_block.
  unfold build_stack_bytes, cat_string_base. cbv zeta.
  rewrite (string_addrs_pair (in_argv inp)). cbv beta iota.
  rewrite (string_addrs_pair (in_envp inp)). cbv beta iota.
  eexists. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma bsb_ptr_k : forall inp mbase ph entry (sp : word) draw k,
  (k < length (in_argv inp))%nat -> exists post,
  entry_stack_image inp mbase ph entry sp draw =
    (word_le8 (len_word (in_argv inp))
      ++ flat_map word_le8
           (firstn k (fst (string_addrs
                             (cat_string_base (ed_top draw) (in_argv inp)
                                (in_envp inp) (in_execfn inp))
                             (in_argv inp)))))
    ++ word_le8 (nth k (fst (string_addrs
                               (cat_string_base (ed_top draw) (in_argv inp)
                                  (in_envp inp) (in_execfn inp))
                               (in_argv inp))) (Z_to_bv 64 0))
    ++ post.
Proof.
  intros inp mbase ph entry sp draw k Hk.
  destruct (bsb_argv_prefix inp mbase ph entry sp draw) as [tail E].
  assert (Hk' : (k < length (fst (string_addrs
                   (cat_string_base (ed_top draw) (in_argv inp) (in_envp inp)
                      (in_execfn inp)) (in_argv inp))))%nat)
    by (rewrite length_string_addrs_fst; exact Hk).
  rewrite (flat_map_le8_decomp _ k Hk') in E.
  eexists. rewrite E. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma read_argv_ptr_k : forall segs inp mbase ph entry (sp : word) draw k,
  (k < length (in_argv inp))%nat ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (sp + nat_to_word (8 + 8 * k)) 8%nat
  = Some (word_le8 (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
                      (in_execfn inp) k)).
Proof.
  intros segs inp mbase ph entry sp draw k Hk Hnw.
  destruct (bsb_ptr_k inp mbase ph entry sp draw k Hk) as [post E].
  pose proof (read_at_offset_image segs inp mbase ph entry sp draw
    (word_le8 (len_word (in_argv inp))
      ++ flat_map word_le8
           (firstn k (fst (string_addrs
                             (cat_string_base (ed_top draw) (in_argv inp)
                                (in_envp inp) (in_execfn inp))
                             (in_argv inp)))))
    (word_le8 (nth k (fst (string_addrs
                             (cat_string_base (ed_top draw) (in_argv inp)
                                (in_envp inp) (in_execfn inp))
                             (in_argv inp))) (Z_to_bv 64 0)))
    post 8%nat E (length_n_to_le_8 _) Hnw) as H'.
  assert (Hlen : length (word_le8 (len_word (in_argv inp))
      ++ flat_map word_le8
           (firstn k (fst (string_addrs
                             (cat_string_base (ed_top draw) (in_argv inp)
                                (in_envp inp) (in_execfn inp))
                             (in_argv inp)))))
    = (8 + 8 * k)%nat).
  { rewrite length_app, length_n_to_le_8, length_flat_map_le8, firstn_length_le;
      [reflexivity | rewrite length_string_addrs_fst; lia]. }
  rewrite Hlen in H'.
  rewrite H'. unfold cat_argv_ptr. reflexivity.
Qed.

Lemma bsb_strings_split : forall inp mbase ph entry (sp : word) draw, exists tail,
  entry_stack_image inp mbase ph entry sp draw
  = cat_block_head (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
      (in_argv inp) (in_envp inp) (in_execfn inp)
      (in_uid inp) (in_gid inp) (in_hwcap inp) draw
    ++ flatten_strings (in_argv inp) ++ tail.
Proof.
  intros inp mbase ph entry sp draw.
  rewrite entry_stack_image_block, build_stack_bytes_split_random.
  unfold cat_block_head, block_above_random.
  eexists. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma bsb_byte_k : forall inp mbase ph entry (sp : word) draw k,
  (k < length (in_argv inp))%nat -> exists pre post,
  entry_stack_image inp mbase ph entry sp draw
  = pre ++ (nth k (in_argv inp) [] ++ [Z_to_bv 8 0]) ++ post
  /\ length pre
     = (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
          (in_argv inp) (in_envp inp) (in_execfn inp)
        + total_arg_bytes_nat (firstn k (in_argv inp)))%nat.
Proof.
  intros inp mbase ph entry sp draw k Hk.
  destruct (bsb_strings_split inp mbase ph entry sp draw) as [tail E].
  rewrite (flatten_strings_decomp (in_argv inp) k Hk) in E.
  exists (cat_block_head (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
            (in_argv inp) (in_envp inp) (in_execfn inp)
            (in_uid inp) (in_gid inp) (in_hwcap inp) draw
          ++ flatten_strings (firstn k (in_argv inp))).
  eexists.
  split.
  - rewrite E. rewrite <- !app_assoc. reflexivity.
  - rewrite length_app, length_cat_block_head, length_flatten_strings.
    reflexivity.
Qed.

Lemma read_argv_byte_k :
  forall v segs inp mbase ph entry (sp brk : word) draw k j,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (k < length (in_argv inp))%nat ->
  (j <= length (nth k (in_argv inp) []))%nat ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) k
       + nat_to_word j) 1%nat
  = Some [nth j (nth k (in_argv inp) [] ++ [Z_to_bv 8 0]) (Z_to_bv 8 0)].
Proof.
  intros v segs inp mbase ph entry sp brk draw k j Hlaunch Hk Hj.
  pose proof (entry_stack_image_no_wrap v inp mbase ph entry sp brk draw Hlaunch)
    as Hnw.
  destruct (bsb_byte_k inp mbase ph entry sp draw k Hk) as [pre [post [E Hlen]]].
  pose proof (read_byte_at_image segs inp mbase ph entry sp draw
    pre (nth k (in_argv inp) [] ++ [Z_to_bv 8 0]) post j E) as H'.
  rewrite Hlen in H'.
  replace (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
             (in_execfn inp) k + nat_to_word j)
    with (sp + nat_to_word
                 (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
                    (in_argv inp) (in_envp inp) (in_execfn inp)
                  + total_arg_bytes_nat (firstn k (in_argv inp)) + j)).
  2:{ rewrite (cat_argv_ptr_offset _ _ _ _ k Hk),
        (cat_string_base_offset v inp mbase sp brk draw Hlaunch).
      rewrite !nat_to_word_add_merge. f_equal. f_equal. lia. }
  apply H'; [rewrite length_app; cbn [length]; lia | exact Hnw].
Qed.

Lemma read_argv_str_k :
  forall v segs inp mbase ph entry (sp brk : word) draw k,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (k < length (in_argv inp))%nat ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) k)
      (length (nth k (in_argv inp) []))
  = Some (nth k (in_argv inp) []).
Proof.
  intros v segs inp mbase ph entry sp brk draw k Hlaunch Hk.
  pose proof (entry_stack_image_no_wrap v inp mbase ph entry sp brk draw Hlaunch)
    as Hnw.
  destruct (bsb_byte_k inp mbase ph entry sp draw k Hk) as [pre [post [E Hlen]]].
  pose proof (read_at_offset_image segs inp mbase ph entry sp draw
    pre (nth k (in_argv inp) []) ([Z_to_bv 8 0] ++ post)
    (length (nth k (in_argv inp) []))) as H.
  rewrite Hlen in H.
  replace (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
             (in_execfn inp) k)
    with (sp + nat_to_word
                 (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
                    (in_argv inp) (in_envp inp) (in_execfn inp)
                  + total_arg_bytes_nat (firstn k (in_argv inp)))).
  2:{ rewrite (cat_argv_ptr_offset _ _ _ _ k Hk),
        (cat_string_base_offset v inp mbase sp brk draw Hlaunch).
      rewrite nat_to_word_add_merge. reflexivity. }
  apply H; [ | reflexivity | exact Hnw].
  rewrite E. rewrite <- !app_assoc. reflexivity.
Qed.

Definition byte_at (s : list byte) (k : nat) : byte :=
  nth k (s ++ [Z_to_bv 8 0]) (Z_to_bv 8 0).

Lemma nth_lt_byte_at : forall s j, (j < length s)%nat ->
  byte_at s j = nth j s (Z_to_bv 8 0).
Proof. intros s j Hj. unfold byte_at. apply app_nth1. exact Hj. Qed.

Lemma byte_at_len : forall s, byte_at s (length s) = Z_to_bv 8 0.
Proof.
  intros s. unfold byte_at. rewrite app_nth2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma byte_at_nz : forall s j, ~ In (Z_to_bv 8 0) s -> (j < length s)%nat ->
  byte_at s j <> Z_to_bv 8 0.
Proof.
  intros s j Hnz Hj Hc.
  apply Hnz. rewrite <- Hc. rewrite nth_lt_byte_at by exact Hj.
  apply nth_In. exact Hj.
Qed.

Lemma byte_at_bound : forall s j, (bv_unsigned (byte_at s j) < 256)%Z.
Proof. intros s j. unfold byte_at. apply nth_app0_bound. Qed.

Lemma valid_argv_len : forall av, valid_argv av ->
  (Z.of_nat (length av) <= 1024)%Z.
Proof. intros av [Hlen _]. lia. Qed.

Lemma valid_argv_nonempty : forall av, valid_argv av -> (1 <= length av)%nat.
Proof. intros av [Hlen _]. lia. Qed.

Lemma valid_argv_str_len : forall av k, valid_argv av -> (k < length av)%nat ->
  (Z.of_nat (length (nth k av [])) <= 131071)%Z.
Proof.
  intros av k [_ [_ [Hstr _]]] Hk.
  rewrite Forall_forall in Hstr.
  specialize (Hstr _ (nth_In av [] Hk)). exact Hstr.
Qed.

Lemma valid_argv_str_nz : forall av k, valid_argv av -> (k < length av)%nat ->
  ~ In (Z_to_bv 8 0) (nth k av []).
Proof.
  intros av k [_ [_ [_ [Hnz _]]]] Hk.
  rewrite Forall_forall in Hnz. apply Hnz. apply nth_In. exact Hk.
Qed.

Lemma valid_argv_str_plain : forall av k, valid_argv av ->
  (S k < length av)%nat ->
  path_eqb (nth (S k) av []) dot_path = false ->
  openat_plain_name (nth (S k) av []) = true.
Proof.
  intros av k [_ [_ [_ [_ Hpl]]]] Hk Hdot.
  assert (Hnth : nth (S k) av [] = nth k (tl av) []).
  { destruct av as [|a av']; [cbn in Hk; lia | reflexivity]. }
  assert (Hk' : (k < length (tl av))%nat).
  { destruct av as [|a av']; cbn in *; lia. }
  rewrite Forall_forall in Hpl.
  destruct (Hpl _ (nth_In (tl av) [] Hk')) as [Hsl Hdd].
  rewrite Hnth in Hdot |- *.
  unfold openat_plain_name, path_is_dirref.
  rewrite Hdot, Hsl, Hdd. reflexivity.
Qed.

Lemma valid_argv_str_bytes : forall av k, valid_argv av -> (k < length av)%nat ->
  Forall (fun b : byte => (bv_unsigned b < 256)%Z) (nth k av []).
Proof.
  intros av k _ _. apply Forall_forall. intros b _. apply u8_range.
Qed.

Lemma v_addi_pred : forall x : word, v_addi (x + 1) (-1) = x.
Proof.
  intro x. apply bv_eq. unfold v_addi.
  rewrite Z_to_bv_unsigned, bv_add_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite bv_wrap_add_idemp_l.
  replace (bv_unsigned x + 1 + -1)%Z with (bv_unsigned x) by lia.
  apply bv_wrap_bv_unsigned.
Qed.

Definition pend (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte)
    : machine_state :=
  {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some (Z_to_bv 64 64);
     ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}.

Lemma adv_set : forall regs pc sv mem rom v,
  advance_past_svc (set_gpr0
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := sv; ms_resv := None; ms_fcsr := fp_csr;
       ms_mem := mem; ms_rom := rom |} v)
  = mkst (regupd regs 10 v) (v_addi pc 4) mem rom.
Proof.
  intros regs pc sv mem rom v.
  unfold advance_past_svc, set_gpr0, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom].
  unfold mkst, regupd.
  rewrite b_npc4. reflexivity.
Qed.

End WithFP.
