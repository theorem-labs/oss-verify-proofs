(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M5D.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 1955 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 7 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A F_mm_syscalls.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocHINV OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_mm_syscalls.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.F_malloc_bigw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS MallocKit_A3 ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ASlot_M5D () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:get_strideC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling03SMG6sm_recC47Corelib4Init5Logic8eq_ind_rI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<get_meta_recC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8put_metaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc?m_set_sizeclassC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc>m_set_freeableK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc>m_set_last_idxC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9m_set_memK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_set_freedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9mask_uptoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_set_availC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9set_usageC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5usageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9hdr_havocI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta01K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega6VarMap1t01C47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4UNITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:size_classC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_last_idxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8m_maplenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;m_sizeclassC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_W14=rec_hdr_havocC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A2<MallocKit_AB=rec_set_usageC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A2<MallocKit_ABEget_meta_rec_put_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9put_groupC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_W14=rec_put_groupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8upd_metaI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C35stdpp4base6lookupI47Corelib7Numbers7BinNums1N00I35stdpp4gmap4gmap00C35stdpp9decidable;prod_eq_decC45stdpp7numbers1N6eq_decC45stdpp7numbers1Z6eq_decC35stdpp9countable>prod_countableC35stdpp9countable;N_countableC35stdpp9countable;Z_countableC35stdpp4gmap;gmap_lookupK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_slotsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9add_slotsC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aaddC47Corelib4Init5Logic3notI47Corelib4Init5Logic2or00I47Corelib4Init5Logic2ex00C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling0@add_slots_first'K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:set_activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_set_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_availC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5r_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep9meta_slotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep@size_class_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;round_up_pgC56Stdlib6ZArith6BinInt1Z3oppK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr06K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib6ZArith4Zdiv:Z_mod_multC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling06sm_recK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM9sm_strideC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM9sm_rec_mtC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic3and01K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00K46Stdlib9micromega=RingMicromega5Psatz01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7slot_ok00C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling0@mask_upto_range'C56Stdlib6ZArith6BinInt1Z=sub_le_mono_rC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7slot_ok01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5m_memI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6region00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9s_regionsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6shadow00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_shadowI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4ghdr00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_groupsC35stdpp4base6insertC35stdpp8fin_maps:map_insertC35stdpp4gmapBgmap_partial_alterK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4ghdr01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4area00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_areasC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6s_tickC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:s_next_ridC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:s_reservedI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8brkstate00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5c_brkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc3ctxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc>c_mmap_counterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc@c_free_meta_headC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM7sm_projC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM?sm_stride_mod16C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM=sm_groups_ridK47Corelib4Init5Logic2or01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7cellval00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9cell_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:get_shadowK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7cellval01C56Stdlib6ZArith6BinInt1Z3ltbK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7cellval02C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM<sm_cell_readC56Stdlib6ZArith6BinInt1Z3divC46Stdlib6ZArith4Zdiv:Z_div_multC56Stdlib6ZArith6BinInt1Z2gtK46Stdlib9micromega=RingMicromega3Op206C56Stdlib6ZArith6BinInt1Z8mul_commC56Stdlib6ZArith6BinInt1Z7add_0_lC56Stdlib6ZArith6BinInt1Z7mul_0_rC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM8sm_slot0C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P<WithCeiling02SM<sm_meta_slotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7m_freedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_freeableK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp7az_metaC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega5Tauto8GFormula01C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST9szc_rangeC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST6nt_stWC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep<ticks_ok_wr8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep8ticks_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc3wr8C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6shiftlC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling0>ticks_ok_same2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<m_set_maplenC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z3lorK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc2IBC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling0Gcell_read_wr8_same_landC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundK47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling0Dcell_read_wr8_other'C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling0?shadow_put_metaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9zero_hdrsC56Stdlib6ZArith6BinInt1Z6to_natC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling0Bzh_cell_read_otherC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST6nt_stTC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST9slot_geomI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5rkind00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6r_kindK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5rkind03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7r_cellsC56Stdlib6NArith6BinNat1N2ltC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST8ntT_projI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4mctx00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5s_ctxC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocKit_A2<MallocKit_ABDmeta_slot_same_areasC35stdpp4base6decideC35stdpp4base:decide_relC47Corelib4Init5Logic9False_indC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST7ntT_recC56Stdlib6ZArith6BinInt1Z4of_NC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat3N2Z7inj_iffC56Stdlib6ZArith4Znat3N2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST7X_mod16C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST?ntT_cells_otherC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST:nt_writtenC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST<nt_tail_hypsC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST:ntF_strideC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P@mask_upto_range'C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P8smg_projC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_W148st_modelC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P6sm_recC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NEST:ntF_rec_mtC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P>smg_groups_invK47Corelib4Init5Logic2or02C56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_lC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NESTBntT_cell_read_zeroC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NESTCntF_cell_read_otherC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P9smg_slot0C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P=smg_meta_slotC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9Malloc_fp;grp_hdr_covC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NESTCntT_cell_read_otherC<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M5P<WithCeiling04NESTAntT_cell_read_hdrC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9ASlot_M5D9ASlot_M4P?smg_grp_hdr_covC56Stdlib6ZArith6BinInt1Z7add_0_rC56Stdlib6ZArith6BinInt1Z7div_posI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6mstate00".

Module ASlot_W12.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Section STC.
Variables (szc cnt : Z).
Hypothesis SZC : 1 <= szc <= 8191.
Hypothesis CR : 1 <= cnt <= 32.
Hypothesis SMALL : szc * 16 * cnt + 16 <= 2048.
Let n' := szc * 16 * cnt + 12.
Let j := size_to_class n'.

Lemma stc_q_eq : j = stc_q (szc * cnt).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold j, n'. rewrite size_to_class_q by nia. f_equal. Z.div_mod_to_equations. nia.
Qed.
End STC.
End WithCeiling0.
End ASlot_W12.


Module ASlot_W13.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W12.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Section ENF.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx j : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P := B + 16 + stride * idx.
Let N := UNIT * size_class j - IB.
Hypothesis UA : unk_agree st o m1.
Hypothesis J : 0 <= j < 48.
Hypothesis HA : active st j = Some g.
Hypothesis MSL : meta_slot st g.
Hypothesis MW : mw_ok mr.
Hypothesis SCg : m_sizeclass mr = j.
Hypothesis STR : stride = UNIT * size_class j.
Hypothesis SO : slot_ok st g b r idx N.
Hypothesis TK : ticks_ok st.

Lemma enf_facts : m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b mod 16 = 0
  /\ 0 <= idx <= m_last_idx mr /\ m_last_idx mr < 32
  /\ snd b + 16 + stride * (m_last_idx mr + 1) <= round_up_pg (r_len r) /\ 16 <= stride /\ stride mod 16 = 0
  /\ (forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b -> snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b')
  /\ cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0
  /\ (forall off, 0 <= off -> 16 * off + N + 4 <= stride -> (stride * idx + 16 * off) / 16 < 65536).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0 NS NOGRP HDR0 Q16 SSL MSL' AVr FRr FBr MPL SCr].
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, NOGRP, HDR0, Q16 |- *. fold stride in SPAN, S16, SMOD, NOGRP, HDR0, Q16 |- *.
  repeat (split; [assumption|]). exact Q16.
Qed.

Definition enf0_st : mstate :=
  wr8 (fst b, snd b + (16 + stride * idx) + -3) (Z.land idx 31 + Z.shiftl 0 5)
    (wr8 (fst b, snd b + (16 + stride * idx) + -3) idx
      (wr16 (fst b, snd b + (16 + stride * idx) + -2) ((snd b + (16 + stride * idx) - (snd b + 16)) / 16) st)).

Lemma enf0_st_eq : fst (enframe_at st g idx N 0) = enf0_st /\ snd (enframe_at st g idx N 0) = (fst b, snd b + (16 + stride * idx)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof enf_facts as (Hmem & _).
  assert (STN : stride = N + 4) by (rewrite STR; unfold N, UNIT, IB; lia).
  unfold enframe_at. change (get_meta_rec st g) with mr. rewrite Hmem. cbn [default from_option id]. fold stride.
  change (negb (0 =? 0)) with false. cbv iota beta. unfold aadd. cbn [fst snd].
  unfold set_size. cbn [fst snd].
  replace (snd b + (UNIT + stride * idx) + (stride - IB) - (snd b + (UNIT + stride * idx)) - N) with 0 by (unfold UNIT, IB; lia).
  cbn [Z.eqb negb Z.leb]. unfold enf0_st, UNIT. split; reflexivity.
Qed.

Lemma meta_word_mod4096 r0 : mw_ok r0 -> meta_word r0 mod 4096 = meta_word (m_set_maplen 0 r0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (LI & FB & SC & ML). unfold meta_word. cbn [m_last_idx m_freeable m_sizeclass m_maplen m_set_maplen].
  rewrite Z.land_0_l. Z.div_mod_to_equations. lia.
Qed.


Definition pp : aptr := (fst b, snd b + (16 + stride * idx)).
End ENF.
End WithCeiling0.
End ASlot_W13.


Module ASlot_W14.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SysStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SFModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.F_malloc_bigw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.




From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma land_high_low x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.land (x * 2^k) y = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx Hk Hy. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n k) as [LT|GE].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit y n) with false; [apply Bool.andb_false_r|].
    symmetry. destruct (Z.eq_dec y 0) as [->|NZ]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ k); [|lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lor_shl_small x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor (x * 2^k) y = x * 2^k + y.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply lor_disjoint_add. apply land_high_low; assumption. Qed.

Lemma lor_small_shl x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor y (x * 2^k) = x * 2^k + y.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite Z.lor_comm. apply lor_shl_small; assumption. Qed.

Lemma land_pg_mask q : 0 <= q < 2^52 -> Z.land (4096 * q) 18446744073709547520 = 4096 * q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hq. replace (4096 * q) with (Z.shiftl q 12) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  change 18446744073709547520 with (Z.shiftl (Z.ones 52) 12).
  rewrite <- Z.shiftl_land. rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma hdr_byte_facts x ai : 0 <= x < 256 -> 0 <= ai < 32 ->
  0 <= Z.lor (Z.land x 18446744073709551584) ai < 256 /\ Z.land (Z.lor (Z.land x 18446744073709551584) ai) 31 = ai.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx Hai.
  assert (E : Z.land x 18446744073709551584 = Z.land x 224).
  { replace x with (Z.land x 255) at 1 by (change 255 with (Z.ones 8); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    rewrite <- !Z.land_assoc. reflexivity. }
  rewrite E. pose proof (land_upper x 224 ltac:(lia) ltac:(lia)).
  split.
  - change 256 with (2^8). apply lor_lt_pow2; lia.
  - rewrite Z.land_lor_distr_l. rewrite <- Z.land_assoc. change (Z.land 224 31) with 0. rewrite Z.land_0_r. rewrite Z.lor_0_l.
    change 31 with (Z.ones 5). rewrite Z.land_ones, Z.mod_small by lia. reflexivity.
Qed.


Lemma sllw2_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (i mod 32))) = wz (sxv (2 ^ (i + 1))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hi. rewrite Z.mod_small by lia. change 2 with (2^1) at 1. rewrite Z.shiftl_mul_pow2, <- Z.pow_add_r by lia.
  replace (1 + i) with (i + 1) by lia. unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.


Lemma cell_read_hdr_havoc_old : forall st b o,
  snd b mod 16 = 0 -> 0 <= o < 12 ->
  (forall v t, (r_cells (get_shadow st (fst b))) !! (snd b + o) = Some (v, t) -> (t < s_tick st)%N) ->
  exists h, cell_read (get_shadow (hdr_havoc b st) (fst b)) (snd b + o) = Unknown h.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st b o B16 Ho OLD. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  replace ((snd b + o) / 16) with (snd b / 16) by (Z.div_mod_to_equations; lia).
  rewrite lookup_insert_eq. cbn [default from_option id].
  replace ((snd b + o) mod 16) with o by (Z.div_mod_to_equations; lia).
  unfold hav_add. unfold stale. cbn [existsb fst snd].
  replace (o <? 12) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  destruct (r_cells (get_shadow st (fst b)) !! (snd b + o)) as [[v t]|] eqn:E.
  - specialize (OLD v t eq_refl). replace (t <? s_tick st)%N with true by (symmetry; apply N.ltb_lt; exact OLD).
    cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
  - cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
Qed.



Section TAIL.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr) (r : region).
Let G := conc stT mt.
Let P := conc stT p.
Let AV := mask_upto ai.
Let FR := mask_upto (cnt - 1) - mask_upto ai.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml < 2^52.
Hypothesis MST : meta_slot stT mt.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis Hr : (s_regions stT) !! (fst p) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis P0 : 0 <= snd p.
Hypothesis P16 : snd p mod 16 = 0.
Hypothesis PEND : snd p + 16 <= round_up_pg (r_len r).
Hypothesis GNONE : (s_groups stT) !! p = None.
Hypothesis NOGRP : forall b' gh, (s_groups stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b'.
Hypothesis OLD12 : forall o v t, snd p <= o < snd p + 12 ->
  (r_cells (get_shadow stT (fst p))) !! o = Some (v, t) -> (t < s_tick stT)%N.
Hypothesis UR : 0 <= usage stT sc < 2^60.
Hypothesis ACT : active stT sc = None.
Hypothesis TK : ticks_ok stT.


Definition stA : mstate := hdr_havoc p stT.
Definition stB : mstate := set_usage sc (usage stT sc + cnt) stA.
Definition recA : meta := mkMeta None None (Some p) AV FR 0 0 0 ml.
Definition stC : mstate := put_meta mt recA stB.
Definition stD : mstate := put_group p (Some mt) ai stC.
Definition recF : meta := mkMeta (Some mt) (Some mt) (Some p) (AV - 1) FR (cnt - 1) 1 sc ml.
Definition stE : mstate := put_meta mt recF stD.
Definition stFin : mstate := set_active sc (Some mt) stE.


Definition st_model : mstate :=
  let st := hdr_havoc p stT in
  let st1 := set_usage sc (usage st sc + cnt) st in
  let avail := mask_upto ai in
  let freed := mask_upto (cnt - 1) - avail in
  let st2 := upd_meta mt (fun r =>
               m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
               (m_set_mem (Some p) (m_set_freed freed (m_set_avail avail r)))))) st1 in
  let st3 := put_group p (Some mt) ai st2 in
  let st4 := add_slots mt p (get_stride (get_meta_rec st3 mt)) cnt st3 in
  let st5 := upd_meta mt (fun r => m_set_avail (m_avail r - 1) r) st4 in
  let st6 := upd_meta mt (fun r => m_set_prev (Some mt) (m_set_next (Some mt) r)) st5 in
  set_active sc (Some mt) st6.

Lemma mask_upto_range k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

Lemma AV_FR_range : 1 <= AV < 2^32 /\ 0 <= FR < 2^32 /\ 0 <= AV - 1 < 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (mask_upto_range ai ltac:(lia)) as [A1 A2]. pose proof (mask_upto_range (cnt - 1) ltac:(lia)) as [C1 C2].
  assert (mask_upto ai <= mask_upto (cnt - 1)).
  { unfold mask_upto. apply Z.sub_le_mono_r. apply Z.pow_le_mono_r; lia. }
  unfold AV, FR. lia.
Qed.

Lemma rec_set_slots st v q : get_meta_rec (set_slots v st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_put_group st b g a q : get_meta_rec (put_group b g a st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_hdr_havoc st b q : get_meta_rec (hdr_havoc b st) q = get_meta_rec st q. Proof. reflexivity. Qed.

Lemma st_model_eq_rec q : get_meta_rec st_model q = get_meta_rec stFin q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold st_model, stFin, stE, stD, stC, stB, stA. cbv zeta. unfold upd_meta, add_slots.
  rewrite !rec_set_active.
  destruct (decide (q = mt)) as [->|NE].
  - rewrite !get_meta_rec_put_same, rec_set_slots, rec_put_group, get_meta_rec_put_same, rec_set_usage, rec_hdr_havoc, REC.
    unfold recF. cbv [m_set_prev m_set_next m_set_avail m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen].
    replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    replace (Z.land sc 63) with sc by (change 63 with (Z.ones 6); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    change (Z.land 1 1) with 1. reflexivity.
  - rewrite !get_meta_rec_put_other, rec_set_slots, !rec_put_group, !get_meta_rec_put_other by congruence. reflexivity.
Qed.
End TAIL.
End WithCeiling0.
End ASlot_W14.


Module ASlot_W18.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SysStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SFModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition as_fm_link (st0 : mstate) (g head : aptr) : mstate :=
  let hprev := m_prev (get_meta_rec st0 head) in
  let st1 := upd_meta g (fun r => m_set_prev hprev (m_set_next (Some head) r)) st0 in
  let st2 := match hprev with Some pv => upd_meta pv (m_set_next (Some g)) st1 | None => st1 end in
  upd_meta head (m_set_prev (Some g)) st2.

Definition as_fm_single (st0 : mstate) (h : lhead) (g : aptr) : mstate :=
  set_head h (Some g) (upd_meta g (fun r => m_set_prev (Some g) (m_set_next (Some g) r)) st0).

Definition as_queue_st (h : lhead) (g : aptr) (st0 : mstate) : mstate :=
  match get_head st0 h with
  | Some head => as_fm_link st0 g head
  | None => as_fm_single st0 h g
  end.

Lemma as_queue_eq : forall R h g st0 (k : mstate -> Malloc.M R) (bail : Malloc.M R),
  m_next (get_meta_rec st0 g) = None -> m_prev (get_meta_rec st0 g) = None ->
  queue h g st0 k bail = k (as_queue_st h g st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros R h g st0 k bail Hn Hp. unfold queue, guard. rewrite Hn, Hp. cbn [optr_eqb].
  unfold as_queue_st, as_fm_link, as_fm_single. destruct (get_head st0 h); reflexivity.
Qed.

Definition as_fm_st (st : mstate) (g : aptr) : mstate := as_queue_st LFree g (put_meta g meta0 st).

Lemma as_free_meta_eq : forall R st g (k : mstate -> Malloc.M R) (bail : Malloc.M R), free_meta g st k bail = k (as_fm_st st g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold free_meta, as_fm_st. apply as_queue_eq; rewrite get_meta_rec_put_same; reflexivity.
Qed.

Lemma outside_In W x lo hi : outside W x -> In (lo, hi) W -> ~ (lo <= x < hi).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction W as [|[a b] W IH]; cbn; intros HO HI; [destruct HI|].
  destruct HI as [E|HI]; [inversion E; subst; tauto|]. apply IH; tauto.
Qed.



Section FAILM.
Variables (st : mstate) (mt : aptr).
Let G := conc st mt.
Hypothesis MST : meta_slot st mt.

Hypothesis FL : forall h, c_free_meta_head (ctx st) = Some h ->
  meta_slot st h /\ h <> mt /\ exists p, m_prev (get_meta_rec st h) = Some p /\ meta_slot st p /\ p <> mt.
End FAILM.
End WithCeiling0.
End ASlot_W18.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.

Module ASlot_M0.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocHINV OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS MallocKit_A3 ASlot_W0 ASlot_W9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W18 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I.
Import ListNotations.
Local Open Scope Z_scope.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition links_only (r r' : meta) : Prop :=
  m_mem r' = m_mem r /\ m_avail r' = m_avail r /\ m_freed r' = m_freed r
  /\ m_last_idx r' = m_last_idx r /\ m_freeable r' = m_freeable r /\ m_sizeclass r' = m_sizeclass r /\ m_maplen r' = m_maplen r.



Lemma leaf_of_ret_inv {R} o (r r' : R) : leaf_of o (SRet r) r' -> r' = r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros (ans & o' & H). rewrite mrun_ret in H. cbn in H. destruct ans; inversion H; reflexivity. Qed.

Lemma leaf_of_vis_inv {R} o e (k : Z -> Malloc.M R) r :
  leaf_of o (SVis e k) r ->
  match e with
  | EUndef _ => False
  | EPeek p c h => leaf_of o (k (pans_mem o p c h)) r
  | _ => exists z, leaf_of o (k z) r
  end.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (ans & o' & H).
  destruct e; try (rewrite mrun_vis in H by exact I; cbn [follow] in H; destruct ans as [|a ans]; [discriminate|]; exists a; exists ans, o'; exact H).
  - rewrite mrun_peek in H. exists ans, o'. exact H.
  - rewrite mrun_vis in H by exact I. cbn [follow] in H. destruct ans; discriminate.
Qed.

Lemma leaf_of_bad {R} o (bail : Malloc.M R) r : leaf_of o (bad_answer bail) r -> False.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact (leaf_of_vis_inv o _ _ r H). Qed.



Definition LO (st st' : mstate) : Prop := forall q, links_only (get_meta_rec st q) (get_meta_rec st' q).

Lemma LO_refl st : LO st st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros q. repeat split; reflexivity. Qed.
Lemma LO_trans st1 st2 st3 : LO st1 st2 -> LO st2 st3 -> LO st1 st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros A B q. destruct (A q) as (A1&A2&A3&A4&A5&A6&A7). destruct (B q) as (B1&B2&B3&B4&B5&B6&B7).
  repeat split; congruence.
Qed.
Lemma LO_same st st' : (forall q, get_meta_rec st' q = get_meta_rec st q) -> LO st st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H q. rewrite H. apply LO_refl. Qed.

Lemma LO_upd_links st m f :
  (forall r, links_only r (f r)) -> LO st (upd_meta m f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf q. unfold upd_meta. destruct (decide (q = m)) as [->|NE].
  - rewrite get_meta_rec_put_same. apply Hf.
  - rewrite get_meta_rec_put_other by exact NE. apply LO_refl.
Qed.

Lemma rec_set_head h v st q : get_meta_rec (set_head h v st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct h; reflexivity. Qed.

End WithCeiling0.
Ltac lo_peel :=
  first [ apply LO_refl
        | apply LO_same; intros ?; reflexivity
        | eapply LO_trans; [| apply LO_upd_links; intros ?; repeat split; reflexivity]; lo_peel
        | eapply LO_trans; [| apply LO_same; intros ?; apply rec_set_head]; lo_peel ].

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma LO_dequeue h m st : LO st (dequeue h m st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold dequeue. cbv zeta.
  destruct (negb (optr_eqb (m_next (get_meta_rec st m)) (Some m)));
  destruct (m_prev (get_meta_rec st m)) as [pv|]; destruct (m_next (get_meta_rec st m)) as [nx|];
  try destruct (optr_eqb _ (Some m)); lo_peel.
Qed.



Section AML.
Context {R : Type}.
Variable o : mem.
Variable Φ : R -> Prop.

Definition KOK (st : mstate) (k : mstate -> optr -> Malloc.M R) : Prop :=
  forall st2 mo r, LO st st2 -> leaf_of o (k st2 mo) r -> Φ r.
Definition BOK (bail : Malloc.M R) : Prop := forall r, leaf_of o bail r -> Φ r.

Lemma KOK_LO st st1 k : LO st st1 -> KOK st k -> KOK st1 k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros L K st2 mo r L2 H. apply (K st2 mo r); [eapply LO_trans; [exact L| exact L2]| exact H]. Qed.

Lemma am_take_leaves st k bail r : KOK st k -> BOK bail -> leaf_of o (am_take st k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_take in H.
  destruct (c_avail_meta (ctx st)) as [m|].
  - eapply K; [| exact H]. lo_peel.
  - destruct (leaf_of_vis_inv o _ _ r H).
Qed.

Lemma am_carve_leaves st p k bail r : KOK st k -> BOK bail -> leaf_of o (am_carve st p k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_carve in H. cbv zeta in H.
  eapply am_take_leaves; [| exact B| exact H].
  eapply KOK_LO; [| exact K]. apply LO_same. intros q.
  destruct (c_meta_area_tail _); reflexivity.
Qed.

Lemma am_finish_leaves st nu k bail r : KOK st k -> BOK bail -> leaf_of o (am_finish st nu k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_finish in H.
  destruct (c_avail_meta_areas (ctx st)) as [p|]; [| destruct (leaf_of_vis_inv o _ _ r H)].
  cbv zeta in H.
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (mprotect_answer_ok z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct ((z =? 0) || (z =? TWO64 - ENOSYS)).
    + eapply am_carve_leaves; [exact K| exact B| exact Hz].
    + exact (K _ _ _ (LO_refl st) Hz).
  - eapply am_carve_leaves; [exact K| exact B| exact H].
Qed.

Lemma am_after_brk_leaves st nu k bail r : KOK st k -> BOK bail -> leaf_of o (am_after_brk st nu k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_after_brk in H.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (is_err z); [exact (K _ _ _ (LO_refl st) Hz)|].
    destruct (new_region RKMeta z _ st) as [st1 rid] eqn:E.
    eapply am_finish_leaves; [| exact B| exact Hz].
    eapply KOK_LO; [| exact K]. apply LO_same. intros q.
    replace st1 with (fst (new_region RKMeta z (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ) st)) by (rewrite E; reflexivity). reflexivity.
  - eapply am_finish_leaves; [exact K| exact B| exact H].
Qed.

Lemma alloc_meta_leaves st k bail r : KOK st k -> BOK bail -> leaf_of o (alloc_meta st k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold alloc_meta in H.
  set (stI := if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st) in H.
  assert (LI : LO st stI) by (apply LO_same; intros q; subst stI; destruct (c_init_done (ctx st) =? 0); reflexivity).
  pose proof (KOK_LO st stI k LI K) as KI.
  destruct (c_free_meta_head (ctx stI)) as [m|].
  { exact (KI _ _ _ (LO_dequeue LFree m stI) H). }
  destruct (negb (c_avail_meta_count (ctx stI) =? 0)); [eapply am_take_leaves; [exact KI| exact B| exact H]|].
  destruct ((c_avail_meta_area_count (ctx stI) =? 0) && _); [| eapply am_after_brk_leaves; [exact KI| exact B| exact H]].
  destruct (c_brk (ctx stI)) as [| |rid off].
  - 
    destruct (leaf_of_vis_inv o _ _ r H) as [cur Hc]. cbv beta in Hc.
    destruct (negb (brk0_answer_ok cur)); [destruct (leaf_of_bad o _ _ Hc)|].
    destruct (leaf_of_vis_inv o _ _ r Hc) as [z Hz]. cbv beta in Hz.
    destruct (negb (brk_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (negb (z =? _)).
    + eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q; reflexivity.
    + destruct (negb (brk_pages_ok _ _ _)); [destruct (leaf_of_bad o _ _ Hz)|].
      destruct (leaf_of_vis_inv o _ _ r Hz) as [w Hw]. cbv beta in Hw.
      destruct (negb (mmap_fixed_answer_ok _ w)); [destruct (leaf_of_bad o _ _ Hw)|].
      destruct (new_region RKBrk _ _ stI) as [st1 rid1] eqn:E.
      eapply am_after_brk_leaves; [| exact B| exact Hw]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q.
      replace st1 with (fst (new_region RKBrk (round_up_pg cur) (2 * PGSZ) stI)) by (rewrite E; reflexivity). reflexivity.
  -  eapply am_after_brk_leaves; [exact KI| exact B| exact H].
  - 
    destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (brk_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (negb (z =? _)).
    + eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q; reflexivity.
    + destruct (negb (brk_pages_ok _ _ _)); [destruct (leaf_of_bad o _ _ Hz)|].
      eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q.
      unfold upd_region. destruct (get_region stI rid); reflexivity.
Qed.
End AML.

Lemma am_leaf_links_only : forall o st st' mo,
  leaf_of o (alloc_meta st kS bS) (Some (st', mo)) ->
  forall q, links_only (get_meta_rec st q) (get_meta_rec st' q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros o st st' mo H.
  refine (alloc_meta_leaves o (fun r => match r with Some (stX, _) => LO st stX | None => True end) st kS bS (Some (st', mo)) _ _ H).
  - intros st2 mo2 r L HL. apply leaf_of_ret_inv in HL. subst r. exact L.
  - intros r HL. apply leaf_of_ret_inv in HL. subst r. exact I.
Qed.



Lemma ER_refl_tick st0 t : ENTRY_REL st0 (set_tick t st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  constructor; try reflexivity; try (intros; tauto).
  - split; [intros rid r H; exists r; cbn; repeat split; auto; lia| cbn; lia| reflexivity].
Qed.

Lemma ER_ta st0 st sc st1 : ENTRY_REL st0 st -> ta_rel sc st st1 -> ENTRY_REL st0 st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E T. destruct E as [ES EG EGR EM EME EGE EB EA].
  constructor.
  - rewrite (tr_shadow _ _ _ T). exact ES.
  - intros b. rewrite <- (EG b). destruct (tr_groups _ _ _ T b) as [A B].
    split; intros [x Hx]; [destruct (A (ex_intro _ x Hx)) as [y Hy]| destruct (B (ex_intro _ x Hx)) as [y Hy]]; rewrite Hy; eexists; reflexivity.
  - intros rid r Hk. rewrite (tr_regions _ _ _ T). apply EGR. exact Hk.
  - destruct EM as [R1 N1 S1]. split; [| rewrite (tr_next _ _ _ T); exact N1| rewrite (tr_reserved _ _ _ T); exact S1].
    intros rid r Hr. rewrite (tr_regions _ _ _ T). exact (R1 rid r Hr).
  - intros q. destruct (tr_geom _ _ _ T q) as (M & _). rewrite M. apply EME.
  - intros q Hq. destruct (EGE q Hq) as (A1 & A2 & A3). destruct (tr_geom _ _ _ T q) as (M & L & F & S & P). rewrite L, S. repeat split; try assumption.
    unfold get_stride. rewrite L, S, P. exact A1.
  - intros q i Hi Hb. apply (EB q i Hi). apply (tr_bits _ _ _ T q i Hi). exact Hb.
  - intros a Ha. rewrite (tr_areas _ _ _ T). apply EA. exact Ha.
Qed.

Lemma ER_am st0 st st1 m o : ENTRY_REL st0 st -> am_rel st st1 (Some m) ->
  leaf_of o (alloc_meta st kS bS) (Some (st1, Some m)) -> ENTRY_REL st0 st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E A L. destruct E as [ES EG EGR EM EME EGE EB EA].
  pose proof (am_leaf_links_only o st st1 (Some m) L) as LO.
  constructor.
  - rewrite (amr_shadow _ _ _ A). exact ES.
  - intros b. rewrite <- (EG b). rewrite (amr_groups _ _ _ A). tauto.
  - intros rid r Hk. rewrite <- (EGR rid r Hk). split; intros Hr.
    + destruct ((s_regions st) !! rid) as [r0|] eqn:E0.
      * destruct (amr_regions _ _ _ A rid r0 E0) as (r' & Hr' & K' & _ & _ & G'). rewrite Hr in Hr'. inversion Hr'; subst r'.
        rewrite (G' ltac:(rewrite <- K'; exact Hk)). reflexivity.
      * exfalso. exact (amr_new _ _ _ A rid r Hr E0 Hk).
    + destruct (amr_regions _ _ _ A rid r Hr) as (r' & Hr' & K' & _ & _ & G'). rewrite Hr'. f_equal. apply G'. exact Hk.
  - destruct EM as [R1 N1 S1]. split.
    + intros rid r Hr. destruct (R1 rid r Hr) as (r1 & H1 & K1 & B1 & L1).
      destruct (amr_regions _ _ _ A rid r1 H1) as (r2 & H2 & K2 & B2 & L2 & _). exists r2. repeat split; try congruence. lia.
    + pose proof (amr_next_rid _ _ _ A). lia.
    + rewrite (amr_reserved _ _ _ A). exact S1.
  - intros q. destruct (LO q) as (M & _). rewrite M. apply EME.
  - intros q Hq. destruct (EGE q Hq) as (A1 & A2 & A3). destruct (LO q) as (M & AV & FR & L2 & F & S & P). rewrite L2, S. repeat split; try assumption.
    unfold get_stride. rewrite L2, S, P. exact A1.
  - intros q i Hi Hb. apply (EB q i Hi). destruct (LO q) as (_ & AV & FR & _). rewrite <- AV, <- FR. exact Hb.
  - intros a Ha. apply (amr_areas _ _ _ A). apply EA. exact Ha.
Qed.

Lemma ticks_ok_same st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ticks_ok st -> ticks_ok st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros ES ET [T1 T2]. split; rewrite ES, ET; assumption. Qed.


Lemma ALLC_tick st0 t :
  (forall rid sh o v tk, (s_shadow st0) !! rid = Some sh -> (r_cells sh) !! o = Some (v, tk) -> (tk <= s_tick st0)%N) ->
  (s_tick st0 < t)%N -> ALLC (set_tick t st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H Ht rid sh o v tk Hs Hc. cbn. pose proof (H rid sh o v tk Hs Hc). lia. Qed.

Lemma ALLC_same st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros ES ET H rid sh o v tk Hs Hc. rewrite ET. rewrite ES in Hs. exact (H rid sh o v tk Hs Hc). Qed.

Lemma ALLC_ta st sc st1 : ta_rel sc st st1 -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T. apply ALLC_same; [apply (tr_shadow _ _ _ T)| apply (tr_tick _ _ _ T)]. Qed.

Lemma ALLC_am st st1 mo : am_rel st st1 mo -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros A. apply ALLC_same; [apply (amr_shadow _ _ _ A)| apply (amr_tick _ _ _ A)]. Qed.



Definition sc_mono_fn (a : Z) : bool := forallb (fun b => (size_class a <? size_class b)) (zseq (a + 1) (47 - a)).
Lemma sc_mono_check : forallb sc_mono_fn (zseq 0 48) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.
Lemma size_class_mono a b : 0 <= a -> a < b < 48 -> size_class a < size_class b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hb. pose proof (forallb_zseq sc_mono_fn 0 48 a sc_mono_check ltac:(lia) ltac:(lia)) as X. unfold sc_mono_fn in X.
  pose proof (forallb_zseq _ (a + 1) (47 - a) b X ltac:(lia) ltac:(lia)) as Y. apply Z.ltb_lt in Y. exact Y.
Qed.


Definition nest_fn (q : Z) : bool := let j := stc_q q in (0 <=? j) && (j <=? 26) && (q + 1 <=? size_class j).
Lemma nest_check : forallb nest_fn (zseq 1 127) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.
Lemma nest_class_props q : 1 <= q <= 127 ->
  0 <= stc_q q <= 26 /\ q + 1 <= size_class (stc_q q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hq. pose proof (forallb_zseq nest_fn 1 127 q nest_check ltac:(lia) ltac:(lia)) as X. unfold nest_fn in X. cbv zeta in X.
  rewrite !Bool.andb_true_iff in X. destruct X as [[A B] C]. apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. lia.
Qed.



Section FPER.
Variables (st0 st : mstate) (m : mem).
Hypothesis ER : ENTRY_REL st0 st.
End FPER.



Lemma unk_agree_xfer o stA mA stB mB :
  unk_agree stA o mA ->
  s_shadow stB = s_shadow stA ->
  (forall rid r, r_kind r = RKGroup -> (s_regions stB) !! rid = Some r -> (s_regions stA) !! rid = Some r) ->
  (forall b, is_Some ((s_groups stB) !! b) <-> is_Some ((s_groups stA) !! b)) ->
  (forall rid r off h, (s_regions stA) !! rid = Some r -> r_kind r = RKGroup -> 0 <= off < round_up_pg (r_len r) ->
      cell_read (get_shadow stA rid) off = Unknown h -> ~ grp_hdr_cov stA rid off -> mB (wa (r_base r + off)) = mA (wa (r_base r + off))) ->
  unk_agree stB o mB.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros UA ES ERG EG AG rid r off h Hr Hk Ho Hc NG.
  pose proof (ERG rid r Hk Hr) as Hr0.
  assert (Hc0 : cell_read (get_shadow stA rid) off = Unknown h) by (revert Hc; unfold get_shadow; rewrite ES; intros X; exact X).
  assert (NG0 : ~ grp_hdr_cov stA rid off).
  { intros (bq & gh & Hbq & Hf & Hoff). apply NG. destruct (proj2 (EG bq) (ex_intro _ gh Hbq)) as [gh1 Hbq1]. exists bq, gh1. auto. }
  rewrite (AG rid r off h Hr0 Hk Ho Hc0 NG0). exact (UA rid r off h Hr0 Hk Ho Hc0 NG0).
Qed.


Lemma fm_proj st g :
  let st' := as_fm_st st g in
  s_regions st' = s_regions st /\ s_shadow st' = s_shadow st /\ s_groups st' = s_groups st /\ s_areas st' = s_areas st
  /\ s_slots st' = s_slots st /\ s_tick st' = s_tick st /\ s_next_rid st' = s_next_rid st /\ s_reserved st' = s_reserved st
  /\ (forall c, active st' c = active st c) /\ (forall i, usage st' i = usage st i)
  /\ c_brk (ctx st') = c_brk (ctx st) /\ c_mmap_counter (ctx st') = c_mmap_counter (ctx st)
  /\ (forall i, bounces st' i = bounces st i) /\ (forall i, unmap_seq st' i = unmap_seq st i) /\ c_seq (ctx st') = c_seq (ctx st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold as_fm_st, as_queue_st, as_fm_link, as_fm_single. cbn [get_head].
  destruct (c_free_meta_head (ctx (put_meta g meta0 st))) as [h|].
  - cbv zeta. destruct (m_prev (get_meta_rec (put_meta g meta0 st) h)) as [p|]; repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.
End WithCeiling1.
End ASlot_M0.


Module ASlot_W11.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast MallocTree MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma small_cnt_range sc i : 0 <= sc < 9 -> 0 <= i < 3 -> 4 <= small_cnt sc i <= 31.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hsc Hi.
  assert (Hs : exists n, sc = Z.of_nat n /\ (n < 9)%nat) by (exists (Z.to_nat sc); lia). destruct Hs as (n & -> & Hn).
  assert (Hi' : exists k, i = Z.of_nat k /\ (k < 3)%nat) by (exists (Z.to_nat i); lia). destruct Hi' as (k & -> & Hk).
  unfold small_cnt. rewrite !Nat2Z.id.
  do 9 (destruct n as [|n]; [do 3 (destruct k as [|k]; [cbn [nth small_cnt_tab]; lia|]); lia |]). lia.
Qed.



Section HALVE.
Variables (usage size : Z).
Hypothesis UR : 0 <= usage < 2^60.
Hypothesis SZ : 16 <= size < 2^18.
End HALVE.

Lemma med_cnt_range i : 0 <= i < 4 -> 20 <= med_cnt i <= 32 /\ med_cnt i mod 4 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hi. assert (C : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
  destruct C as [->|[->|[->| ->]]]; [change (med_cnt 0) with 28| change (med_cnt 1) with 24| change (med_cnt 2) with 20| change (med_cnt 3) with 32]; (split; [lia| reflexivity]).
Qed.

Lemma halve_even_range F : forall cnt u, 1 <= cnt -> 1 <= halve_even F cnt u <= cnt.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction F as [|F IH]; intros cnt u Hc; cbn [halve_even]; [lia|].
  destruct (Z.even cnt && (u <? 4 * cnt)) eqn:E; [|lia].
  apply andb_prop in E. destruct E as [E _]. rewrite even_of_land1 in E. apply Z.eqb_eq in E. rewrite land1_mod2 in E.
  rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
  pose proof (IH (cnt / 2) u ltac:(Z.div_mod_to_equations; lia)). Z.div_mod_to_equations. lia.
Qed.

Lemma halve_big_range F : forall cnt sz, 0 <= cnt -> 0 <= halve_big F cnt sz <= cnt.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction F as [|F IH]; intros cnt sz Hc; cbn [halve_big]; [lia|].
  destruct (_ <=? _); [|lia]. rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
  pose proof (IH (cnt / 2) sz ltac:(Z.div_mod_to_equations; lia)). Z.div_mod_to_equations. lia.
Qed.

Lemma land3_range x : 0 <= Z.land x 3 <= 3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  split; [apply Z.land_nonneg; right; lia|].
  apply Z.ldiff_le; [lia|]. apply Z.bits_inj'. intros n Hn. rewrite Z.ldiff_spec, Z.land_spec, Z.bits_0.
  destruct (Z.testbit x n), (Z.testbit 3 n); reflexivity.
Qed.



Section COUNT.
Variables (st : mstate) (m : mem) (sc : Z).
Hypothesis SC : 0 <= sc < 48.
Hypothesis UR : 0 <= usage st sc < 2^60.
Let u := usage st sc.
Let size := size_class sc * UNIT.
Let cnt0 := if sc <? 9 then small_cnt_pick sc u else halve_big 8%nat (halve_even 8%nat (med_cnt (Z.land sc 3)) u) size.
End COUNT.



Section CNT2.
Variables (u size cnt0 : Z).
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis C0 : 0 <= cnt0 <= 32.
Let cnt1 := if (cnt0 =? 1) && (size * cnt0 + UNIT <=? PGSZ / 2) then 2 else cnt0.
Let big := PGSZ / 2 <? size * cnt1 + UNIT.

Lemma cnt1_range : 0 <= cnt1 <= 32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold cnt1. destruct (_ && _); lia. Qed.
End CNT2.
End WithCeiling0.
End ASlot_W11.

Module ASlot_M3.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocHINV OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS MallocKit_A3 ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W11 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_inv4.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma halve_big_pos F : forall cnt sz, 1 <= cnt -> 0 <= sz < 2^18 -> 1 <= halve_big F cnt sz.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction F as [|F IH]; intros cnt sz Hc Hs; cbn [halve_big]; [lia|].
  destruct (Z.leb_spec (65536 * UNIT) (sz * cnt)) as [LE|GT]; [|lia].
  apply IH; [|lia]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. unfold UNIT in LE.
  assert (2 <= cnt) by nia. Z.div_mod_to_equations. lia.
Qed.

Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.
End LEVEL.
End WithCeiling0.
End ASlot_M3.


Module ASlot_M4P.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A3 ASlot_W9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W14.
Import ListNotations.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma pos_iter_slots' (m p : aptr) (stride : Z) : forall n tb,
  0 < stride ->
  let F := fun acc : Z * gmap aptr (aptr * Z) => let (i, t) := acc in (i + 1, <[aadd p (UNIT + stride * i) := (m, i)]> t) in
  fst (Pos.iter F (0, tb) n) = Z.pos n
  /\ (snd (Pos.iter F (0, tb) n)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (snd (Pos.iter F (0, tb) n)) !! q <> None -> tb !! q <> None \/ exists i, 0 <= i < Z.pos n /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros n tb HS F. induction n as [|n IH] using Pos.peano_ind.
  - cbn [Pos.iter]. unfold F. rewrite Z.mul_0_r, Z.add_0_r. split; [reflexivity|]. split; [apply lookup_insert_eq|].
    intros q Hq. destruct (decide (q = aadd p UNIT)) as [->|NE]; [right; exists 0; rewrite Z.mul_0_r, Z.add_0_r; split; [lia| reflexivity]|].
    left. rewrite lookup_insert_ne in Hq by congruence. exact Hq.
  - rewrite Pos.iter_succ. destruct IH as (I1 & I2 & I3). fold F. destruct (Pos.iter F (0, tb) n) as [i t] eqn:EP. cbn [fst snd] in I1, I2, I3 |- *.
    unfold F at 1. unfold F at 1. unfold F at 1. cbn [fst snd]. subst i.
    split; [lia|]. split.
    + rewrite lookup_insert_ne; [exact I2|]. unfold aadd. intros E. apply (f_equal snd) in E. cbn in E. unfold UNIT in E. nia.
    + intros q Hq. destruct (decide (q = aadd p (UNIT + stride * Z.pos n))) as [->|NE].
      * right. exists (Z.pos n). split; [lia| reflexivity].
      * rewrite lookup_insert_ne in Hq by congruence. destruct (I3 q Hq) as [X|(i & Hi & ->)]; [left; exact X| right; exists i; split; [lia| reflexivity]].
Qed.

Lemma add_slots_first' m p stride c st : 1 <= c -> 0 < stride ->
  (s_slots (add_slots m p stride c st)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (s_slots (add_slots m p stride c st)) !! q <> None -> (s_slots st) !! q <> None \/ exists i, 0 <= i < c /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hc HS. unfold add_slots. cbn [s_slots set_slots].
  destruct c as [|n|n]; [lia| |lia]. cbn [Z.iter].
  destruct (pos_iter_slots' m p stride n (s_slots st) HS) as (_ & A & B). split; [exact A| exact B].
Qed.

Lemma mask_upto_range' k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.


Lemma put_meta_wr8_comm mt r q v st : put_meta mt r (wr8 q v st) = wr8 q v (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct st; reflexivity. Qed.
Lemma put_meta_zero_hdrs_comm mt r p size : forall k i st,
  put_meta mt r (zero_hdrs p size i k st) = zero_hdrs p size i k (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH, put_meta_wr8_comm. reflexivity. Qed.
Lemma rec_zero_hdrs p size q : forall k i st, get_meta_rec (zero_hdrs p size i k st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH. destruct st; reflexivity. Qed.



Section SMG.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis P0 : 0 <= snd p.

Definition sm_rec : meta :=
  mkMeta (Some mt) (Some mt) (Some p) (mask_upto ai - 1) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml.

Lemma smg_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma smg_rec_mt : get_meta_rec stF mt = sm_rec.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF. rewrite (st_model_eq_rec stT sc cnt ai ml mt p SC CNT REC P0).
  unfold stFin, stE. rewrite rec_set_active, get_meta_rec_put_same. reflexivity.
Qed.

Lemma smg_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF, st_model. cbv zeta. rewrite active_set_active. destruct (c =? sc); [reflexivity|].
  rewrite !active_upd_meta. reflexivity.
Qed.

Lemma smg_stride : get_stride sm_rec = if (cnt =? 1) && negb (ml =? 0) then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_stride, sm_rec. cbn [m_last_idx m_maplen m_sizeclass].
  replace (cnt - 1 =? 0) with (cnt =? 1) by (destruct (Z.eqb_spec cnt 1); destruct (Z.eqb_spec (cnt - 1) 0); try reflexivity; lia).
  unfold UNIT. reflexivity.
Qed.

Lemma smg_slot0 : 0 < get_stride sm_rec -> (s_slots stF) !! (fst p, snd p + 16) = Some (mt, 0).
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10g003RS11g0040S12g005LS13O1O2g007DS14g007bS15g009:S16g00:Xp,2mtg00<2S17p,2scg00=SS18g00?3S19g00?QS1:O1g00@6S1;g00AVS1<p,3cntQ19Q1:O1O2S1=g00B3S1>g00CNS1?g00D0S1@p,1pO2S1Ag00EFS1BQ1<g00FcS1CQ1=O1Q1Cp,2aiO1O2S1Dg00H>S1EQ1Cp,2aiO1Q16g00I[p,2scg00K6S1Fg00KSg00Ljp,1pp,3stTO2S1Gp,2scO2p,3cntO2S1HQ1GO3S1Ip,2mtO2S1JO2O2O2O2O2O2S1KQ1IO3S1Lp,2mtO2S1MQ15g00NES1Ng00N_S1OQ12Q13O1Q12f0O1O3i201mpB0120S1PQ14Q15Q1KQ1PQ14Q15Q16Q1Gp,2mtO2S1QQ15Q1NQ1OQ12Q13O1Q12Q17p,2scQ18Q19Q1:O1Q1;Q1=Q1>Q1AQ1BQ1DQ1EQ1Cp,2aiO1f0O2O2O2O2O2O2S1RO1O3pB0120S1SQ14Q15Q16p,3stTp,2mtO2S1TQ1SQ14Q15g00O=S1Ug00PUS1VQ1@O1Q1VQ1@O1Q1VQ1@O1Q11Q11Q11Q11Q11p,2mlO9S1WQ1SQ14Q1Og00Q7S1XQ1=g00QWS1YQ19g00R4S1ZQ1:O1O1S1[Q19g00RYS1\Q1ZQ1:O1O1S1]O1S1^O2S1_O2S1`Q1OQ1NQ1OQ1=f0O3i211zpB0121S1aQ14Q1OQ1=Q1ag00S>S1bQ1OQ1=O2Q1`g00SXS1cQ1=Q1_g00T;S1dQ1[Q1^O2Q10Q11Q1[O2S1eg00TcS1fQ11Q1^O2S1gQ10Q11Q1_O2pB1000S1hpB1000Q1fQ11Q1[O2S1ig00U?S1jg00U[S1kQ1[Q1^f1O3pB0000i222HapB0122Q1iQ1jQ1fQ11Q1_O2pB1000pB1122p,2SCg00V?S1lQ1fQ11p,2scO2S1mQ10p,2scQ19Q1ZQ1ZQ1ZQ1ZQ1\Q1:O1O1S1nO1O1O1O1S1oO2S1pO2S1qQ1lQ1mQ1pQ1lQ1fQ11Q1=O2Q10Q1=Q1_O2O2f0Q1mQ1pf6Q1bg00VZg00W@Q11Q1[O2O2Q1eeO1S1rQ1hQ1Og00WaS1sg00XAS1tO1g00XmS1uQ1tO1g00YMQ1Of1O2S1vg00YkS1wQ1OO1g00ZIS1xg00ZmS1yQ1OO1g00[XS1zg00\7S1{Q1{g00\WS1|g00]7S1}Q1yQ1OO1Q1zQ1{Q1{Q1|g00][S1~Q1yQ1OO1Q1zQ1{Q1{Q1|g00^?S20Q1Og00^jS21Q1OQ19Q1:O1O2S22g00_MS23g00`4Q1OQ1:O2S24O4g00`WS25O7S26Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ24Q23Q21Q1OQ19Q1ZQ1ZQ1ZQ1ZQ1ZQ1:O1O1O1O1S27O1S28O1S29O2O4Q25O7O7Q1VQ1{O1Q1}Q1yQ1OO1Q1zQ1{Q1{Q1|Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ21Q1OQ11O2S2:Q23g00a7Q1OQ24Q22O3S2;O4Q25O7Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ2;g00aZS2<g00bAS2=Q1OQ21Q1OQ1[O2S2>g00bdS2?Q1]O1O3O4Q25O7O7O8g00cBQ1yQ1OO1Q1|O2S2@g00cdf0f2Q1bg00dVS2Ag00e6S2BO2Q1NQ2Ag00eVf0f2O2Q2BO3dg00fBQ1OQ11f1O3O4S2Ci234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126Q1OQ1lQ1fQ19Q1:O1f0O2S2DQ1ff0Q29O2O2Q1lQ1fQ11Q1<f1Q19Q1:O1O2S2EO2Q10Q2EQ1_O2O2pB1000pB1126f0p,3cntp,3CNTO2i277__arithpB2127i286__sat2pB2128i292H0pB0129i2:1HpB012:f1f0O2n2001000000121000000i2;1apB212;i2<6__sat1pB212<pB2128O3O6g00faS2FQ1=g00g?S2GQ1^O1O2g00g]S2HQ1=Q1^p,2SCQ1qQ1lQ1mQ1pQ1gf0Q1mQ1pQ1sQ1tO1Q1uQ1tO1g00h@S2IQ1OO1Q1wQ1OO1Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ2:Q23Q21Q1OQ1^O2O4Q25O7Q2@Q2CpB2123pB2124pB2125Q1gf0pB2127pB0129pB012:f1f0O2n2001000000121000000pB212;O3O6Q1NQ1OQ1=Q2FQ1=Q19Q1\Q1\Q1\Q1\Q1:O1O1O1O1S2JO1O2S2KO3g00h^S2LQ1OQ1=Q1OQ1NQ1OQ2AQ1Og00i:S2Mg00iXS2NQ1=Q11O2g00j5S2OQ2Np,2mlQ11O2O1S2PO2S2QQ1<g00jSS2Rp,2mlQ19Q1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ28O1O1O1O1O1O1O1O1S2SO2g00k0S2TO2S2UQ2RQ2Tg00lFS2Vp,2scO1O2n0100000020000S2WQ2AQ1OQ2MQ2Nf0Q11O2Q2PO2Q2UQ2RQ2TQ2VQ2Fp,2scQ19Q1\Q2JO1O1O2S2XO1O2n0100000020000O3pB0121Q14Q1OQ1Xp,2scQ1YQ1[Q19Q1nO1S2YO2S2ZO2S2[Q1OQ1NQ1Op,2scf0O3pB0121S2\Q14Q1Op,2scQ2\Q1bQ1Op,2scO2Q2[Q1cp,2scQ2ZQ1dQ1[Q2YO2Q1eQ1fQ11Q2YO2S2]Q10Q11Q2ZO2pB1000S2^pB1000Q1iQ1jQ1kQ1[Q2Yf1O3pB0000pB0122Q1iQ1jQ1fQ11Q2ZO2pB1000pB1122p,2SCQ1qQ1lQ1mQ1pQ1lQ1mQ10p,2scQ2ZO2O2f0Q1mQ1pQ1rQ2^Q1OQ1sQ1tO1Q1uQ1tO1Q1vQ1wQ1OO1Q1xQ1yQ1OO1Q1zQ1{Q1{Q1|Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ24Q2<Q21Q1OQ1oO2O4Q25O7Q1VQ1{O1Q1xQ1yQ1OO1Q1zQ1{Q1{Q1|Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ2:Q23Q24O4Q25O7S2_Q1VQ1{O1Q1}Q1yQ1OO1Q1zQ1{Q1{Q1|Q2_Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ24Q2<Q2=Q1OQ2>Q2?Q1nO1O3O4Q25O7O7O8O8Q2@Q2CpB2123pB2124pB2125pB0126Q1OQ10f0Q1oO2Q1fQ11f1O2Q1lQ1fQ11f2O2Q10f2Q2ZO2O2pB1000pB1000pB1126f0p,2scf2f3O3pB2127pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB2128O3O6Q2Fp,2scQ2GQ2YO1O2Q2Hp,2scQ2Yp,2SCQ1qQ1lQ1mQ1pQ2]f0Q1mQ1pQ1sQ1tO1Q1uQ1tO1Q2IQ1OO1Q1wQ1OO1Q1~Q1yQ1OO1Q1zQ1{Q1{Q1|Q20Q1OQ2:Q23Q21Q1OQ2YO2O4Q25O7Q2@Q2CpB2123pB2124pB2125Q2]f0pB2127pB0129pB012:f1f0O2n2001000000121000000pB212;O3O6Q1NQ1Op,2scQ2XO3Q2LQ1Op,2scQ1OQ1NQ1OQ2WQ2AQ1OQ2QQ2UQ2RQ2TQ2Vf0O1O2n0100000020000O3pB0121Q1bQ1OQ2WO2Q2Xf0O6pB212:Q2Kf0O6pB212:Q1NQ1OQ2AQ1OQ2MQ2Ng00mbS2`Q1UQ1?Q1@p,2mtO2S2aQ2aQ1AQ1<Q1Cp,2aiO1Q19Q1:O1O2Q1DQ1=Q19Q1:O1p,2scp,2mlO9S2bO1Q11O2Q2OQ2Ng00o>S2cQ2bO1S2dQ11O2O1O2Q1<Q2RQ2dQ2SO2Q2TO2Q2RQ2TQ2Vg010XS2eQ2bO1O1O2n0100000020100Q2AQ1OQ2MQ2NQ2`Q17p,2scQ18Q19Q1:O1Q1;Q1=Q1>Q1AQ1BQ1DQ1EQ1Cp,2aiO1Q1WO2O2O2O2O2O2S2fO1Q11O2Q2OQ2NQ2cQ2fO1S2gQ11O2O1O2Q1<Q2RQ2gQ2SO2Q2TO2Q2RQ2TQ2VQ2eQ2fO1O1O2n0100000020101O3eQ1NQ1OQ12Q13O1Q12Q2fO1O3eQ1Tp,3RECO6Q1Qg0125p,3stTp,1pp,2mtO3O6Q1Jg013cQ1Gp,2scQ1Hp,2mtO4O6Q1Mg015Wp,4CE__Q1Ip,2mtQ1KO4O6Q16g017SS2hp,1pQ2ap,2aiQ1LO4p,2mtO2g018nQ1Lp,1pQ2ap,2aip,2mtO5O6Q1NQ1OQ12Q13O1Q12Q16Q2hp,1pQ2ap,2aig01:\S2ip,2mtQ15Q1Ri2=1rpB012=Q1IO3O4S2jp,2mtO2O1S2kO3S2leQ2lQ2LQ1OQ12Q13O1Q1OQ1Ng01<6g01<XS2mQ1@Q1OO2S2nO1S2og01=8S2pQ2mg01=LS2qQ1OO2S2rQ2ng01=jQ1@g01>>Q2qg01>\S2sQ1Og01?5S2tO4S2ug01?NQ2qQ2sg01?oQ1OQ2tg01@MO6S2vQ2nO4S2wg01@kQ1@Q2uQ2vQ2nO4S2xg01ADS2yQ2qQ1Og01AdQ2qQ1Op,1pO3Q1Fg01BAQ2qQ1Op,1pO3Q19Q27O1O2O4S2zg01B^S2{g01D7S2|p,2mtp,1pf0p,3cntQ2jO5O1O6Q1?Q2nQ2yQ1@Q1Op,2mtQ11O4O2S2}O3pB0121g01ERQ1NQ2oQ2pQ1@Q2nQ2wQ2xg01EmS2~p,1pQ2TO2Q2{Q2|p,2mtp,1pQ12Q13O1p,3cntQ2jO5O1S30O6Q2}O3Q1@g01GCS31Q1NQ2oQ2pQ1@Q2nQ2wQ2xf0Q30O6Q1VQ2nO1S32O3O1g01G\Q31Q1NQ2oQ2pQ1@Q2nQ2wQ2xf1Q2{Q2jO1O6Q32O3O1g01H6Q1OQ1OQ1lQ1lQ1fQ11f0O2Q10f0p,3cntO2O2Q1NQ1@f2Q2~p,1pQ1FQ2TQ2RQ12Q13O1f0O2O2O2O3O2i2>1ipB012>O2O2pB1000i2?1qpB112?g01HPp,2mtp,1pQ12Q13O1p,3cntQ2jp,2SCQ1qQ1lQ1mQ1pQ1fQ19Q1:O1p,3cntO2f0Q1mQ1pp-0Q1OQ1sQ1tO1Q1uQ1tO1Q1vQ1wQ1OO1Q1xQ1yQ1OO1Q1zQ1{Q1{Q1|Q1}Q1yQ1OO1Q1zQ1{Q1{Q1|Q26g01JNQ1yQ1OO1Q1zQ1{Q1{Q1|f3O6O7Q1VQ1{O1Q26O8Q2@Q2CpB2123pB2124pB2125pB0126i2@4__p1pB012@p-0Q1OQ1lQ2Df1O2Q1fQ19Q1:O1f1O2pB1000pB1126pB112@f0Q1fp,3cntQ29O2p,3cntp,3CNTO3pB2127pB0129pB012:f1f0O2n2001000000121000000pB212;f1O7O3Q2kf0O6pB212:Q1NQ2oQ2pQ2rQ2nQ2wQ2xQ2zQ2{g01K2p,2scQ2aQ2ip,2mtQ15g01LNQ2ag01MjQ2af0O2O2pB012=Q2ip,2mtQ15Q1EQ1<g01OFf0O1Q19Q1:O1O2f0O2pB012=Q2|p,2mtp,1pQ2kp,3cntQ2jO5O3O3O3O1O6Q2}O3eQ1NQ2oQ2pQ2rQ2nQ2wQ2xQ2zQ2{p,3stFO1O6Q2}O3ei2A2HSpB012Ai2B<CEIL_RANGE__pB212Bo").
Qed.

Lemma smg_shadow_other q : q <> fst p -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold get_shadow. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma smg_shadow_p :
  get_shadow stF (fst p) = mkShadow (r_cells (get_shadow stT (fst p)))
                             (<[snd p / 16 := hav_add 12 (s_tick stT) (default [] ((r_hav (get_shadow stT (fst p))) !! (snd p / 16)))]> (r_hav (get_shadow stT (fst p))))
                             (r_havp (get_shadow stT (fst p))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. reflexivity.
Qed.

Lemma smg_group_p : (s_groups stF) !! p = Some (mkGhdr (Some mt) (Z.land ai 31)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (proj1 (proj2 (proj2 smg_proj))). apply lookup_insert_eq. Qed.

Lemma smg_groups_inv b' gh : (s_groups stF) !! b' = Some gh -> (b' = p /\ gh = mkGhdr (Some mt) (Z.land ai 31)) \/ (b' <> p /\ (s_groups stT) !! b' = Some gh).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite (proj1 (proj2 (proj2 smg_proj))). intros H. destruct (decide (b' = p)) as [->|NE].
  - left. rewrite lookup_insert_eq in H. inversion H. auto.
  - right. rewrite lookup_insert_ne in H by congruence. auto.
Qed.

Lemma smg_groups_old b' gh : (s_groups stT) !! p = None -> (s_groups stT) !! b' = Some gh -> (s_groups stF) !! b' = Some gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros GN H. rewrite (proj1 (proj2 (proj2 smg_proj))). rewrite lookup_insert_ne; [exact H|]. intros ->. rewrite GN in H. discriminate.
Qed.

Lemma smg_grp_hdr_cov off : snd p <= off < snd p + 12 -> grp_hdr_cov stF (fst p) off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. exists p, (mkGhdr (Some mt) (Z.land ai 31)). split; [exact smg_group_p|]. split; [reflexivity| lia]. Qed.

Lemma smg_grp_hdr_cov_old q off : (s_groups stT) !! p = None -> grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros GN (b' & gh & Hb & Hf & Ho). exists b', gh. split; [apply smg_groups_old; assumption| auto]. Qed.

Lemma smg_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite (proj1 smg_proj). reflexivity. Qed.

Lemma smg_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). split; intros H; (eapply meta_slot_same_areas; [| exact H]); rewrite (proj1 (proj2 (proj2 (proj2 smg_proj)))); reflexivity. Qed.


Lemma smg_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = fst p /\ S = snd p + 16 /\ len = get_stride sm_rec - 4.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (g & b & HA & HM & -> & -> & ->). rewrite smg_active, Z.eqb_refl in HA. inversion HA; subst g.
  rewrite smg_rec_mt in HM |- *. cbn in HM. inversion HM; subst b. split; [reflexivity| split; [lia| reflexivity]].
Qed.
End SMG.

Lemma Zle_1_nonneg' x : 1 <= x < 2^28 -> 0 <= x /\ True.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. split; [lia| exact I]. Qed.



Section SM.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt : aptr) (rid : N) (r0 : region).
Let p : aptr := (rid, 0).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 1 <= ml < 2^28.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis HrT : (s_regions stT) !! rid = Some r0.
Hypothesis Hk0 : r_kind r0 = RKGroup.
Hypothesis SHT : (s_shadow stT) !! rid = None.
Hypothesis GNT : forall off, (s_groups stT) !! (rid, off) = None.

Let P0 : 0 <= snd p := Z.le_refl 0.
Let ML0 : 0 <= ml := proj1 (Zle_1_nonneg' ml ML).

Lemma sm_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_proj stT sc cnt ai mt p). Qed.

Lemma sm_rec_mt : get_meta_rec stF mt = sm_rec sc cnt ai ml mt p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply (smg_rec_mt stT sc cnt ai ml mt p); assumption. Qed.

Lemma sm_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_active stT sc cnt ai mt p c). Qed.

Lemma sm_ml_nz : (ml =? 0) = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.eqb_neq. lia. Qed.

Lemma sm_stride : get_stride (sm_rec sc cnt ai ml mt p) = if cnt =? 1 then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (smg_stride sc cnt ai ml mt p) by assumption. rewrite sm_ml_nz, andb_true_r. reflexivity. Qed.

Lemma sm_slot0 : 0 < get_stride (sm_rec sc cnt ai ml mt p) -> (s_slots stF) !! (rid, 16) = Some (mt, 0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros HS. apply (smg_slot0 stT sc cnt ai ml mt p); assumption. Qed.


Lemma sm_cell_read off : 0 <= off -> cell_read (get_shadow stF rid) off = if off <? 12 then Unknown 0 else Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  intros Ho. unfold get_shadow. rewrite (proj1 (proj2 sm_proj)). fold (get_shadow (hdr_havoc p stT) rid).
  apply cell_read_hh0; [exact SHT| exact Ho].
Qed.

Lemma sm_cells_none off : (r_cells (get_shadow stF rid)) !! off = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_cells]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_hav_none off : 16 <= off -> (r_hav (get_shadow stF rid)) !! (off / 16) = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. intros Ho. change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_hav]. unfold p. cbn [fst snd]. change (0 / 16) with 0.
  rewrite lookup_insert_ne by (Z.div_mod_to_equations; lia). unfold get_shadow. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_havp_none k : (r_havp (get_shadow stF rid)) !! k = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_havp]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_shadow_other q : q <> rid -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (smg_shadow_other stT sc cnt ai mt p q NE). Qed.

Lemma sm_groups_rid off gh : (s_groups stF) !! (rid, off) = Some gh -> off = 0 /\ gh = mkGhdr (Some mt) (Z.land ai 31).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_groups_inv stT sc cnt ai mt p _ _ H) as [[E ->]|[NE H']].
  - unfold p in E. inversion E. auto.
  - rewrite GNT in H'. discriminate.
Qed.

Lemma sm_grp_hdr_cov off : 0 <= off < 12 -> grp_hdr_cov stF rid off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 CNT AI ML REC HrT Hk0 GNT SHT. intros Ho. apply (smg_grp_hdr_cov stT sc cnt ai mt p SC off). cbn. lia. Qed.

Lemma sm_grp_hdr_cov_old q off : grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact (smg_grp_hdr_cov_old stT sc cnt ai mt p P0 q off (GNT 0) H). Qed.

Lemma sm_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_conc stT sc cnt ai mt p q). Qed.

Lemma sm_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_meta_slot stT sc cnt ai mt p q). Qed.

Lemma sm_rdv o : rdv pans_mem o stF (rid, 13) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. unfold rdv. cbn [fst snd]. rewrite sm_cell_read by lia. reflexivity. Qed.

Lemma sm_stride_mod16 : get_stride (get_meta_rec stF mt) mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite sm_rec_mt, sm_stride. destruct (cnt =? 1).
  - replace (ml * 4096 - 16) with ((256 * ml - 1) * 16) by lia. apply Z_mod_mult.
  - rewrite Z.mul_comm. apply Z_mod_mult.
Qed.


Lemma sm_slot_ok (req nd : Z) :
  0 <= req < 2^32 -> req + 4 <= 16 * size_class sc ->
  r_len r0 = nd -> nd = 4096 * ml -> req + 20 <= nd -> 16 * size_class sc < 2^18 ->
  (cnt = 1 /\ nd < req + 20 + 4096 \/ 16 * size_class sc * cnt + 16 <= nd /\ nd < 16 * size_class sc * cnt + 16 + 4096) ->
  meta_slot stT mt ->
  slot_ok stF mt p r0 0 req
  /\ get_stride (get_meta_rec stF mt) = (if cnt =? 1 then nd - 16 else 16 * size_class sc)
  /\ 16 <= get_stride (get_meta_rec stF mt) /\ 16 + get_stride (get_meta_rec stF mt) <= nd.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g00N_S10Q10g0000p,4CE__O1g001Vp,4CE__O1g00V?S11g00TcS12g003RS13f2O2S14g0036S15f2g00QWS16g00?3S17g00R4S18g00?QS19O1O1S1:Q17Q18Q18Q18Q18Q18Q19O1O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2Q12g00K6S1Af3Q17Q1;O1S1BO2g00jSS1CQ17Q1=O1S1Dg00lFS1Ep,2scO1O2S1FO2g00NES1GQ10g01P_S1Hp,2r0O1f3O3Q1GQ10f4Q1CQ17Q18Q18Q18Q18Q18Q18Q18Q1>O1O1O1O1O1O1O1S1IO1S1Jp,2mlO2S1KO3Q12Q1Af6Q17Q18Q18g00RYS1LQ18Q19O1O1S1MO1O1S1NO1S1OO2f5O2Q15Q1FQ16Q1:Q17Q18Q1LQ1;O1S1PO1S1QO1S1RO2S1SO2g01G\S1TQ11Q1GQ10p,3cntQ17Q19O1O3S1UQ15f7Q1AQ1Af8Q1OO2Q1JO2O2O2Q11Q12Q1AQ1CQ1Fp,3cntO2S1VQ1DO2S1Wf7O2Q15f7Q1AQ1WQ1JO2S1XO2O2O2g01R6S1Yp,3stTp,2mtO2S1Zg01SVp,4CE__p,2scp,2SCO3Q11Q12Q17Q19O1Q1Ep,2scO1O2S1[Q12Q1Ep,2scO1Q17Q1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ19O1O1S1\O1O1S1]O1S1^O1O1O1O1O1O1O1S1_O1S1`O2S1aO2g007DS1bQ10Q1KQ10Q1GQ10g01U=S1cf0O1f0O3i202ndpB0120Q1bQ10g00Q7S1dg01VZS1eQ1KO1S1fQ16Q1:Q17Q18Q18Q1LQ19O1O1S1gO1S1hO1S1iO2O2Q10Q1GQ10Q1AQ1Kf0O2Q1KO3i211zpB0121S1jg00T;S1kQ1:Q1?O2S1lQ15Q13Q1:O2S1mQ12Q13Q1?O2Q15Q13Q1@O2pB1000S1npB1000S1oQ12Q13Q1:O2S1pg00U?S1qg00U[S1rQ1:Q1?f1O3pB0000i222HapB0122S1sQ1pQ1qQ12Q13Q1@O2pB1000S1tpB1122S1uQ1kQ1:Q17Q18Q18Q1\O1O1S1vO1S1wO2S1xQ1mQ12Q13Q1wO2Q15Q13Q16Q1:Q1wO2S1yO2pB1000S1zpB1000S1{Q1pQ1qQ1rQ1:Q1wf1O3pB0000pB0122S1|Q1pQ1qQ12Q13Q1yO2pB1000pB1122S1}Q1kQ1:Q1RO2S1~Q1mQ12Q13Q1RO2Q15Q13Q1SO2pB1000S20pB1000S21Q1pQ1qQ1rQ1:Q1Rf1O3pB0000pB0122S22Q1pQ1qQ12Q13Q1SO2pB1000pB1122S23p,2SCQ11Q12Q13p,2scO2S24Q15p,2scQ17Q18Q18Q1hO1O1O1S25O2S26O2S27Q11Q24Q26Q1GQ10Q1CQ1ep,2mlO1Q1JO2S28Q1fO3S29f0Q24Q26f6g00S>S2:g00VZg00W@Q13Q1:O2O2Q1meS2;O1S2<Q20f9Q2;O1S2=Q1zf<Q2;O1S2>Q1nQ10g00WaS2?g00XAS2@O1g00XmS2AQ2@O1g00YMS2BQ10f1O2S2Cg00YkS2DQ10O1g00][S2Eg00ZmS2FQ10O1g00[XS2Gg00\7S2HQ2Hg00\WS2Ig00^?S2JQ10g01W7S2KQ10g01WZS2LQ10g00`4S2MQ10Q19O2S2NO2g00^jS2OQ10Q1JO2S2PO3g01X=S2QQ2LQ10Q2KQ10Q2PQ2NO3S2RO2O4g00`WS2SO7g00cBQ2FQ10O1Q2IO2S2Tg00cdf0f2Q2:g00dVS2Ug00e6S2VO2Q1GQ2Ug00eVf0f2O2Q2VO3dg00fBQ10Q13f1O3O4S2Wi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126Q10Q1GQ10Q1CQ1ef0O1Q1JO2Q1eQ1CQ1Jf0O2S2XO1O3pB1126f0p,2mlO1i277__arithpB2127i286__sat6pB2128i296__sat4pB2129i2:6__sat2pB212:i2;2H0pB012;i2<1HpB012<f1f0O2n2001000010121000000i2=1apB212=i2>6__sat1pB212>pB212:i2?6__sat3pB212?pB2129i2@6__sat5pB212@pB2128Q29g00h^S2YQ10Q28Q10Q1GQ10Q1AQ1KQ1df0Q1JO2O2Q1KO3pB0121Q1bQ10Q13Q1jQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10Q1AQ1KQ13O2Q1KO3f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10g01XdS2ZQ10Q2RQ2OQ10Q13O2S2[O3Q2QQ2RO4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q1GQ10Q1AQ2XQ13O2Q2XO3pB1126f0p,2mlO1pB2127pB2128pB2129pB212:pB012;pB012<f1f0O2n2001000010121000000pB212=pB212>pB212:pB212?pB2129pB212@pB2128Q1dQ28Q1JO2g01YGQ1ep,2mlO1Q1JO2O6Q1ff0O6pB212<g00faS2\Q1fg00g?Q1iO1O2g00g]Q1fQ1iQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q13Q1iO2S2]f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ2?Q2@O1Q2AQ2@O1g00h@S2^Q10O1Q2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[g00_MS2_Q2OQ10Q1iO2S2`O4Q2SO7Q2TQ2WpB2123pB2124pB2125Q2]f0pB2127S2apB2128pB2129pB212:pB012;pB012<f1f0O2n2001000000121000000pB212=pB212>pB212:pB212?pB2129pB212@pB2128O3O6Q1GQ10Q1cQ1KO1Q1KO3ef:f5O6Q1GQ10Q1cf:O1f:O3Q1bg007bS2bg01Ygp,2scp,3cntp,2aip,2mlp,2mtp,1pO6S2cQ2bQ1GQ10g0040S2df0O1Q2UQ10g00iXp,3cntQ17Q19O1O2S2eg00AVS2ff<Q1DO2Q1Fn0100000020000S2gO3i2A1mpB012AQ1bQ10Q2UQ10Q2eQ2fQ1Cp,2mlQ1JO2Q1DO2S2hQ1Fn0100000020000Q10Q1GQ10f0Q2gO3pB0121Q2eQ2UQ2UQ1GQ10Q2UQ10f0Q2hQ1Fn0100000020000Q2UQ10f0Q2ff=Q1DO2Q1Fn0100000020000O3f0Q1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10Q2hQ2ffDQ1DO2S2iO3f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q10g01[[S2jQ2@g01\;S2kg01\gS2lQ10g01]PS2mQ10g01^9S2nQ10g01^ZQ19O1O2S2og01_8S2pQ10g01_aS2qg01`@S2rO1O2S2sO3Q2pQ10Q2rO2S2tO3g01`_S2uO2Q2?Q2@O1O3Q2AQ2@O1g01aKS2vQ10Q2BQ10f2O2S2wf1Q2^Q10O1O4S2xQ2DQ10O1g00ZIS2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2MQ10Q18Q19O1O2S2zQ2QQ2RO4Q2SO7g00PUS2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10g00a7S2|Q10Q2KQ10Q2NQ2PO3Q2OQ10Q1DO2S2}O3Q2QQ2|Q10Q2zQ2}O3S2~O4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126i2B4__x2pB012BQ10Q10Q1GQ10f1Q2XO3Q1GQ10Q2fQ1Cf1Q1JO2Q1DO2Q2ff2Q1DO2S30O3pB1000pB1126pB112Bf0fKp,2mlfFO3pB2127pB2128pB2129pB212:pB012;pB012<f1f0O2n2001000000121000000pB212=pB212>pB212:pB212?pB2129pB212@pB2128Q1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10Q1FQ1FO3f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2KQ10Q2}Q2NO3S31Q2QQ31O4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q1GQ10Q1CQ1Df0O2S32Q32O3pB1126f0Q1Ep,2scO1O1pB2127pB2128pB2129pB212:pB012;pB012<f1f0O2n2001000000121000000pB212=pB212>pB212:pB212?pB2129pB212@pB2128i2C1bn0112C01020101pB212CQ2dQ2cO1g01aiO6g009:p,3stFp,2mtO2S33g01ccS34O6Q1GQ10Q2dQ33O1S35Q2UQ10Q2eQ2ff;Q1DO2Q1Fn0100000020000O3Q1bQ10Q2gQ10Q11Q12Q1Df0O2S36Q11Q12Q1AQ1DQ1Cf0p,3cntO2O2f=O2Q11Q12Q1Af>Q1BO2S37f0O2Q11Q15Q2fQ2ff0Q1BO2f>O2Q16Q1:Q17Q1]O1S38O2S39O2Q10Q12Q1AQ1AQ32f?O2Q1BO2S3:f1O2Q15f1Q17Q18Q18Q18Q18Q1IO1O1O1O1O1S3;O2S3<pB1000i2D3offpB112DO2O2O2O2pB0121g01e]p,3cntQ17Q19O1O2g01f?S3=Q1UQ2eO2Q2eQ2UQ3=Q1UQ1GQ10Q35Q2UQ10f1Q2ff@Q1DO2S3>Q1Fn0100000020000O3Q11Q12Q1DQ2UQ10f2Q2ffAQ1DO2Q1Fn0100000020000S3?O2Q11Q12Q1AQ1DQ1CQ3?p,3cntO2O2fAO2Q11Q12Q1AfBQ1BO2S3@Q3?O2Q11Q15Q2fQ2fQ3?Q1BO2fBO2Q39O2Q10Q12Q1AQ1AQ32fCO2Q1BO2S3AQ2UQ10f3Q2ffBQ1DO2S3BQ1Fn0100000020000O2Q3<pB1000pB112DO2O2O2O2i2E3STRpB112Ef1Q1UQ1GQ10Q35Q3>O3Q1bQ10Q17Q19O1Q10Q11Q12Q1DQ3BO2S3CQ11Q12Q1AQ1DQ1CQ3Bf0O2O2fBO2Q11Q12Q1AfCQ1BO2S3DQ3BO2Q11Q15Q2fQ2fQ3BQ1BO2fCO2Q39O2Q10Q12Q1AQ1AQ32fDO2Q1BO2S3EQ2ffCQ1DO2O2Q3<pB1000pB112DO2O2S3FO2O2i2F3cntpB012FQ1TQ11Q1UQ15fAQ1AQ1AfBQ1OO2Q1JO2O2O2S3GQ11Q12Q1WfAO2Q15fAQ1XO2O2S3HQ11Q3CQ11Q12Q1AQ1DQ1CQ3BQ17Q19O1O2O2fBO2Q3FO2O2f9Q11Q1UQ15fBQ1AQ1AfCQ1OO2Q1JO2O2O2S3IQ11Q1UQ15fCQ1AQ1AfDQ1OO2Q1JO2O2S3JQ11Q12Q1DQ2iO2Q11Q12Q1AQ1DQ1CQ2iQ17Q19O1O2O2fDO2Q11Q12Q1AfEQ1BO2S3KQ2iO2Q11Q15Q2fQ2fQ2iQ1BO2fEO2Q39O2Q10Q12Q1AQ1AQ32fFO2Q1BO2S3LQ2ffEQ1DO2O2Q3<pB1000pB112DO2O2O2O2S3Mf0Q1UQ15fFQ1AQ1AfGQ1OO2Q1JO2O2S3Ng01fbS3OQ12Q1DQ2ffGQ1DO2S3PO2S3QQ11Q12Q1AQ1DQ1CQ3PQ17Q19O1O2O2fGO2S3RQ11Q12Q1AfHQ1BO2S3SQ3PO2S3TQ11Q15Q2fQ2fQ3PQ1BO2fHO2Q39O2S3UQ10Q12Q1AQ1AQ32fIO2Q1BO2S3VQ2ffHQ1DO2O2S3WQ3<pB1000pB112DS3XO2S3YO2S3ZO2S3[Q1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q1DQ2ffOQ1DO2S3\O2S3]f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1np-0Q10Q10Q2jQ2@g01g=S3^Q2lQ10Q2mQ10Q2oQ2pQ10Q2qQ2qQ2rO1O1S3_O2S3`O3S3aQ2tO3Q2kQ2lQ10Q2tQ3`O3Q2uO2O2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2vQ10Q2wf2Q2^Q10O1O4S3bf1Q2^Q10O1O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2QQ2KQ10Q2PQ2MQ10Q1;O2S3cO3S3dO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2Ig00]7S3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2OQ10Q17Q19O1O2S3fQ2_Q3cO4Q2SO7S3gg01JNS3hQ2FQ10O1Q2GQ2HQ2HQ2If4O6S3iO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2}Q2_Q2|Q10Q2NQ2}O3S3jO4Q2SO7O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012Bi2G4__p1pB012Gp-0Q10Q10Q1GQ10f0Q1CQ1Jf1O2O3Q11Q12Q17Q19O1f2O2S3kf3O2S3lQ12Q1DQ30O2pB1000pB1000pB1126pB112BpB112Gf0Q15p,2mlQ1yO2S3mp,2mlfVfQp,2MLO5pB2127S3ni2H6__sat7pB212HpB212@pB212?pB012;pB012<f1f0O2n2001000000121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212HQ3OQ3RQ3ZQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q1AQ1DQ1CQ3\Q17Q19O1O2O2fOO2S3of0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2}Q2KQ10Q3jQ3fO3O3Q2_Q2NO4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q12Q1AQ1DQ1CQ2ff0Q1DO2Q17Q19O1O2O2f0O2pB1126f0fVO1pB2127S3ppB212HpB212@pB212?pB012;pB012<f1f0O2n2001000000121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212HQ3OQ3TQ3YQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q1AfPQ1BO2S3qQ3\O2S3rf0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q10Q2?Q2@O1Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2NQ2OQ10Q1OO2S3sO3Q2_Q2zO4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2NQ2OQ10Q1BO2S3tO3S3uQ2_Q2~O4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BQ10Q10Q12Q1Af0Q1OO2f1O2Q12Q1Af1Q1BO2S3vQ30O2pB1000pB1126pB112Bf0fVfWfPO3pB2127S3wpB212HpB212@pB212?pB012;pB012<f1f0O2n2001000000121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212HQ3OQ3UQ3XQ1lQ1oQ1sQ1uQ1kQ1:Q38O2S3xQ1mQ12Q13Q38O2Q15Q13Q39O2pB1000S3ypB1000S3zQ1pQ1qQ1rQ1:Q38f1O3pB0000pB0122S3{Q1pQ1qQ12Q13Q39O2pB1000pB1122S3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q15Q2fQ2fQ2ffQQ1DO2Q1BO2fRO2Q39O2S3}f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yf?Q2;O1S3~Q1nQ10Q10Q2?Q2@O1Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2Ng00aZS40Q2ZQ10Q2ZQ10Q2zQ3sO3Q2PO3O4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2|Q10Q2|Q10Q3jQ3tO3Q2zO3Q40g00bAS41Q10Q2OQ10Q1:O2S42g00bdS43Q1]O1O3S44O4Q2SO7S45O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BQ10Q10Q15f0Q1AQ1Af1Q1OO2Q1JO2O2Q15Q2fQ2fQ2ff1Q1DO2Q1BO2f2O2Q39O2pB1000pB1126pB112Bf0fZfYfBO3pB2127i2I6__sat9pB212IpB212HpB212@pB212?pB012;pB012<f1f0O2n2001000000121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212Hi2J6__sat8pB212JpB212IQ10Q3WQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q15f9Q3;O2S46f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q10Q10Q2jQ2@Q2kQ2lQ10Q3`Q2lQ10Q2sg01giS47Q10g01hRS48Q10Q1DO2S49Q2tO3S4:O3S4;O3Q2uO2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2vQ10Q2^Q10O1f3Q2wO4S4<f1Q2vQ10Q2vQ10Q2BQ10f3O2S4=f3Q2^Q10O1O4S4>f3Q2^Q10O1O4O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2ZQ10Q31Q2MQ10Q1gO2S4?O3Q3tO3S4@Q2_Q2|Q10Q2MQ10Q1PO2S4AQ2}O3O4Q2SO7S4BQ2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q4AQ40Q2ZQ10Q2ZQ10Q4?Q3sO3Q2PO3O4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q2OQ10Q3;O2O4Q2SO7S4CO8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012Bi2K4__x3pB012KQ10Q10Q10Q12Q1AQ1AQ32f1O2Q1BO2S4DQ30O2Q15f3Q1AQ1Af2Q1OO2Q1JO2O2Q15f2Q3;O2pB1000pB1000pB1126pB112BpB112Kf0fXfYf@f?fAO5pB2127pB212HpB212@pB212?pB012;pB012<f1f0O2n2001000000121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212Hi2L4HoffpB012LpB012DO4O4O4O4i2M1XpB012Mi2N2_HpB012Nf1f0O2n2001000010121000000pB012<f0O1Q11Q12Q1WfBO2Q15fBQ1XO2O2S4EQ11Q12Q1WfCO2S4FQ15fCQ1XO2S4GQ3Mf0Q12Q1WfEO2S4HQ15fFQ1XO2S4IQ3OQ3QQ3[Q1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q3]f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ3npB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ3RQ3ZQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q3of0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ3ppB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ3TQ3YQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q3rf0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ3wpB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ3UQ3XQ1lQ1oQ1sQ1uQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q3}f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q1np-0p-0Q10Q10Q10Q10Q10Q2jQ2@Q3^Q2lQ10Q2mQ10g01i;Q10Q1gg01i\S4JQ10Q2nQ10Q1DO2Q19Q2nQ10Q13O2S4KO4O3Q2pQ10Q2qQ2qQ2qQ3_O1S4LO1S4MO1S4NO2S4OO3Q2lQ10Q2pQ10Q4LO2S4PQ3aO3O3S4QQ2kQ2lQ10Q4:Q2lQ10Q47Q10Q49Q4OO3S4RQ2lQ10Q4PQ2lQ10Q3`Q2sO3O3O3O3Q2uO2O2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2wf1Q2vQ10Q2BQ10f4O2S4Sf3Q2BQ10f5O2S4TO4O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2MQ10Q1LQ19O1O2S4UQ2QQ3fO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ3hQ2FQ10O1Q2GQ2HQ2HQ2If7O6S4VQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2MQ10Q1\O2S4WQ2_Q2OQ10Q1`O2S4XO4Q2SO7S4YO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q2ZQ10Q2ZQ10Q2KQ10Q2KQ10Q2}Q4WO3S4ZQ4UO3Q2}O3Q2PO3O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2QQ2KQ10Q2PQ2MQ10Q1MO2S4[O3S4\O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q2zO4Q2SO7S4]Q3hQ2FQ10O1Q2GQ2HQ2HQ2If8O6S4^O7Q2{Q2HO1Q45O8O8O8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012Ki2O4__x4pB012Oi2P4__x5pB012PpB012Gi2Q4__p2pB012Qp-0p-0Q10Q10Q10Q10Q10Q1GQ10f2Q17Q19O1O3S4_Q11f6Q12f5Q1`O2O2Q15f2Q1AQ1AQ1CQ1CQ1Df6O2f4O2Q1DO2Q1JO2O2Q1GQ10f3Q1CQ1Jf6O2S4`O3Q11Q12Q13f5O2f:O2Q15Q2fQ2fQ2ff5Q1DO2S4aQ1BO2f6O2Q39O2pB1000pB1000pB1000pB1000pB1000pB1126pB112BpB112KpB112OpB112PpB112GpB112Qf0Q15fZQ1@O2S4bQ1[Q1Ep,2scO1p,2mlp,3cntfZfYfIfOfBfTfWO<pB2127i2R7__sat10pB212RpB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JpB212IpB212RQ10Q3WQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q46f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1np-0p-0Q10Q10Q10Q10Q10Q10Q2jQ2@Q3^Q4QQ2kQ2lQ10Q4:Q2lQ10Q2pQ10Q2qQ2qQ4NO1S4cO1S4dO2S4eQ2lQ10Q4RQ2lQ10Q4PQ2lQ10Q3`Q47Q10Q49Q2sO3O3O3O3O3O3Q2uO2O2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2vQ10Q4=f2Q4SO4f1Q2vQ10Q2vQ10Q2BQ10f6O2S4ff6Q2^Q10O1O4f6Q4TO4O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ4BQ2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2zQ2QQ3fO4Q2SO7S4gQ2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4^Q4YO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q4AQ40Q2ZQ10Q2ZQ10Q2KQ10Q4ZQ2zO3Q2}O3Q2PO3O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q4AQ2QQ3dO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q4?O4Q2SO7S4hQ3hQ2FQ10O1Q2GQ2HQ2HQ2If9O6S4iO7Q2{Q2HO1Q4CO8O8O8O8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KpB012OpB012Pi2S4__x6pB012SpB012GpB012Qp-0p-0Q10Q10Q10Q10Q10Q10Q12Q1AQ1AQ32f3O2Q1BO2Q4aO2Q4_Q11f8Q12f6Q1`O2O2Q15f8Q1AQ1AQ1CQ1CQ1Df7O2f4O2Q1DO2Q1JO2O2Q1GQ10f9Q4`O3Q11Q12Q13f8O2f<O2Q15f6Q3;O2pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB112BpB112KpB112OpB112PpB112SpB112GpB112Qf0Q15fYQ1@O2S4jQ1[fXQ1Ep,2scO1fYp,2mlp,3cntf@f?fHfNfAfSfVO>pB2127pB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JpB012LpB012DO4O4O4O4i2T2X2pB012Ti2U2X1pB012Uf1f0O2n2011000010121000000pB012<f0O1n201100001021100011000p,3cntf1O6pB012Ei2V2E1pB012Vf0O1g01GCQ1UO1Q1GQ10Q35Q1FO3Q1TQ3GQ3HQ11Q12Q1DQ1FO2S4kQ11Q12Q1AQ1DQ1VO2S4lfBO2Q11Q12Q3DQ1FO2Q11Q15Q2fQ2fQ1FQ1BO2S4mfCO2Q39O2Q10Q12Q3EQ1FO2Q3<pB1000pB112DO2O2O2O2f9Q3IQ11Q1UQ3JQ11Q4kQ11Q12Q4lfDO2Q11Q12Q3KQ1FO2Q11Q15Q2fQ4mfEO2Q39O2Q10Q12Q3LQ1FO2Q3<pB1000pB112DO2O2O2O2S4nf0Q1UQ3NQ1lQ1oQ1sQ1uQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q4kQ11Q12Q4lfQO2Q11Q12Q1AfRQ1BO2Q1FO2Q11Q15Q2fQ4mfRO2Q39O2S4oQ10Q12Q1AQ1AQ32fSO2Q1BO2Q1FO2Q3<pB1000pB112DO2O2O2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q1np-0p-0Q10Q2?Q2@O1Q2AQ2@O1Q2vQ10Q2Cf1Q2^Q10O1O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2Ig01j=Q2FQ10O1Q2GQ2HQ2HQ2IQ4gO6Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ4gQ2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3fQ2_Q2zO4Q2SO7S4pQ3hQ2FQ10O1Q2GQ2HQ2HQ2If3O6S4qO7Q2{Q2HO1Q3iO8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012GpB012Qp-0p-0Q10Q1GQ10f0Q17Q19O1O3g01japB1000Q1GQ10f1Q17Q19O1O3Q3lf5pB1000pB1000pB1000pB1126pB112GpB112Qf0Q11Q4kQ11Q12Q4lfYO2Q11Q12Q1AfZQ1BO2Q1FO2Q11Q15Q2fQ4mfZO2Q39O2Q10Q12Q1AQ1AQ32f[O2Q1BO2Q1FO2Q3<pB1000pB112DO2O2O2O2Q12p,3cntQ1?O2S4rp,3cntfIfCp,3CNTO6pB2127pB212IpB212HpB212@pB212?pB012;pB012<f1f0O2n2001000010121000000pB212=pB212:pB212?pB2129pB212@pB2128pB212HpB212JpB212IpB012NpB012Mf1f0O2n2001000010121000000pB012<f0O1Q4EQ11Q4FQ4GQ4nf0Q4HQ4IQ3OQ4kQ11Q12Q4lfGO2S4sQ11Q12Q3SQ1FO2S4tQ11Q15Q2fQ4mfHO2Q39O2S4uQ10Q12Q3VQ1FO2S4vQ3<pB1000pB112DS4wO2S4xO2S4yO2Q1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q4kf0Q24Q26Q2<Q20Q2=Q1zQ2>Q1np-0p-0Q10Q10Q2jQ2@Q3^Q2tQ2kQ2lQ10g01k>Q10Q2tQ2lQ10Q47Q10Q4PQ2tO3Q2tO3O3Q2lQ10Q47Q10Q4PQ3`O3Q2lQ10Q4PQ3`O3O3O3Q2uO2O2Q2?Q2@O1O3Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3fQ2_Q2NO4Q2SO7S4zQ3iO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4pQ3hQ2FQ10O1Q2GQ2HQ2HQ2If5O6S4{O7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2}Q2_Q31O4Q2SO7O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012GpB012Qp-0p-0Q10Q10Q11Q12Q17Q19O1f0O2S4|f2O2Q11Q3kf4O2Q12Q1DQ1CQ1Df2O2S4}O2pB1000pB1000pB1126pB112BpB112GpB112Qf0Q4rQ1ap,3cntQ1Ep,2scO1fLp,3CNTO6pB2127pB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ4sQ4yQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q4lfOO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q10Q10Q2?Q2@O1Q2AQ2@O1Q2vQ10Q2wf1Q4=O4S4~Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2KQ10Q31Q2zO3S50Q2}O3Q2_Q4UO4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2}Q50O3Q2_Q4UO4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KQ10Q10Q10Q12Q1AQ1CQ32f1O2Q1DO2f2O2Q12Q1AQ1DQ1CQ1CQ1Df1O2S51f2O2O2f3O2pB1000pB1126pB112BpB112Kf0fVp,3cntQ1Ep,2scO1f@O4pB2127pB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ4tQ4xQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q3qQ1FO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1nQ10Q10Q2?Q2@O1Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3uQ2_Q2KQ10Q2}Q2zO3O4Q2SO7S52Q2{Q2HO1Q52O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BQ10Q10Q12Q1Af0Q1BO2Q51O2Q12Q3vQ4}O2pB1000pB1126pB112Bf0Q1Ep,2scO1fWfSO3pB2127pB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JQ3OQ4uQ4wQ1lQ1oQ1sQ1uQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q4of0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q1np-0p-0Q10Q10Q2jQ2@Q2kQ2lQ10Q47Q10Q49Q3`O3S53Q2lQ10Q2sQ2tO3S54O3Q2uO2Q2?Q2@O1O3Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ3iQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2_Q4XO4Q2SO7O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4]Q4{O7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2|Q10Q2|Q10Q31Q3tO3Q2zO3Q40Q44O4Q2SO7O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012GpB012Qp-0p-0Q10Q10Q11f2Q12f0Q1`O2O2Q11Q14f4O2Q15Q2fQ2fQ4}Q1BO2f3O2Q39O2pB1000pB1000pB1126pB112BpB112GpB112Qf0Q4bQ1[fZQ1Ep,2scO1fOfWO6pB2127pB212RpB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JpB212IpB212RQ10Q4vQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q46f0Q24Q26Q2<Q20Q2=Q1zQ2>Q1np-0p-0Q10Q10Q10Q2jQ2@Q2kQ2lQ10Q4PQ2lQ10Q53Q4;O3O3Q2uO2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q4<f1Q2vQ10Q2^Q10O1f3Q4=O4O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q4@Q2_Q4ZO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4{Q4YO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4hQ3hQ2FQ10O1Q2GQ2HQ2HQ2If6O6S55O7Q2{Q2HO1Q4CO8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KpB012GpB012Qp-0p-0Q10Q10Q10Q12Q4DQ4}O2Q11f4Q12f3Q1`O2O2Q11Q12Q13f3O2f6O2Q15f3Q3;O2pB1000pB1000pB1000pB1126pB112BpB112KpB112GpB112Qf0Q4jQ1[Q1Ep,2scO1fYf@f?fNfVO8pB2127pB212JpB2128pB2129pB012;pB012<f1f0O2n2001000000121000000pB212=pB212?pB2129pB212@pB2128pB212HpB212JpB012LpB012DO4O4O4O4pB012TpB012Uf1f0O2n2011000010121000000pB012<f0O1n201100001021100011000pB012Ei2W3NE1pB012Wf0O1i2X1ri2Y1ei2Z1nn10212C12X01021112Y1112Zf2O1pB212CpB212XQ35f0O6Q11Q12Q1DQ35O2S56Q11Q12Q1AQ1DQ1CQ35p,3cntO2S57O2S58f<O2Q11Q12Q1Af=Q1BO2Q35O2Q11Q15Q2fQ2fQ35Q1BO2S59f=O2Q39O2Q10Q12Q1AQ1AQ32f>O2Q1BO2Q35O2Q3<pB1000pB112DO2O2O2O2Q11Q56Q11Q12Q58f=O2Q11Q12Q37Q35O2Q11Q15Q2fQ59f>O2Q39O2Q10Q12Q3:Q35O2Q3<pB1000pB112DO2O2O2Q11g01kgS5:p,3stFp,2mtp,1pp,2r0Q13f?O6Q11Q1GQ10Q35Q2UQ10Q2eQ2ff>Q1DO2Q1Fn0100000020000O3Q11Q56Q12Q1AQ1DQ35O2S5;f>O2O2O2O2f0Q56Q11Q12Q58f@O2Q11Q12Q1AfAQ1BO2Q35O2Q11Q15Q2fQ59fAO2Q39O2Q10Q12Q1AQ1AQ32fBO2Q1BO2Q35O2Q3<pB1000pB112DO2O2O2Q11Q12Q58fAO2Q11Q12Q3@Q35O2Q11Q15Q2fQ59fBO2Q39O2Q10Q12Q3AQ35O2Q3<pB1000pB112DO2O2Q11Q5:p,3stFp,2mtp,1pp,2r0Q13fCO6Q11Q1GQ10Q35Q2UQ10Q2eQ3BQ1Fn0100000020000O3Q11Q56Q12Q5;fBO2O2O2O2f0Q12Q58fCO2Q11Q12Q3KQ35O2Q11Q15Q2fQ59fEO2Q39O2Q10Q12Q3LQ35O2Q3<pB1000pB112DO2O2Q11Q12Q1AfFQ1BO2Q35O2Q11Q15Q2fQ59fFO2Q39O2Q10Q12Q1AQ1AQ32fGO2Q1BO2Q35O2Q3<pB1000pB112DO2Q11Q5:p,3stFp,2mtp,1pp,2r0Q13fGO6Q11Q1GQ10Q35Q2UQ10Q2eQ2ffFQ1DO2Q1Fn0100000020000O3Q11Q56Q12Q5;fFO2O2O2O2f0Q12Q3SQ35O2Q11Q15Q2fQ59fIO2Q39O2Q10Q12Q1AQ1AQ32fJO2Q1BO2Q35O2Q3<pB1000pB112DO2Q11Q15Q2fQ59fJO2Q39O2Q10Q12Q1AQ1AQ32fKO2Q1BO2Q35O2Q3<pB1000pB112DQ11Q5:p,3stFp,2mtp,1pp,2r0Q13fKO6Q11Q1GQ10Q35Q2UQ10Q2eQ2ffJQ1DO2Q1Fn0100000020000O3Q11Q56Q12Q5;fJO2O2O2O2f0Q15Q2fQ59fLO2Q39O2Q10Q12Q1AQ1AQ32fNO2Q1BO2Q35O2Q3<pB1000pB112Dg01mGS5<p,2aiQ1lQ1oQ1sQ1uQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13p,2aiO2S5=Q12p,2aiQ38O2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q1np-0Q10Q10Q2jQ2@Q2kQ2lQ10Q3`Q54O3Q2uO2Q2?Q2@O1O3Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q2NO4Q2SO7S5>Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2_Q2|Q10Q2zQ3fO3S5?O4Q2SO7S5@O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ3iQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2zQ2_Q2OQ10Q1?O2S5AO4Q2SO7O7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ5>Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2_Q2OQ10Q38O2S5BO4Q2SO7O7O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012Gp-0Q10Q10Q11Q12Q13f0O2S5CQ12f0Q2ff1Q17Q19O1O2S5DO2S5EO2Q11f3Q12f2Q1?O2O2Q11Q14Q12f2Q38O2O2pB1000pB1000pB1126pB112BpB112Gf0Q12Q17Q19O1p,3cntO2S5Fp,3cntp,2aip,2AIp,3CNTO5pB2127i2[7__sat39pB212[i2\7__sat37pB212\i2]7__sat35pB212]i2^7__sat33pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=i2_7__sat32pB212_pB212^i2`7__sat34pB212`pB212]i2a7__sat36pB212apB212\i2b7__sat38pB212bpB212[O2Q11Q11Q12Q17Q19O1g00FcS5Gp,2aiO1O2Q15Q5Gp,2aiO1Q1@O2S5HO2S5IQ12Q16Q1:p,2aiO2S5JQ5Gp,2aiO1O2S5KO2Q11Q5IQ5KQ11Q5:p,3stFp,2mtp,1pp,2r0Q13fPO6Q11Q1GQ10Q35Q2UQ10Q2eQ3\Q1Fn0100000020000O3Q11Q56Q12Q5;fOO2O2O2O2f0Q5IQ5KQ5<Q2fp,3cntQ17Q19O1O2S5LQ1lQ1oQ1sQ1uQ1kQ1:p,2aiO2S5MQ1mQ5=Q15Q13Q5JO2pB1000S5NpB1000S5OQ1pQ1qQ1rQ1:p,2aif1O3pB0000pB0122S5PQ1pQ1qQ12Q13Q5JO2pB1000pB1122S5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13Q5LO2S5RQ12Q5LQ38O2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NfBQ2;O1S5SQ1nQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4zQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2_Q5AO4Q2SO7S5TO7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q2|Q10Q2NQ3fO3S5UO4Q2SO7S5VQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q5UQ2_Q5BO4Q2SO7O7O8Q2TQ2WpB2123pB2124pB2125pB0126Q10Q11Q4|Q12f0Q1?O2S5WO2Q11Q12Q13Q5DO2S5XQ12Q5DQ38O2O2pB1000pB1126f0p,3cntp,3CNTO2pB2127i2c7__sat41pB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[i2d7__sat40pB212dpB212cO2Q11Q11Q12Q17Q19O1Q5GQ5LO1S5YO2S5ZQ15Q5YQ1@O2O2S5[Q12Q16Q1:Q5LO2S5\Q5YO2S5]O2Q11Q5[Q5]Q11Q5:p,3stFp,2mtp,1pp,2r0Q13fUO6Q11Q1GQ10Q35Q2UQ10Q2eQ2ffTQ1DO2Q1Fn0100000020000O3Q11Q56Q12Q5;fTO2O2O2O2f0Q5[Q5]Q10Q10Q10Q11Q12f2f1O2Q12Q2ff3f1O2Q2ff2f1O2O2pB1000S5^Q12Q2ff2f0O2Q2ff1f0O2O2Q12f3f2O2S5_pB1000Q5_Q12Q2ff4f2O2Q2ff3f2O2O2pB1000g01oEf2f1f0O3f1n2001000000120000000i2e1ppB012epB012ApB012ZQ10Q10Q10Q5^pB112epB112ApB112Zf0Q16Q1:Q1Ap,2aiQ17Q19O1O2S5`O2Q16Q1:Q1AQ5LQ17Q19O1O2S5aO2Q17Q19O1g01olQ1:Q5`Q5aQ1kQ1:Q5LO2S5bQ1mQ5RQ15Q13Q5\O2pB1000S5cpB1000S5dQ1pQ1qQ1rQ1:Q5Lf1O3pB0000pB0122S5eQ1pQ1qQ12Q13Q5\O2pB1000pB1122S5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1mf0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nfEQ2;O1S5gQ5cQ2?Q2@O1Q2AQ2@O1Q2^Q10O1Q2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q40Q42O4Q2SO7Q2TQ2WpB2123pB2124pB2125Q1mf0pB2127i2f7__sat43pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212ci2g7__sat42pB212gpB212fQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q5`Q5aO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q10Q2?Q2@O1Q2AQ2@O1Q2xQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ3iQ5@O7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2NQ3fO3Q2_Q2ZQ10Q5?Q3fO3O4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012Gp-0Q10Q10Q11f2Q5EO2Q12Q1Af1Q17Q19O1O2Q1AQ2ff2Q17Q19O1O2Q17Q19O1O2O2pB1000pB1126pB112BpB112Gf0Q5=p,3cntp,2aip,2AIO4pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO5O4pB212<Q12Q5Gp,2aiO1Q5YO2S5heQ5hQ3OQ5:p,3stFp,2mtp,1pp,2r0Q13fYO6Q11Q1GQ10Q35Q2UQ10Q2eQ2ffXQ1DO2Q1Fn0100000020000O3S5iQ11Q56Q12Q5;fXO2S5jO2S5kO2g020Sp,3stFp,2mtp,1pp,2r0Q13fYQ1bQ2bQ2cQ2bQ1Gg0223S5lg023If0O1g00CNS5mg00D0S5np,1pO2S5oO3pB012AQ2:Q5lQ5oO2Q33Q34O6Q1bg01=jS5pg01=LS5qg01>\S5rg01?oS5sg024`S5tO4S5ug026:S5vp,3stTO1Q5uQ1Gg01<6S5wQ5tO1g01=8S5xQ5qQ5tQ5ug01@kS5yQ5qQ5rQ5sQ5tO4g01AdS5zQ5qQ10p,1pO3S5{f0O6Q5mQ5tp,2r0O2O3i2h1gpB012hp,3HrTQ5vp,3stFO1g01ERS5|Q1GQ5uQ5vp,3stFO1Q5vp,3stTO1O3Q11Q1GQ5pQ5qQ5rQ5sg027UO4g028oS5}p,3stFO1Q5}g00Ljp,1pp,3stTO2O1O3Q11Q1GQ5pQ5ng01>>Q5qQ5rQ10g01?5S5~O4S60g01?NQ5qQ5rQ5sQ10Q5~g01@MO6S61g02:IS62O4S63g02;aS64p,3stFO1g02=;Q5nQ62Q63g02=OQ5nQ62Q63g02=kQ5nQ60Q61Q62O4O4p,1pg02>KQ5mQ5np,2mtO2Q2\p,2aiQ38O2O2S65Q64p,3stTO1O7O3Q11Q1GQ5pQ5nQ60Q61g02?cO4g02A;S66p,3stFO1Q66p,3stTO1O3Q11Q1GQ5qg02BTS67p,3stFO1Q67p,3stTO1O3Q11Q1GQ5qg02ClS68p,3stFO1Q68p,3stTO1O3Q11Q1GQ2Ag01<XS69Q10Q10O2O1g02EHS6:p,3stFO1Q6:p,3stTO1O3Q11Q1Gg02Fdg02H@S6;g02IWS6<p,3stFO1O1Q6;Q6<p,3stTO1O1O3Q11Q1GQ10g02JlS6=Q6<p,3stFO1O1Q6=Q6<p,3stTO1O1O3Q1GQ5lg02LLS6>Q6<p,3stFO1O1Q6>Q6<p,3stTO1O1O3O2O2O2O2O2O2O2O2g02MnO3O6p,3Hk0Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q13Q13O2S6?f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ2?Q2@O1Q2AQ2@O1Q2^Q10O1Q2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q2[O4Q2SO7S6@Q2TQ2WpB2123pB2124pB2125Q6?f0pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ12Q13g01BAS6AQ5qQ10g01ADS6BQ5qQ10p,3ridQ13O4S6CO3S6DO2eQ12Q13Q6AQ5qQ10p,1pO3S6EO2eQ2:Q10Q13O2Q1bQ2bQ2cQ2bQ11Q6?Q12Q13g00mbS6Ff0O1O2O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q6?Q5RO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4zQ4qO7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ6@Q5VO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012Gp-0Q10Q11Q4|f1O2Q11Q6?Q5XO2pB1000pB1126pB112Gf0Q4rp,3cntp,3CNTO3pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ11Q6?Q12Q13Q6FQ2cO1S6GO2O2eQ33Q34O6Q1bQ2bQ2cQ2bQ15Q6Ff0O1Q1?O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q15Q5LQ1?O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4qQ5TO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q5UQ40Q5AO4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012Gp-0Q10Q11f1Q5WO2Q15Q5DQ1?O2pB1000pB1126pB112Gf0Q5Fp,3cntp,3CNTO3pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ15Q6GQ1?O2eQ33Q34O6Q1bQ2bQ2cQ2bQ1GQ10Q5LQ6Ff0O1O3pB012AQ2:Q10Q6GO2Q33Q34O6Q1GQ10Q5LQ6FQ33O1S6HO3Q2YQ10Q5LQ10Q12Q1AQ1AQ6EQ1DO2S6IQ1CQ35Q1Af0Q17Q19O1O2O2O2Q1cQ1Hp,2r0O1O1O2pB0121Q1bQ10fYQ10Q12Q1AQ6IQ1CQ35Q5aO2S6JO2S6KQ1cf0O1O2pB0121Q1bQ10fYQ10Q12Q6Kf0O2pB0121Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10p,3cntQ5aO3S6Lf0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ2QQ2ZQ10Q5UQ3fO3O4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q1GQ10f0Q1AQ2ff0Q17Q19O1O2Q17Q19O1O2O3pB1126f0p,3cntO1pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ6LQ2YQ10p,3cntQ10Q12Q1AQ1AQ13Q1DO2S6MQ1CQ35f0O2O2f[O2pB0121Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q1AQ6MQ57O2fhO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q10Q10Q2?Q2@O1Q2AQ2@O1Q4~Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2}Q2KQ10Q2NQ2zO3S6NO3Q2_Q4UO4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2ZQ10Q2[Q2}O3S6OQ6NO3Q2_Q4UO4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KQ10Q10Q10Q12Q1AQ1DQ1Cf0f1O2O2f2O2Q12Q1AQ6MQ1Cf1f2O2O2f3O2pB1000pB1126pB112BpB112Kf0frp,3cntQ35f^O4pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ5af0O6pB212<Q12Q1AQ1AQ6DQ1DO2S6PQ6JO2fYO2eQ12Q6KfYO2eQ1cfYO1fNO6Q1Hp,2r0O1fUO6Q6Hf0O6pB212<fHg02Off<Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q13fgO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ5>Q4qO7Q2{Q2HO1Q5>O8Q2TQ2WpB2123pB2124pB2125pB0126pB012Gp-0Q10Q11Q5Cf1O2Q12Q13f1O2S6QpB1000pB1126pB112Gf0Q15fqQ1@O2S6RfqfnO3pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212ff@Q69Q5qQ10O2S6SQ62Q1GQ5wQ62O1Q5xQ6SQ62Q63Q5yQ5nQ60Q61Q62O4S6Tf1Q64p,3stFO1O6Q5mQ62f0O2O3Q1GQ5qQ5zQ5qQ10f2O3Q5{O3Q69Q5qQ10Q1GQ5wQ62O1Q5xQ6SQ62Q63Q6Tf0Q64p,3stFO1O6Q5mQ62f3O2O3Q1GQ5qQ5zQ5qQ10f1O3Q5{O3Q1TQ12Q1AQ6AQ5qQ10f2O3S6UQ17Q1PO1S6VO2Q2fQ1AQ6IQ1CQ35Q13O2S6WO2S6XQ1BO2S6YO2Q12Q2fQ1AQ6XQ35O2Q1BO2S6ZQ6UO2O2i2i2HfpB112ii2j3Hb'pB112jf3Q5qQ10Q1GQ5wQ62O1Q5xQ6SQ62Q63Q6TQ6BQ5qQ10f1f0O4Q64p,3stFO1O6Q5mQ62f6O2O3Q1GQ5qQ5zQ5qQ10Q6BQ5qQ10f2f1O4O3Q5{O3Q1bQ5qp,3ridQ5qQ1GQ5wQ62O1Q5xQ6SQ62Q63Q6TQ6BQ5qQ10f0f3O4Q64p,3stFO1O6Q5mQ62f9O2O3Q1TQ12Q1AQ6AQ5qQ10Q6BQ5qQ10f1f4O4O3S6[Q6VO2Q6YO2Q12Q6ZQ6[O2O2pB112ji2k2b1pB012kQ1GQ5wQ62O1Q5xQ6SQ62Q63Q6TQ6BQ5qQ10p,3ridf2O4S6\Q64p,3stFO1O6Q5mQ62f8O2O3g02Qff3f9f0O3Q11Q1GQ10f3Q13O3Q1GQ62f9Q65O3O2Q11Q1GQ10f4Q13O3Q1GQ62f:Q65O3Q1TQ12Q1AQ6AQ5qQ10Q6BQ5qQ10p,3ridf5O4O3S6]Q6VO2Q6YO2Q12Q6ZQ6]O2O2f0Q1GQ10f6Q13O3Q1bQ10Q13Q10Q1GQ5wQ62O1Q5xQ6SQ62Q63Q6TQ6BQ5qQ10p,3ridf0O4S6^Q64p,3stFO1O6Q5mQ62f>O2O3Q1GQ62f?Q65O3Q1TQ12Q1AQ6AQ5qQ10Q6\O3S6_Q6VO2Q6YO2Q12Q6ZQ6_O2O2pB1000pB112ji2l2b2pB012lQ1GQ5wQ62O1Q5xQ6SQ62Q63Q6TQ6CQ64p,3stFO1O6Q5mQ62f=O2O3Q1GQ62f>Q65O3g02SdQ12Q1AQ13Q6VO2S6`Q2fQ1AQ6MQ6WO2S6aQ1BO2S6bO2S6cQ12Q2fQ1AQ6aQ35O2Q1BO2S6dQ13O2Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q6cf0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2[Q2OQ10Q6VO2O3Q2_Q2|Q10Q2ZQ10Q6OQ2KQ10Q2NQ2[O3O3S6eQ3tO3S6fO4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q12Q6`Q2fQ1AQ6MQ1Cf0Q13O2O2S6gQ1BO2S6hO2pB1126f0Q35O1S6ipB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO3Q1TQ12Q1AQ6DQ6VO2S6jQ2fQ1AQ6PQ6WO2S6kQ1BO2S6lO2Q12Q2fQ1AQ6kQ35O2Q1BO2Q6DO2O2eQ1TQ12Q6jQ6YO2Q12Q6ZQ6DO2O2epB012NpB012jf7f0f4O7pB012<f1f0O2n2001000010121000000pB212=pB012jf3f0f1O7pB012ipB012jpB012lpB012kf1f0O2n200112e01012112Z121f1f0O2pB012ipB012ji2m2ghpB012mi2n2b'pB012nQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10Q1iQ6bO3S6mf0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2`Q2QQ6fO4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q1GQ10Q1iQ6hO3pB1126Q6ipB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ6mQ2YQ10Q1iQ10Q1Gg02T>S6ng02UYS6og02W4S6pp,3stFp,3ridO2S6qf0O2g02XPS6rQ13O1O3pB0121Q1bQ6nQ2UQ6ng02YkS6sQ1iQ1iO2g02ZHS6tQ13O1Q6rQ13O1n0100000020000Q6nQ1GQ6nf0Q6rQ13O1O3i2o1cpB012oS6uQ2:Q6nQ6rQ13O1O2S6vQ6oQ6qQ1iO2g02[cS6wQ1iQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q2]f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ2apB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO2O6Q6bf0O6pB212<Q1GQ6nQ6oQ6pp,3stFQ5zQ5qQ10Q6CO3S6xO2S6yQ6lO2Q6rQ13O1O3eQ1GQ6nQ6oQ6pp,3stFQ5{O2S6zQ6YO2Q6rQ13O1O3eQ10Q5CQ12Q1AQ1AQ51f[O2Q1BO2Q35O2Q1bQ10Q13Q10Q15g02]`S6{Q1Af0Q1CQ1Df3O2O2Q1DO2Q3;O2pB0121Q1bQ10Q4}Q10Q15Q6{f0Q1DO2Q3;O2pB0121S6|Q1bQ10Q1Cf2Q1DO2S6}Q6|Q1bQ10f2Q10Q15f0Q3;O2pB0121f>f2f0O2Q6{Q6}Q1DO2g02^=f2Q1DQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26g02^]Q1DQ13O2S6~f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ2?Q2@O1Q2AQ2@O1Q2^Q10O1Q2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2}g02_9Q2[O4Q2SO7Q2TQ2WpB2123pB2124pB2125Q6~f0pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO3O6Q4}g02_`Q1Df2O2O6Q1AQ13Q4}O2g02`BQ4}O1O6Q6Wg02`cQ35O1O6i2p2OFpB012pi2q2O0pB012qpB012DQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1GQ10Q1DQ6aO3S70f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2}Q2QQ6eO4Q2SO7Q2TQ2WpB2123pB2124pB2125pB0126Q10Q1GQ10Q1DQ6gO3pB1126Q6ipB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ70Q2YQ10Q1DQ10Q1GQ5wQ69Q5nQ10O2S71O1S72Q5xQ6SQ71Q5pQ5nQ60Q61Q71O4S73Q5yQ5nQ60Q61Q71O4S74Q6^g01B^S75p,3stFO1O6Q5mQ71Q6BQ5nQ10p,2mtQ13O4O2S76O3pB0121g02aDQ2YQ2bQ33Q2bQ15Q13Q2df0O1O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q15Q13Q35O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2}Q2_Q2NO4Q2SO7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q40Q2NO4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126Q10Q36Q15Q13f1O2pB1000pB1126f0Q35faO2pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ2cQ34O6O1Q6af0O6pB212<Q1GQ72Q5xQ6SQ71Q73Q74Q6BQ5qQ10Q6xQ6kO4Q75p,3stFO1O6Q76O3eQ1GQ72Q5xQ6SQ71Q73Q74Q6BQ5qQ10Q5{Q6XO4Q75p,3stFO1O6Q76O3eQ5|Q1ZQ1Yp,3stFp,2mtO2S77pB1000Q77Q1ZpB1000g02c=p,2mtO1fOO4Q1bQ2bQ2cQ2bQ11Q12Q13g01OFS78f0O1O2Q15Q78f0O1Q1@O2O2pB012AQ1lQ1oQ1sQ1uQ5bQ5dQ5eQ5fQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13Q2fQ5Gp,2aiO1Q17Q19O1O2S79O2Q15Q79Q1@O2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ5cQ5gQ1nQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4zQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q41Q10Q42Q43Q1>O1O3S7:O4Q2SO7S7;O7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ5VQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q5UQ40Q7:O4Q2SO7O7O8Q2TQ2WpB2123pB2124pB2125pB0126Q10Q11Q4|Q15f0Q1@O2O2Q11Q5XQ15Q5DQ1@O2O2pB1000pB1126f0Q5Gp,2aiO1fOO2pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ11Q12Q13Q78Q2cO1S7<O2Q15Q7<Q1@O2O2eQ33Q34O6Q1bQ2bQ2cQ2bQ11Q12Q13g02e:S7=f0O1O2Q15Q7=f0O1Q1@O2O2pB012AQ1lQ1oQ1sQ1uQ5bQ5dQ5eQ5fQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13Q2fQ5YQ5Gp,2aiO1O2S7>O2Q15Q7>Q1@O2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ5cQ5gQ1np-0p-0p-0p-0Q10Q10Q10Q10Q2jQ2@Q2kQ2lQ10Q2pQ10Q4MO2S7?Q2lQ10Q4PQ2tO3O3Q2uO2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2vQ10Q4Sf2Q2^Q10O1O4f1Q4=O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2zQ2_Q2NO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ55Q7;O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4pQ4VO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q3cO4Q2SO7S7@Q4^O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3fQ2_Q4UO4Q2SO7S7AQ4iO7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q2|Q10Q2NQ2zO3S7BO4Q2SO7Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q7BQ40Q7:O4Q2SO7O7O8O8O8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KpB012OpB012GpB012Qi2r4__p3pB012ri2s4__p4pB012sp-0p-0p-0p-0Q10Q10Q10Q10Q12f1f0O2Q11f5Q15f1Q1@O2O2Q11Q12Q17Q19O1f3O2f7O2Q11Q12Q13f6O2f9O2Q11Q12Q17Q19O1f6O2f;O2Q11Q12Q13Q2ff5f6O2S7CO2Q15Q7CQ1@O2O2pB1000pB1000pB1000pB1000pB1000pB1126pB112BpB112KpB112OpB112GpB112QpB112rpB112sf0Q4rQ12p,2aiQ5LO2S7DQ5HQ5Zp,2aip,3cntQ5Gp,2aiO1Q5YfHfJfOp,2AIp,3CNTO=pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ11Q12Q13Q7=Q2cO1S7EO2Q15Q7EQ1@O2O2eQ33Q34O6Q1bQ2bQ2cQ2bQ11Q12Q13g02fSS7Ff0O1O2Q15Q7Ff0O1Q1:O2O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13Q17Q19O1O2Q15Q17Q19O1Q1:O2O2S7Gf0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cQ2?Q2@O1Q2AQ2@O1Q2^Q10O1Q2DQ10O1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q3fO4Q2SO7Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3fQ40Q42O4Q2SO7O7Q2TQ2WpB2123pB2124pB2125Q7Gf0pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ11Q12Q13Q7FQ2cO1S7HO2Q15Q7HQ1:O2O2eQ33Q34O6Q1bQ2bQ2cQ2bQ11Q12Q13g00o>S7If0O1O2Q15Q7If0O1Q16Q1:Q17Q18Q1NO1S7JO1S7KO2S7LO2O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ1kQ1:Q7KO2Q1mQ12Q13Q7KO2Q15Q13Q7LO2pB1000S7MpB1000Q1pQ1qQ1rQ1:Q7Kf1O3pB0000pB0122Q1pQ1qQ12Q13Q7LO2pB1000pB1122Q5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q11Q12Q13p,2mlO2Q15p,2mlQ7LO2O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ7MQ5gQ1nfHQ2;O1Q5cQ10Q2?Q2@O1Q2AQ2@O1Q2CQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ4zQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q41Q10Q42Q43Q1vO1O3O4Q2SO7O7Q2{Q2HO1Q3eQ2FQ10O1Q2GQ2HQ2HQ2IQ5>Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q41Q10Q42Q43Q7JO1O3O4Q2SO7O7O8Q2TQ2WpB2123pB2124pB2125pB0126Q10Q11Q4|Q15f0Q1yO2O2Q11Q6QQ15f1Q7LO2O2pB1000pB1126f0p,2mlp,2MLO2pB2127i2t7__sat45pB212tpB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fi2u7__sat44pB212upB212tQ11Q12Q13Q7IQ2cO1S7NO2Q15Q7NQ7LO2O2eQ33Q34O6Q1bQ2bQ2cQ2bQ1TQ11Q12Q13g010XS7Of0O1O2Q15Q7Of0O1Q25O2O2Q11Q1GQ10Q7Of0O1Q17Q1^O1S7PO3Q11Q1GQ10Q6Ff0O1Q13O3Q15Q13Q7If0O1O2O2O2O2pB012AQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q1TQ27Q11Q1GQ10p,2scQ7PO3Q11Q1GQ10Q6GQ13O3Q15Q13Q7NO2O2S7QO2S7RO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0p-0p-0Q10Q10Q10Q2?Q2@O1Q2AQ2@O1Q2vQ10Q2vQ10Q2wf3Q2^Q10O1O4f1Q4>O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2NQ40Q2OQ10Q25O2O4Q2SO7S7SQ2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ5>Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q4[O4Q2SO7Q4{O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ3gQ55O7Q2{Q2HO1g02goQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ5>Q7SO7Q4VO7O8O8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KpB012GpB012QpB012rp-0p-0p-0Q10Q10Q10Q15f0Q25O2Q6QQ11Q12Q13f4O2S7Tf5O2Q11Q12Q17Q19O1f4O2f7O2Q1TQ11Q7TQ15f4Q25O2O2f9O2pB1000pB1000pB1000pB1000pB1126pB112BpB112KpB112GpB112QpB112rf0Q7RQ4rQ7Dp,2aip,3cntp,2scf7f8p,2AIp,3CNTO:pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000010121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fQ1TQ11Q12Q13Q7OQ2cO1S7UO2Q15Q7UQ25O2O2Q11Q1GQ10Q7UQ7PO3Q7QO2O2eQ33Q34O6g02hSQ33O1Q10Q11Q12Q6Xf0O2Q15f0Q6ZO2O2Q1bQ6nQ2UQ6nQ6sf1Q1iO2S7VQ6tQ13O1Q6rQ13O1n0100000020000Q6ug02j1Q2UQ7Vg02jMS7WQ10Q10Q11Q1GQ2UQ6sf1f0O2Q7WO3Q12f1f2O2S7XpB1000Q12f0f1O2Q1GQ2UQ6sf2f1O2Q7WO3pB1000S7YQ7XQ1GQ2UQ6sf3f2O2Q7WO3pB1000g02jmf1f0O2f0n2001000000120000000i2v1ypB012vi2w1xpB012wQ10Q10Q7YpB112vpB112wf0f2Q1iQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q1if@O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q10Q2?Q2@O1Q2AQ2@O1Q2vQ10Q2^Q10O1f1Q2vQ10Q2^Q10O1f2Q3bO4O4S7ZQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q6OQ2KQ10Q2MQ10Q1LQ1MO1O2Q2[O3O3Q2_Q2NO4Q2SO7Q3iO7S7[Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2`Q2_Q2NO4Q2SO7O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012Gp-0Q10Q10Q11Q12Q1AQ6MQ1Cf1Q13O2O2f0O2f2O2S7\Q12Q1if1O2pB1000pB1126pB112BpB112Gf0Q15fJQ6dO2Q35fJfIO4pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO3pB212<O4Q1GQ2UQ7WQ7VO3Q2YQ2UQ7WQ2UQ1GQ6nQ2UQ6nf0Q6tQ13O1Q6rQ13O1n0100000020000Q6rQ13O1O3pB012CQ6vQ6sf2Q1iO2f0O6pB212<Q6oQ6qf1O2Q6wf1Q5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q13f?O2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0Q10Q10Q2?Q2@O1Q2AQ2@O1Q7ZQ2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ7[Q2{Q2HO1Q5>O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012Gp-0Q10Q10Q7\Q6QpB1000pB1126pB112BpB112Gf0Q15fIQ6dO2Q35fIfHO4pB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO2O6Q1GQ6nQ6oQ6yf1O2Q6rQ13O1O3eQ1GQ6nQ6oQ6zf1O2Q6rQ13O1O3ei2x2HopB012xi2y1opB012ypB012NONQ3OQ5iQ5kfLQ3OQ56Q5jfHQ5bQ5dQ5eQ5fQ1lQ1oQ1sQ1uQ5MQ5OQ5PQ5QQ3xQ3zQ3{Q3|Q1xQ1{Q1|Q1}Q1~Q21Q22Q23p,2SCQ27Q11Q24Q26Q12Q5;ffO2f0Q24Q26Q2<Q20Q2=Q1zQ2>Q3yQ3~Q5NQ5SQ1nQ5gQ5cp-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q2jQ2@Q3^Q2pQ10Q2qQ2qQ4dO1S7]O1S7^O2S7_Q2kQ2lQ10Q47Q10Q48Q10Q17Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q7JO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7`O1O1O1O1O1O2Q47Q10Q2tQ2lQ10Q2pQ10Q2qQ2qQ7^O1O1S7aO2Q2pQ10Q7]O2S7bO3S7cO3O3Q2lQ10Q47Q10Q48Q10Q17Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1LQ1LQ18Q1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7dO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S7eQ47Q10Q7cQ2lQ10Q2mQ10Q2oQ7bO3Q2sO3S7fO3O3Q2lQ10Q47Q10Q7eQ47Q10Q7cQ2lQ10Q7_Q7bO3O3O3Q2lQ10Q47Q10Q48Q10Q17Q7`O1O2Q47Q10Q7cQ4eO3O3Q2lQ10Q47Q10Q7eQ47Q10g02kMQ10Q4JQ10Q2nQ10Q17Q19O1O2Q19Q4KO4O2S7gQ7?O3O3Q2lQ10Q47Q10Q7eQ47Q10Q7gQ4PO3O3Q2lQ10Q47Q10Q48Q10Q17Q1LQ1LQ1LQ18Q18Q1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1LQ1PO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q47Q10Q2pQ10Q2qQ2qQ7aO1S7hO1O2S7iQ7fO3O3Q2lQ10Q47Q10Q48Q10Q17Q7dO1O2Q47Q10Q7iQ4OO3O3Q2lQ10Q47Q10Q7eQ47Q10Q2pQ10Q7hO2Q7fO3O3Q2lQ10Q47Q10Q7eQ47Q10Q2pQ10Q4cO2S7jQ7fO3O3Q47Q10Q48Q10Q17Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1LQ18Q18Q18Q1LQ1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q47Q10Q7jQ7cO3O3O3O3O3O3O3O3O3O3O3O3Q2uO2O2Q2?Q2@O1O3Q2AQ2@O1Q2vQ10Q2vQ10Q2vQ10Q2BQ10f7O2f4Q2^Q10O1O4f2Q2^Q10O1O4f1Q2vQ10Q4Tf3Q4fO4O4Q2DQ10O1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q42O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2Ig02l6Q2FQ10O1Q2GQ2HQ2HQ2IO5Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q7:O4Q2SO7O8O8Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q4WQ3tO3S7kQ2_Q2NO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2}Q2KQ10Q2NQ4UO3O3Q2_Q2zO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2KQ10Q2}Q2MQ10Q1<O2O3S7lQ40Q41Q10Q42Q43Q1QO1O3O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q4WQ3sO3Q2_Q2zO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2zQ2QQ4\O4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q7kQ2_Q7lO4Q2SO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2[Q2_Q4WO4Q2SO7Q4iO7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3fQ2_Q4[O4Q2SO7Q3hQ2FQ10O1Q2GQ2HQ2HQ2If:O6O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ7@Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q3cQ2_Q2|Q10Q4UQ3fO3O4Q2SO7O7Q2{Q2HO1Q2yQ2FQ10O1Q2GQ2HQ2HQ2IQ3eQ2FQ10O1Q2GQ2HQ2HQ2IQ7AQ3hQ2FQ10O1Q2GQ2HQ2HQ2If;O6O7Q2{Q2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2JQ10Q2ZQ10Q2}Q2NO3Q2_Q2zO4Q2SO7O8O8O8O8O8O8O8O8O8O8O8Q2TQ2WpB2123pB2124pB2125pB0126pB012BpB012KpB012OpB012PpB012Si2z4__x7pB012zpB012GpB012QpB012rp-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q1pQ1tpB1000Q12Q1Af6Q1BO2f1O2Q12Q1AQ1DQ1Cf2f4O2O2f3O2Q15Q1CQ1Df9O2Q1SO2Q12Q1Af9Q1OO2f5O2Q1GQ10f6Q1CQ1Jf9O2O3Q12Q1Af;Q1BO2Q1CQ1Df<O2O2Q11Q12Q13f<O2S7mf>O2Q11Q12Q17Q19O1f<O2S7nf@O2Q11Q7mQ12f<Q2ff;Q17Q19O1O2O2O2Q11Q7nfCO2Q12Q1AQ1Df;O2f<O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB112BpB112KpB112OpB112PpB112SpB112zpB112GpB112QpB112rf0Q4rQ3mQ6RQ1Ep,2scO1fqp,2mlp,2aip,3cntfpQ35fDfXf\fifjfkfmfnp,2MLp,2AIp,3CNTOEpB2127pB212fpB212cpB212[pB212\pB212]pB212^pB012;pB012<f1f0O2n2001000000121000000pB212=pB212_pB212^pB212`pB212]pB212apB212\pB212bpB212[pB212dpB212cpB212gpB212fO4O4O4i2{2AMpB212{i2|2C2pB012|i2}2C1pB012}f1f0O2n2001000010121000000pB212<i2~2A2pB012~i302A1pB0130f1f0O2n2001000010121000000pB212<i313G18pB0131i323G31pB0132f1f0O2n2011000010121000000pB012<i334GFITpB0133f1f0O2n2011000010121000000pB012<i343GSPpB0134f1f0O2n2011000010121000000pB012<i353G20pB0135f1f0O2n2011000010121000000i363S20pB2136pB212Ei372RUpB2137i383SZRpB2138i392MSpB0139i3:3NDCpB013:i3;2SZpB013;i3<3NDRpB013<i3=3EMLpB013=i3>3LENpB013>i3?3FITpB013?i3@2RQpB013@i3A<CEIL_RANGE__pB213ApB0120i3B3reqpB013Bo").
Qed.

Lemma sm_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = rid /\ S = 16.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_ret_span stT sc cnt ai ml mt p SC CNT REC P0 rid' S len H) as (-> & -> & _). unfold p. cbn. split; reflexivity.
Qed.
End SM.
End WithCeiling0.
End ASlot_M4P.


Module ASlot_W15.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SysStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SFModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.F_malloc_bigw.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma signed_lit_small z : -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hz. rewrite zb_signed, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  destruct (Z.ltb_spec (z mod 2^64) (2^63)); Z.div_mod_to_equations; lia.
Qed.

Section SEQ.
End SEQ.
End WithCeiling0.
End ASlot_W15.

Module ASlot_W16.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SysStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SFModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition mm_usage1 (st1 : mstate) (sc usage0 : Z) : Z :=
  if (Z.even sc) && (sc <? 32) then usage0 + usage st1 (sc + 1) else usage0.

Definition mm_cnt_red (sc size cnt usage1 : Z) (nosmall : bool) : Z :=
  if (usage1 <? 4 * cnt) && negb nosmall then
    if (Z.land sc 3 =? 1) && (8 * PGSZ <? size * cnt) then 2
    else if (Z.land sc 3 =? 2) && (4 * PGSZ <? size * cnt) then 3
    else if (Z.land sc 3 =? 0) && (8 * PGSZ <? size * cnt) then 3
    else if (Z.land sc 3 =? 0) && (2 * PGSZ <? size * cnt) then 5
    else cnt
  else cnt.

Definition mm_small (size req usage1 cnt needed : Z) : Z * Z :=
  let req := round_up_pg (req + IB + UNIT) in
  if (req <? size + UNIT) || ((4 * PGSZ <=? req) && (usage1 <? 2 * cnt)) then (1, req) else (cnt, needed).

Definition mm_final (size req usage1 cnt : Z) (nosmall : bool) : Z * Z :=
  let needed := round_up_pg (size * cnt + UNIT) in
  if negb nosmall && (cnt <=? 7) then mm_small size req usage1 cnt needed else (cnt, needed).

Lemma land_4095_word z : Z.land (bv_unsigned (Z_to_bv 64 z)) 4095 = Z.land z 4095.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^52 * 2^12).
  change 4095 with (Z.ones 12). rewrite !Z.land_ones by lia.
  apply Z.mod_mod_divide. exists (2^52). reflexivity.
Qed.

Lemma land3_range x : 0 <= Z.land x 3 <= 3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). change (Z.land x 3) with (Z.land x (Z.ones 2)). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound x (2^2) ltac:(lia)). lia. Qed.

Lemma land_4095_range y : 0 <= Z.land y 4095 < 4096.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). change 4095 with (Z.ones 12). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma round_up_pg_alt x : Z.land (- x) 4095 + x = round_up_pg x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold round_up_pg. change (PGSZ - 1) with 4095. lia. Qed.

Lemma round_up_pg_range x : 0 <= x -> x <= round_up_pg x < x + 4096.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold round_up_pg. change (PGSZ - 1) with 4095. pose proof (land_4095_range (- x)). lia. Qed.

Section MMC.
Variables (sc size req : Z) (nos : bool).
Hypothesis SC : 0 <= sc < 48.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis RQ : 0 <= req < 2^32.
End MMC.
End WithCeiling0.
End ASlot_W16.

Module ASlot_W17.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ZBridge OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SysStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.SFModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Decode OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocKit_A F_mm_syscalls.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_mm_syscalls.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp MallocKit_A2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.F_malloc_bigw.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma divu_word a b : 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (Z_to_bv 64 a) (wz b) = Z_to_bv 64 (a / b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hb. unfold mul_div. rewrite (wz_unsigned b) by lia. replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  apply bv_eq. rewrite bv_divu_unsigned, (wz_unsigned b), unsigned_lit, Z_to_bv_unsigned by lia.
  unfold bv_wrap. change (bv_modulus 64) with (2^64). symmetry. apply Z.mod_small.
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Section MMOK.
Variables (st2 : mstate) (sc cnt size nd xa c : Z) (mt : aptr) (rid : N) (r0 : region).
Let G := conc st2 mt.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis ND : 16 <= nd < 2^40.
Hypothesis NDA : nd mod 4096 = 0.
Hypothesis XA : 0 < xa.
Hypothesis XA2 : xa + nd <= alloc_ceiling.
Hypothesis MST : meta_slot st2 mt.
Hypothesis REC : get_meta_rec st2 mt = meta0.
Hypothesis HC : c_mmap_counter (ctx st2) = c.
Hypothesis CR : 0 <= c < 2^32.

Definition mm_ai : Z :=
  let ai := (4096 - UNIT) / size - 1 in
  let ai := if cnt - 1 <? ai then cnt - 1 else ai in
  if ai <? 0 then 0 else ai.

Definition mm_st4 : mstate :=
  upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) (upd_meta mt (m_set_maplen (Z.shiftr nd 12)) st2).

Lemma mm_ai_range : 0 <= mm_ai <= cnt - 1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold mm_ai, UNIT. change (4096 - 16) with 4080.
  pose proof (Z.div_pos 4080 size ltac:(lia) ltac:(lia)).
  destruct (Z.ltb_spec (cnt - 1) (4080 / size - 1)); [destruct (Z.ltb_spec (cnt - 1) 0)| destruct (Z.ltb_spec (4080 / size - 1) 0)]; lia.
Qed.
End MMOK.
End WithCeiling0.
End ASlot_W17.

Module ASlot_M4.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocRep F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require AllocSlot_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A F_mm_syscalls.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocRep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_free OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_fast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface.F_malloc_entry OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_enframe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocTree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocHINV OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_mm_syscalls.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require F_malloc_big.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.AllocSlot_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_join OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.F_malloc_bigw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_AS MallocKit_A3 ASlot_W0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require ASlot_I.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W11 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W14 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W15 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W16 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W17 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W18 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M4P.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocFacts_inv4.
Import ListNotations.
Local Open Scope Z_scope.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Section MMEQ.
Context {R : Type}.
Variables (sc req : Z) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).

Definition mm_after (st2 : mstate) (m : aptr) (c nd : Z) : Z -> Malloc.M R :=
  let size := UNIT * size_class sc in
  let st1 := step_seq (account_bounce sc st2) in
  fun r =>
        if negb (mmap_answer_ok (live_ranges st1) nd r) then bad_answer bail else
        if is_err r then free_meta m st1 (fun st2 => as_kq sc k bail st2 None) bail
        else
          let '(st2, rid) := new_region RKGroup r nd st1 in
          let st3 := upd_meta m (m_set_maplen (Z.shiftr nd 12)) st2 in
          let st4 := upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) st3 in
          let ai := (4096 - UNIT) / size - 1 in
          let ai := if c - 1 <? ai then c - 1 else ai in
          let ai := if ai <? 0 then 0 else ai in
          ag_tail full_lay st4 sc m (rid, 0) c ai (as_kq sc k bail).

Lemma ag_mmap_eq st2 m cnt :
  ag_mmap sc req k bail st2 m cnt =
  (let '(c, nd) := mm_final (UNIT * size_class sc) req (mm_usage1 (step_seq (account_bounce sc st2)) sc (usage st2 sc))
                              (mm_cnt_red sc (UNIT * size_class sc) cnt (mm_usage1 (step_seq (account_bounce sc st2)) sc (usage st2 sc)) (is_bouncing sc st2))
                              (is_bouncing sc st2) in
   SVis (EMmap 0 nd PROT_RW (MAP_PRIVATE + MAP_ANON)) (mm_after st2 m c nd)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
End MMEQ.

Section TAILEQ.
Context {R : Type}.
Variables (sc : Z) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).
Lemma ag_tail_kq_eq stT mm p c ai :
  m_next (get_meta_rec stT mm) = None -> m_prev (get_meta_rec stT mm) = None -> active stT sc = None ->
  ag_tail full_lay stT sc mm p c ai (as_kq sc k bail) = k (st_model stT sc c ai mm p) 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HN HP HA. unfold ag_tail, as_kq. cbv zeta. cbn [lh_hdr full_lay].
  rewrite as_queue_eq.
  2:{ unfold upd_meta, add_slots. rewrite get_meta_rec_put_same. cbn [m_next m_set_avail].
      rewrite rec_set_slots, rec_put_group, get_meta_rec_put_same. cbn [m_next m_prev m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail].
      rewrite rec_set_usage, rec_hdr_havoc. exact HN. }
  2:{ unfold upd_meta, add_slots. rewrite get_meta_rec_put_same. cbn [m_prev m_set_avail].
      rewrite rec_set_slots, rec_put_group, get_meta_rec_put_same. cbn [m_next m_prev m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail].
      rewrite rec_set_usage, rec_hdr_havoc. exact HP. }
  unfold as_queue_st. cbn [get_head].
  match goal with |- context [active ?X sc] => replace (active X sc) with (active stT sc) by reflexivity end.
  rewrite HA. unfold as_fm_single, st_model. cbn [set_head]. reflexivity.
Qed.
End TAILEQ.



Lemma mm_cnt_red_range sc size cnt u1 nos : 1 <= cnt <= 32 -> 1 <= mm_cnt_red sc size cnt u1 nos <= 32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. unfold mm_cnt_red.
  destruct (_ && _); [|lia]. destruct (_ && _); [lia|]. destruct (_ && _); [lia|]. destruct (_ && _); [lia|]. destruct (_ && _); lia.
Qed.

Lemma round_up_pg_props x : 0 <= x -> x <= round_up_pg x < x + 4096 /\ round_up_pg x mod 4096 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx. unfold round_up_pg. change (PGSZ - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
  Z.div_mod_to_equations. lia.
Qed.


Lemma mm_final_props size req u1 cnt nos c nd :
  1 <= cnt <= 32 -> 16 <= size -> 0 <= req -> req + 4 <= size ->
  mm_final size req u1 cnt nos = (c, nd) ->
  1 <= c <= cnt /\ nd mod 4096 = 0 /\ req + 20 <= nd
  /\ (c = 1 /\ nd = round_up_pg (req + 20) \/ size * c + 16 <= nd /\ nd = round_up_pg (size * c + 16)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HC HS HR HF E. unfold mm_final, mm_small in E. cbv zeta in E.
  pose proof (round_up_pg_props (req + 20) ltac:(lia)) as [R1 R2].
  pose proof (round_up_pg_props (size * cnt + 16) ltac:(nia)) as [N1 N2].
  change (req + IB + UNIT) with (req + 4 + 16) in E. replace (req + 4 + 16) with (req + 20) in E by lia.
  change (size * cnt + UNIT) with (size * cnt + 16) in E.
  destruct (negb nos && (cnt <=? 7)).
  - destruct (Z.ltb_spec (round_up_pg (req + 20)) (size + UNIT)) as [L|G]; cbn [orb] in E.
    + inversion E; subst. unfold UNIT in L. split; [lia|]. split; [lia|]. split; [lia|]. left; auto.
    + destruct ((4 * PGSZ <=? round_up_pg (req + 20)) && (u1 <? 2 * cnt)).
      * inversion E; subst. unfold UNIT in G. split; [lia|]. split; [lia|]. split; [lia|]. left; auto.
      * inversion E; subst. split; [lia|]. split; [lia|]. split; [nia|]. right; split; [nia| reflexivity].
  - inversion E; subst. split; [lia|]. split; [lia|]. split; [nia|]. right; split; [nia| reflexivity].
Qed.



Lemma stS_shape sc st2 : exists f, step_seq (account_bounce sc st2) = upd_ctx f st2
  /\ forall c, c_active (f c) = c_active c /\ c_usage (f c) = c_usage c /\ c_brk (f c) = c_brk c
     /\ c_mmap_counter (f c) = c_mmap_counter c /\ c_free_meta_head (f c) = c_free_meta_head c
     /\ c_avail_meta (f c) = c_avail_meta c /\ c_secret (f c) = c_secret c /\ c_init_done (f c) = c_init_done c
     /\ c_avail_meta_count (f c) = c_avail_meta_count c /\ c_avail_meta_area_count (f c) = c_avail_meta_area_count c
     /\ c_meta_alloc_shift (f c) = c_meta_alloc_shift c /\ c_meta_area_head (f c) = c_meta_area_head c
     /\ c_meta_area_tail (f c) = c_meta_area_tail c /\ c_avail_meta_areas (f c) = c_avail_meta_areas c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  assert (AB : exists g, account_bounce sc st2 = upd_ctx g st2 /\ forall c, g c = c \/ exists v, g c = set_bounces_map (<[sc - 7 := v]> (c_bounces c)) c).
  { unfold account_bounce, set_bounce.
    destruct (sc_in_seq_range sc); [| exists (fun c => c); split; [destruct st2; reflexivity| intros; left; reflexivity]].
    destruct (negb _ && _); [| exists (fun c => c); split; [destruct st2; reflexivity| intros; left; reflexivity]].
    destruct (_ <? 100); (eexists; split; [reflexivity| intros c; right; eexists; reflexivity]). }
  destruct AB as (g & EG & HG).
  rewrite step_seq_eq. rewrite EG.
  destruct (c_seq (ctx (upd_ctx g st2)) =? 255).
  - exists (fun c => set_seq 1 (set_unmap_seq_map ∅ (g c))). split; [destruct st2; reflexivity|].
    intros c. destruct (HG c) as [E|[v E]]; rewrite E; repeat split; reflexivity.
  - exists (fun c => set_seq (c_seq (g c) + 1) (g c)). split; [destruct st2; reflexivity|].
    intros c. destruct (HG c) as [E|[v E]]; rewrite E; repeat split; reflexivity.
Qed.

Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.

Variable am_pre : mstate -> Prop.
End LEVEL.
End WithCeiling0.
End ASlot_M4.


Module ASlot_M5P.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require MallocKit_A3 ASlot_W9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W13 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W14 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M4P.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma cells_wr8_other st q v o : o <> snd q ->
  (r_cells (get_shadow (wr8 q v st) (fst q))) !! o = (r_cells (get_shadow st (fst q))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. rewrite get_shadow_wr8_same. cbn [r_cells]. rewrite lookup_insert_ne by congruence. reflexivity. Qed.

Lemma hav_wr8 st q v : r_hav (get_shadow (wr8 q v st) (fst q)) = r_hav (get_shadow st (fst q))
  /\ r_havp (get_shadow (wr8 q v st) (fst q)) = r_havp (get_shadow st (fst q)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite get_shadow_wr8_same. split; reflexivity. Qed.

Lemma cells_wr8_other' st rid off v o : o <> off ->
  (r_cells (get_shadow (wr8 (rid, off) v st) rid)) !! o = (r_cells (get_shadow st rid)) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (cells_wr8_other st (rid, off) v o NE). Qed.

Lemma hav_wr8_any st q v rid : r_hav (get_shadow (wr8 q v st) rid) = r_hav (get_shadow st rid).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj1 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma havp_wr8_any st q v rid : r_havp (get_shadow (wr8 q v st) rid) = r_havp (get_shadow st rid).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj2 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma shadow_put_meta st m r rid : get_shadow (put_meta m r st) rid = get_shadow st rid.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma cell_read_wr8_other' st rid off v o : o <> off ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) o = cell_read (get_shadow st rid) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (cell_read_wr8_other st (rid, off) v o NE). Qed.

Lemma cell_read_wr8_same' st rid off v : ticks_ok st -> 0 <= v < 256 ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros TK Hv. exact (cell_read_wr8_same st (rid, off) v TK Hv). Qed.

Lemma cell_read_wr8_same_land st rid off v : ticks_ok st ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known (Z.land v 255).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros TK. replace (wr8 (rid, off) v st) with (wr8 (rid, off) (Z.land v 255) st).
  - apply cell_read_wr8_same'; [exact TK|]. pose proof (Z.land_nonneg v 255). split; [lia|].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
  - unfold wr8. cbn [fst snd]. rewrite <- Z.land_assoc. change (Z.land 255 255) with 255. reflexivity.
Qed.

Lemma ticks_ok_same2 st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ticks_ok st -> ticks_ok st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros HS HT [T1 T2]. split; rewrite HS, HT; assumption. Qed.

Section ZH.
Variables (p : aptr) (s : Z).

Lemma zh_proj : forall k i st,
  let st' := zero_hdrs p s i k st in
  s_regions st' = s_regions st /\ s_groups st' = s_groups st /\ s_areas st' = s_areas st
  /\ s_tick st' = s_tick st /\ s_next_rid st' = s_next_rid st /\ s_reserved st' = s_reserved st
  /\ s_ctx st' = s_ctx st /\ s_slots st' = s_slots st /\ s_metas st' = s_metas st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [repeat split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9. repeat split; reflexivity.
Qed.

Lemma zh_shadow_other q : q <> fst p -> forall k i st, get_shadow (zero_hdrs p s i k st) q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH. apply get_shadow_wr8_other. exact NE.
Qed.

Lemma zh_hav : forall k i st,
  r_hav (get_shadow (zero_hdrs p s i k st) (fst p)) = r_hav (get_shadow st (fst p))
  /\ r_havp (get_shadow (zero_hdrs p s i k st) (fst p)) = r_havp (get_shadow st (fst p)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as [A B]. rewrite A, B.
  pose proof (hav_wr8 st (aadd p (UNIT + i * s - 4)) 0) as [C D]. cbn [fst aadd] in C, D. rewrite C, D. split; reflexivity.
Qed.

Lemma zh_cells_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  (r_cells (get_shadow (zero_hdrs p s i k st) (fst p))) !! o = (r_cells (get_shadow st (fst p))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st Ho; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH by (intros j Hj; apply Ho; lia).
  pose proof (cells_wr8_other st (aadd p (UNIT + i * s - 4)) 0 o) as C. cbn [fst snd aadd] in C. apply C. specialize (Ho i ltac:(lia)). lia.
Qed.

Lemma zh_cell_read_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) o = cell_read (get_shadow st (fst p)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros k i st Ho. unfold cell_read. rewrite (zh_cells_other o k i st Ho).
  destruct (zh_hav k i st) as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma zh_cell_read_at : 0 < s -> forall k i st j, ticks_ok st -> i <= j < i + Z.of_nat k ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) (snd p + UNIT + j * s - 4) = Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HS. induction k as [|k IH]; intros i st j TK Hj; cbn [zero_hdrs]; [lia|].
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite zh_cell_read_other by (intros j' Hj'; nia).
    pose proof (cell_read_wr8_same st (aadd p (UNIT + i * s - 4)) 0 TK ltac:(lia)) as C. cbn [fst snd aadd] in C.
    replace (snd p + UNIT + i * s - 4) with (snd p + (UNIT + i * s - 4)) by lia. exact C.
  - apply IH; [apply ticks_ok_wr8; exact TK| lia].
Qed.
End ZH.


Lemma existsb_filter_gt12 (l : list (Z * N)) (f : Z * N -> bool) :
  (forall ch, f ch = true -> 12 < fst ch) ->
  existsb f (filter (fun ch : Z * N => Is_true (12 <? fst ch)) l) = existsb f l.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf. induction l as [|ch l IH]; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [D|D]; cbn [existsb]; rewrite IH; [reflexivity|].
  destruct (f ch) eqn:E; [|reflexivity]. exfalso. apply D. apply Is_true_true_2. apply Z.ltb_lt. exact (Hf ch E).
Qed.

Lemma stale_hav_add_ge hl bb T t : 12 <= bb -> stale (hav_add 12 T hl) bb t = stale hl bb t.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hb. unfold hav_add, stale. cbn [existsb fst snd].
  replace (bb <? 12) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb orb].
  apply existsb_filter_gt12. intros [cov t'] H. cbn in H |- *. apply andb_prop in H. destruct H as [H _]. apply Z.ltb_lt in H. lia.
Qed.

Lemma cell_read_hdr_havoc_other st b o :
  snd b mod 16 = 0 -> ~ (snd b <= o < snd b + 12) ->
  cell_read (get_shadow (hdr_havoc b st) (fst b)) o = cell_read (get_shadow st (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros B16 Ho. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  destruct (Z.eq_dec (o / 16) (snd b / 16)) as [E|NE].
  - rewrite E, lookup_insert_eq. cbn [default from_option id].
    assert (HM : 12 <= o mod 16) by (Z.div_mod_to_equations; lia).
    fold (get_shadow st (fst b)).
    destruct (r_cells (get_shadow st (fst b)) !! o) as [[v t]|]; rewrite stale_hav_add_ge by exact HM; reflexivity.
  - rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma hav_hdr_havoc_other st b u : u <> snd b / 16 ->
  (r_hav (get_shadow (hdr_havoc b st) (fst b))) !! u = (r_hav (get_shadow st (fst b))) !! u.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id r_hav]. rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma cells_hdr_havoc st b : r_cells (get_shadow (hdr_havoc b st) (fst b)) = r_cells (get_shadow st (fst b))
  /\ r_havp (get_shadow (hdr_havoc b st) (fst b)) = r_havp (get_shadow st (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold hdr_havoc, upd_shadow. split; rewrite (get_shadow_unfold (set_shadow _ _)); cbn [s_shadow set_shadow]; rewrite lookup_insert_eq; reflexivity.
Qed.



Section NEST.
Variables (st3 : mstate) (g b : aptr) (r : region) (idx jn sc cnt : Z) (mm : aptr).
Let strideg := get_stride (get_meta_rec st3 g).
Let szc := size_class sc.
Let X := snd b + (16 + strideg * idx).
Let p : aptr := (fst b, X).
Let N := UNIT * size_class jn - IB.

Definition nt_stW : mstate :=
  wr8 (fst b, snd b + (16 + strideg * idx) + -3) (Z.lor (Z.land idx 31) 192)
      (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)).
Definition nt_stT : mstate := zero_hdrs p (16 * szc) 0 (Z.to_nat (cnt + 1)) nt_stW.

Hypothesis SC : 0 <= sc < 48.
Hypothesis J : 0 <= jn < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SO : slot_ok st3 g b r idx N.
Hypothesis STR : strideg = UNIT * size_class jn.
Hypothesis FITN : 16 * szc * cnt + 16 <= UNIT * size_class jn.
Hypothesis G0 : get_meta_rec st3 mm = meta0.
Hypothesis MSmm : meta_slot st3 mm.
Hypothesis TK3 : ticks_ok st3.
Hypothesis FRESH3 : forall o v t, X <= o < X + strideg - 4 ->
  (r_cells (get_shadow st3 (fst b))) !! o = Some (v, t) -> (t < s_tick st3)%N.

Lemma szc_range : 1 <= szc <= 8191.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold szc. apply size_class_range. exact SC. Qed.

Lemma nest_model_eq :
  upd_meta mm (m_set_maplen 0) (nest_layout st3 g idx jn (UNIT * size_class sc) cnt) = nt_stT.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nest_layout. destruct (enf0_st_eq st3 g b r idx jn STR SO) as [E1 E2].
  rewrite (surjective_pairing (enframe_at st3 g idx (UNIT * size_class jn - IB) 0)), E1, E2.
  unfold upd_meta. rewrite rec_zero_hdrs.
  change (get_meta_rec (wr8 _ _ (enf0_st st3 g b idx)) mm) with (get_meta_rec st3 mm).
  rewrite put_meta_zero_hdrs_comm, put_meta_wr8_comm.
  unfold nt_stT, nt_stW, p, X, strideg, szc, aadd, UNIT. cbn [fst snd]. reflexivity.
Qed.


Lemma ntW_proj :
  s_regions nt_stW = s_regions st3 /\ s_groups nt_stW = s_groups st3 /\ s_areas nt_stW = s_areas st3
  /\ s_tick nt_stW = s_tick st3 /\ s_next_rid nt_stW = s_next_rid st3 /\ s_reserved nt_stW = s_reserved st3
  /\ s_ctx nt_stW = s_ctx st3 /\ s_slots nt_stW = s_slots st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma ntT_proj :
  s_regions nt_stT = s_regions st3 /\ s_groups nt_stT = s_groups st3 /\ s_areas nt_stT = s_areas st3
  /\ s_tick nt_stT = s_tick st3 /\ s_next_rid nt_stT = s_next_rid st3 /\ s_reserved nt_stT = s_reserved st3
  /\ s_ctx nt_stT = s_ctx st3 /\ s_slots nt_stT = s_slots st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. destruct (zh_proj p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8. exact ntW_proj.
Qed.

Lemma ntT_rec q : get_meta_rec nt_stT q = if decide (q = mm) then mkMeta None None None 0 0 0 0 0 0 else get_meta_rec st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. rewrite rec_zero_hdrs. unfold nt_stW.
  change (get_meta_rec (wr8 _ _ (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx))) q)
    with (get_meta_rec (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q).
  destruct (decide (q = mm)) as [->|NE].
  - rewrite get_meta_rec_put_same, G0. reflexivity.
  - rewrite get_meta_rec_put_other by exact NE. reflexivity.
Qed.

Lemma ntT_active c : active nt_stT c = active st3 c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold active, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_usage i : usage nt_stT i = usage st3 i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold usage, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_ctx : ctx nt_stT = ctx st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold ctx. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). Qed.

Lemma ntT_conc q : conc nt_stT q = conc st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite (proj1 ntT_proj). reflexivity. Qed.

Lemma ntT_shadow_other q : q <> fst b -> get_shadow nt_stT q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold nt_stT. rewrite (zh_shadow_other p (16 * szc) q NE). unfold nt_stW.
  rewrite get_shadow_wr8_other by exact NE.
  change (get_shadow (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q) with (get_shadow (enf0_st st3 g b idx) q).
  unfold enf0_st, wr16. rewrite !get_shadow_wr8_other by exact NE. reflexivity.
Qed.

Lemma ntW_hav :
  r_hav (get_shadow nt_stW (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stW (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stW, enf0_st, wr16.
  split; repeat first [rewrite hav_wr8_any | rewrite havp_wr8_any | rewrite shadow_put_meta]; reflexivity.
Qed.

Lemma ntT_hav :
  r_hav (get_shadow nt_stT (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stT (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. destruct (zh_hav p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as [A B]. unfold p in A, B. cbn [fst] in A, B.
  rewrite A, B. exact ntW_hav.
Qed.


Definition nt_written (o : Z) : Prop :=
  o = X - 3 \/ o = X - 2 \/ o = X - 1 \/ exists j, 0 <= j <= cnt /\ o = X + 12 + j * (16 * szc).

Lemma ntW_cells_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  (r_cells (get_shadow nt_stW (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros N3 N2 N1. unfold X in *. unfold nt_stW, enf0_st, wr16, aadd. cbn [fst snd]. fold strideg.
  rewrite cells_wr8_other' by lia. rewrite shadow_put_meta.
  rewrite !cells_wr8_other' by lia. reflexivity.
Qed.

Lemma ntW_cell_read_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  cell_read (get_shadow nt_stW (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros N3 N2 N1. unfold cell_read. rewrite (ntW_cells_other o N3 N2 N1). destruct ntW_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntT_cells_other o : ~ nt_written o ->
  (r_cells (get_shadow nt_stT (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NW. unfold nt_stT. change (fst b) with (fst p) at 1.
  rewrite zh_cells_other.
  2:{ intros j Hj E. apply NW. right; right; right. exists j. split; [lia|]. unfold p, UNIT in E. cbn [snd] in E. lia. }
  unfold p. cbn [fst]. apply ntW_cells_other; intros E; apply NW; [left| right; left| right; right; left]; exact E.
Qed.

Lemma ntT_cell_read_other o : ~ nt_written o ->
  cell_read (get_shadow nt_stT (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NW. unfold cell_read. rewrite (ntT_cells_other o NW). destruct ntT_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntW_ticks_ok : ticks_ok nt_stW.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stW. apply ticks_ok_wr8.
  assert (TE : ticks_ok (enf0_st st3 g b idx)) by (unfold enf0_st, wr16; repeat apply ticks_ok_wr8; exact TK3).
  eapply ticks_ok_same2; [| | exact TE]; reflexivity.
Qed.

Lemma ntT_cell_read_zero j : 0 <= j <= cnt ->
  cell_read (get_shadow nt_stT (fst b)) (X + 12 + j * (16 * szc)) = Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hj. pose proof szc_range as SZR. unfold nt_stT. change (fst b) with (fst p).
  replace (X + 12 + j * (16 * szc)) with (snd p + UNIT + j * (16 * szc) - 4) by (unfold p, UNIT; cbn; lia).
  apply zh_cell_read_at; [lia| exact ntW_ticks_ok| lia].
Qed.

Lemma ntT_cell_read_hdr k : 1 <= k <= 3 -> exists v, cell_read (get_shadow nt_stT (fst b)) (X - k) = Known v.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p%4p'2g00N_S10g0000p,4CE__O1g001Vp,4CE__O1g00V?S11g00TcS12g00?3S13g00?QS14O1f1O2Q12f1Q13g00RYS15Q14O1O1S16O2O2g02lZQ11Q12Q13Q14O1p,3szcO2S17Q12p,3szcQ13Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q14O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO2O2g007DS1Dg02T>S1Eg02UYS1Fg02W4S1Gg02nVS1Hg01AdS1Ig01=LS1JQ10p,1pO3S1KO2S1Lg00AVS1Mp,1Xf3O2S1NO2Q1Eg01H6S1OQ10Q10g00NES1PQ1Ef1g02XPS1Qf0O1O3i201vpB0120O2i211cpB0121S1Rg030OS1Sp,4CE__p,3st3g01ADS1TQ1JQ10Q1IQ1JQ10p,1bO3S1Ug00K6S1VQ1Vg01BAS1WQ1JQ10p,1bO3S1XQ1VQ13g00R4S1YQ1YQ1YQ1YQ14O1O1S1ZO1S1[O1S1\O1S1]g00jSS1^p,7stridegp,3idxO2O2O2S1_g01^ZS1`Q1YQ14O1O1S1aO2S1bO4S1cg02]`S1dQ1MQ1_Q1VQ1XQ1]O2S1eO2S1fQ1]O2S1gp,3TK3O5g0322S1hg033QS1iQ1cQ1gp,3st3O3S1jO1Q1Sp,4CE__Q1jQ1TQ1JQ10Q1UQ1VQ1bQ13Q14O1O2S1kO4S1lg034fS1mQ1gQ13Q1[O1S1nO2S1of0O5Q1hQ1iQ1lQ1oQ1jO3S1pO1Q1Sp,4CE__Q1pQ1TQ1JQ10Q1UQ1VQ1_Q1`Q15Q14O1O1S1qO2S1rO4S1sp,3idxf0O5Q1hQ1iQ1sp,3idxQ1pO3S1tO1Q1Sp,4CE__Q1tQ1sQ1Vg00faS1up,3idxQ13Q1:O1S1vO2S1wg035Fg003RS1xQ13Q15Q1YQ14O1O1S1yO1S1zO2O2S1{f0O5Q1hQ1iQ1sQ1{Q1tO3S1|O1g035fQ1|g00:XS1}p,2mmg037bQ1xg009:S1~p,3st3p,2mmO2O2S20Q1|O3S21g00S>S22g01=jQ1Jg01>\g01?og027US23O4g028oQ1|O1O2Q22Q1Jg02BTQ1|O1O2f0O5Q1hQ21O1g039@S24f8Q16O2g039`S25Q1PQ10f8Q16O3S26g01GCS27Q26O1O2Q25Q1PQ10f9Q16O3S28Q27Q28O1Q1OQ10Q10Q1PQ1EQ1FQ1GQ1iQ1sg03:@Q1wQ13Q1YQ1YQ1YQ1YQ1YQ1YQ15Q14O1O1S29O1S2:O1O1S2;O1O1O1O2S2<Q21O3Q1UO2S2=Q1MQ1_f;O2S2>O2S2?Q1Qf0O1O3pB0120O2f0Q1PQ10f:Q16O3S2@Q1DQ10Q16Q10Q11Q12Q13Q14O1f0O2Q12f0Q16O2O2S2AQ1OQ10Q10Q1PQ1EQ1FQ2=Q1MQ1_f2O2O2Q1Qf0O1O3pB0120O2i222HkpB1122i231kpB0123Q11Q12Q13Q14O1Q16O2S2BQ12Q16Q16O2O2g03:]S2CQ10Q10Q1PQ1EQ1FQ2=Q1MQ1_Q16O2S2DO2Q1Qf0O1O3pB0120Q1uQ2<Q13Q1=O1S2EO2S2FQ22Q10Q1MQ1^g00k0S2Gg00lFS2Hp,2jnO1O2g03;7O2S2IO2Q1PQ10p,1NQ2IO3S2JeS2KQ2JQ22Q10Q1_O2Q1PQ10p,1XQ1_O3S2LeS2MQ2LQ22Q10Q2Hp,2scO1O2Q1PQ10p,3szcQ2Hp,2scO1O3S2NeS2OQ2NQ22Q10g0040Q1~p,3st3p,1gO2O1S2PO2Q1PQ10p,7stridegQ2PO3S2QeS2RQ2Qp,2SCQ11Q12Q1xp,2scO2S2Sg0036S2Tp,2scQ13Q2;O1S2UO2S2VO2S2WQ11Q2SQ2VQ1PQ10Q1rQ2DO3S2Xf0Q2SQ2Vp,1JQ11Q12Q1xp,2jnO2S2YQ2Tp,2jnQ2UO2S2ZO2S2[Q11Q2YQ2ZQ2Xf0Q2YQ2ZQ10Q10Q10g00WaS2\g00XAS2]O1g00XmS2^Q2]O1g01aKS2_Q10g00YMS2`Q10f2O2f1Q2`Q10f3O2S2aO4S2bg00YkS2cQ10O1g00][S2dg00ZmS2eQ10O1g00[XS2fg00\7S2gQ2gg00\WS2hg00^?S2iQ10g01XdS2jQ10Q2jQ10g00`4S2kQ10Q14O2S2lQ2jQ10g00^jS2mQ10Q1]O2S2ng01W7S2oQ10Q2kQ10Q1YQ14O1O2S2pQ2kQ10Q15Q14O1O2S2qO3O3O3S2rQ2mQ10Q1qO2O3S2sg01X=S2tg00a7S2uQ10Q2rQ2mQ10Q16O2S2vO3O4g00`WS2wO7g00cBQ2eQ10O1Q2hO2S2xg00cdf0f2Q22g00dVS2yg00e6S2zO2Q1PQ2yg00eVf0f2O2Q2zO3dg00fBQ10Q1xf1O3O4S2{i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129Q10Q10Q10Q1PQ10Q1VQ1Vf0Q1VQ1]Q1^f1f2O2O2O2S2|Q1qO2Q1MQ2|Q16O2O3pB1127pB1128pB1129f0p,3idxp,7stridegQ1XO3S2}i2:7__arithpB212:i2;2H2pB012;i2<2H1pB012<f1f0O2n2001000010121000000i2=1apB212=i2>2H0pB012>i2?1HpB012?f1f0O2n2001000010121000000pB212=i2@;heq_stridegpB212@i2A7heq_szcpB212Ai2B5heq_XpB212Bi2C5heq_NpB212CQ2Xg00h^S2~Q10Q1rQ10Q1PQ1EQ1FQ2=f0O2Q1QQ2FO1O3i2D1zpB012Dg03<KS30Q21Q1UQ1rQ2<f5O5Q2Df0O6pB212?O4pB0122f;f0f9O7i2E1epB012Ef0O1Q27Q2@O1Q1DQ1EQ1FQ1GQ21Q1UO2S31Q2>O2Q1RQ1DQ23Q1GQ1|Q1UO2S32Q23Q1OQ10Q10Q1PQ1EQ1Ff1Q1MQ1_f=O2O2Q1Qf0O1O3pB0120O2i2F1spB012FQ1DQ1EQ1FQ1GQ1tQ1UO2Q2>O2S33Q1RQ1DQ1EQ1FQ1GQ1pQ1UO2S34Q2>O2Q1RQ24f;Q13Q14O1O2Q25Q1PQ10f;Q13Q14O1O3S35Q27Q35O1O2Q25Q1PQ10f<Q13Q14O1O3S36Q27Q36O1Q1OQ10Q10Q1PQ1EQ1FQ34Q1MQ1_f>O2O2Q1Qf0O1O3pB0120O2f0Q1PQ10f=Q13Q14O1O3S37Q1DQ10Q13Q14O1Q10Q2AQ27Q1PQ10f1Q16O3S38O1S39Q1OQ10Q10Q1PQ1EQ1FQ34Q1MQ1_f3O2O2Q1Qf0O1O3pB0120O2i2G2N3pB112GpB1122pB0123Q11Q12Q13Q14O1Q13Q14O1O2Q2BO2Q27Q1PQ10Q13Q14O1Q16O3O1Q2CQ10Q10Q1PQ1EQ1FQ34Q1MQ1_Q13Q14O1O2S3:O2Q1Qf0O1O3pB0120Q1uQ1oQ2EO2S3;Q2KQ2JQ2MQ2LQ2OQ2NQ2RQ2Qp,2SCQ2WQ11Q2SQ2VQ1PQ10Q1kQ3:O3S3<f0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ3<f0Q2YQ2ZQ10Q10Q10Q2\Q2]O1Q2^Q2]O1Q2bQ2cQ10O1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2jQ10Q2jQ10Q2rQ2mQ10Q1aO2O3S3=Q2mQ10Q13Q14O1O2S3>O3S3?Q2tQ2uQ10Q2rQ3>O3O4Q2wO7Q2xQ2{pB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q1PQ10Q1VQ1VQ2|Q1aO2S3@Q13Q14O1O2S3AQ1MQ2|Q13Q14O1O2O3pB1127pB1128pB1129Q2}pB212:pB012;pB012<f1f0O2n2001000010121000000pB212=pB012>pB012?f1f0O2n2001000010121000000pB212=pB212@pB212ApB212BpB212CQ3<Q2~Q10Q1kQ10Q1PQ1EQ1FQ34f0O2Q1QQ3;O1O3pB012DQ30Q1jQ1UQ1kQ1of=O5Q3:f0O6pB212?O4pB012GpB0122f>f0f<f3O8pB012Ef0O1Q27Q37O1Q2KQ2JQ2MQ2LQ2OQ2NQ2RQ2Qg03>PQ1fQ1]O2S3BQ12Q1xQ1fO2Q12Q1xQ1]O2Q12Q1xQ1gO2pB1000pB1000S3Cg03?AQ1fQ1]O2S3DQ27Q1PQ10Q1]Q1xO3O1Q1PQ10Q1fQ1VQ1^Q1]Q1gO2g00Q7Q1fQ1]O2S3EO2O3pB1000S3Fg03?bQ1fQ1]Q22g00VZg03@IO2Q2TQ1xQ1]O2eO3S3GQ11Q12Q1xQ3EO2Q2TQ3EQ1]O2O2S3Hg03@og03AKQ1fQ1]O2S3IeS3JQ3Ip,2SCQ2WQ11Q2SQ2VQ1PQ10fHQ13Q1YQ14O1O1S3KO3f0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ1PQ10fMQ3KO3f0Q2YQ2ZQ10Q2\Q2]O1Q2^Q2]O1Q2`Q10f1O2Q2cQ10O1g00ZIS3LQ2eQ10O1Q2fQ2gQ2gQ2hg01j=S3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2lQ2tQ3>O4Q2wO7O6g00PUS3NQ2gO1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2lQ2tQ2vO4Q2wO7O6Q3NQ2gO1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hg00]7S3OQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3>g00_MS3PQ2lO4Q2wO7Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2lQ3PQ2vO4Q2wO7O7Q3NQ2gO1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2lQ2tQ2mQ10Q3KO2S3QO4Q2wO7O8O8O8Q2xQ2{pB2124pB2125pB2126pB0127Q10Q1PQ10f0Q13Q14O1O3g01jaS3RpB1000Q38Q3RpB1000Q11Q12Q13Q14O1f2O2Q12f2Q16O2O2S3SQ1PQ10f3Q3KO3pB1000pB1000pB1000pB1127f0fQfCfFfOO4pB212:i2H2H5pB012Hi2I2H4pB012If1f0O2n2001000000121000000pB212=i2J2H3pB012JpB012;f1f0O2n2001000000121000000pB212=Q1PQ10fFQ3KO3epB212<pB212>pB212?i2K6__sat6pB212KpB212@pB212ApB212BpB212CQ1PQ10f>Q3KO3Q1DQ10Q3KQ10Q2AQ39Q27Q1PQ10f2Q13Q14O1O3O1Q1OQ10Q10Q1PQ1EQ1FQ34Q1MQ1_f4O2S3TO2Q1Qf0O1O3pB0120O2i2L2N1pB112LpB112GpB1122pB0123Q11Q12Q13Q14O1Q3KO2Q12Q3KQ16O2O2Q27Q1PQ10Q3KQ16O3O1Q27Q1PQ10Q3KQ13Q14O1O3O1Q1DQ1EQ1FQ1GQ1jQ1UO2S3UQ1MQ1_Q3KO2S3VO2S3WQ1RQ2CQ10Q10Q1PQ1EQ3WQ1Qf0O1O3pB0120Q1uQ1gQ2EO2S3XQ2KQ2JQ2MQ2LQ2OQ2NQ2RQ2Qp,2SCQ2WQ11Q2SQ2VQ1PQ10Q1bQ3VO3S3Yf0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ3Yf0Q2YQ2ZQ10Q10Q10Q2\Q2]O1Q2^Q2]O1Q2bQ2cQ10O1Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3=Q2tQ2uQ10Q2rQ3QO3S3ZO4Q2wO7Q2xQ2{pB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q1PQ10Q3@Q1MQ2|Q3KO2S3[O3pB1127pB1128pB1129Q2}pB212:pB012;pB012<f1f0O2n2001000010121000000pB212=pB012>pB012?f1f0O2n2001000010121000000pB212=pB212@pB212ApB212BpB212CQ3YQ2~Q10Q1bQ10Q1PQ1EQ1FQ3Uf0O2Q1QQ3XO1O3pB012DQ30p,3st3Q1UQ1bQ1gp,3TK3O5Q3Vf0O6pB212?O4Q1FQ34Q3VO2g03BhS3\Q1jQ1UQ1kQ1oQ3VQ2KQ2JQ2MQ2LQ2OQ2NQ2RQ2Qp,2SCQ2WQ11Q2SQ2VQ27Q1PQ10Q3VQ1kO3O1S3]f0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ3]f0Q2YQ2ZQ10Q10Q10Q2\Q2]O1Q2^Q2]O1Q2bQ2cQ10O1Q3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3ZQ2tQ3?O4Q2wO7O6Q2xQ2{pB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q1PQ10Q3[Q3AO3Q3RpB1000pB1127pB1128pB1129Q2}pB212:pB012;pB012<f1f0O2n2001000010121000000pB212=pB012>pB012?f1f0O2n2001000010121000000pB212=pB212@pB212ApB212BpB212CO6O6pB012LpB012GpB0122f?f0f=f4f1O9pB212?pB012Lf0O1i2M1nn200112F01021112E1112MpB212FQ33Q3\Q1pQ1UQ1rp,3idxQ2>Q2KQ2JQ2MQ2LQ2OQ2NQ2RQ2QQ3BQ3CQ3DQ3FQ3GQ3HQ3JQ3Ip,2SCQ2WQ11Q2SQ2VQ27Q1PQ10Q1MQ1_fEO2Q1rO3O1f0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ27Q1PQ10Q1MQ1_fJO2Q1rO3O1f0Q2YQ2Zp-0Q10Q10Q10Q10Q2\Q2]O1Q2^Q2]O1Q2_Q10Q2_Q10Q2`Q10f4O2f2g00h@S3^Q10O1O4S3_f1Q2aO4Q2cQ10O1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2kQ10Q1ZO2S3`Q2tQ2vO4Q2wO7O6Q3NQ2gO1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3OQ2eQ10O1Q2fQ2gQ2gQ2hg01JNS3aQ2eQ10O1Q2fQ2gQ2gQ2hf6O6Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3`Q3PQ2vO4Q2wO7O7Q3NQ2gO1Q3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2uQ10Q2rQ3`O3Q2tQ2sO4Q2wO7O6O8O8Q2xQ2{pB2124pB2125pB2126pB0127pB0128pB0129i2N4__x4pB012Ni2O4__p1pB012Op-0Q10Q10Q10Q10Q1PQ10f3Q16O3Q3RpB1000Q11f5Q12f4Q16O2O2Q1PQ10Q1MQ1Vf2Q1VQ1]Q1^f3f4O2O2O2S3bf5O2Q1VQ3bQ1qO2O3Q3RpB1000pB1000pB1000pB1127pB1128pB1129pB112NpB112Of0Q12Q13Q14O1fNO2fNp,3idxp,7stridegQ1XfCfLO7pB212:pB012HpB012If1f0O2n2001000000121000000pB212=pB012JpB012;f1f0O2n2001000000121000000pB212=Q27Q1PQ10Q1MQ1_fCO2Q1rO3O1epB212<pB212>pB212?pB212KpB212@pB212ApB212BpB212CS3cO6O6Q1FQ32Q2>O2Q3\Q1tQ1UQ1rQ1{Q2>Q3cO6O6Q31g03DjQ1|p,2mmQ20Q1UO4O6Q2?Q3\Q21Q1UQ1rQ2<Q2>Q3cO6O6pB012Gf0O1n200112F01021112E1112MpB212Fi2P2T5pB212Pi2Q2T4pB212Qi2R2T3pB212Ri2S2T2pB212Si2T2T1pB212TQ1OQ10Q10Q1PQ1EQ1FQ1GQ1iQ1sQ2<Q1}p,2mmQ20Q1iQ1TQ1JQ10Q1UQ1VQ1VQ1XQ1VQ1]Q1^Q2Pp,3idxO2O2O2S3dQ1qO2O4S3eQ1{Q1iQ3ep,3idxQ1iQ1TQ1JQ10Q1UQ1VQ1VQ3dQ1aO2S3fQ13Q14O1O2O4Q1mQ1dQ1MQ3dQ1eO2Q1]O2S3gQ1nO2S3hQ1iQ1TQ1JQ10Q1UQ3fO4S3iQ3gp,3st3O3S3jO3O3O3O3O3Q1UO2Q3TO2Q1Qf0O1O3pB0120O2eQ1OQ10Q10Q1PQ1EQ1FQ1GQ1iQ1sQ2<Q1}p,2mmQ20Q1iQ3eQ1{Q1iQ3ep,3idxQ1iQ1TQ1JQ10Q1IQ1JQ10Q3iO3Q1VQ1WQ1JQ10Q3iO3Q13Q14O1O2O4Q3hQ3jO3O3O3O3O3Q1UO2Q3TO2Q1Qf0O1O3pB0120O2eQ1OQ10Q10Q1PQ1EQ1FQ1GQ1HQ1UO2S3kQ3TO2Q1Qf0O1O3pB0120O2eQ1OQ10Q10Q1PQ1EQ1FQ3kQ1Mp,1Xf4O2S3lO2Q1Qf0O1O3pB0120O2eQ1OQ10Q10Q1PQ1EQ1FQ1GQ1HQ1IQ1JQ10Q1TQ1JQ10Q1Up,1XO4S3mO3O2Q3lO2Q1Qf0O1O3pB0120O2eQ1OQ10Q10Q1PQ1EQ1FQ1LQ3lO2Q1Qf0O1O3pB0120O2eQ1FQ1Gg03Fgp,1pQ1^Q1]p,3szcO2S3nQ1xg03HBS3oQ1Vp,3cntQ13Q14O1O2S3pO1S3qQ1HO5Q1KO2Q1NO2g03Hbp,1pQ3nQ1NQ3qQ1xQ1HQ10Q11Q12Q1xf0O2Q2Tf0Q1VQ1xg03JbS3rQ3qO1S3sO2S3tO2O2Q2KQ2JQ2MQ2LQ2OQ2NQ2RQ2Qg03KBQ11Q12Q1xf5O2S3uQ2Tf5Q3tO2S3vO2Q11Q3uQ2Tf5Q1VQ1xg03KiS3wQ1xQ3pO2S3xO2O2O2S3yg03LFQ3uQ3vQ3uQ2Tf5Q1VQ1xQ10f0i2U1xpB012UQ10Q3wQ1xf0O2pB012US3zQ3pO1S3{O1S3|O2S3}O2g03LoQ3uQ3uQ22p-0Q3uO2Q1Pp-0Q3uQ3uO3eO3g03MUQ10Q10Q2TQ10f0pB012UQ2TQ10Q10g03N:Q2Tf1f0O2O1i2V1ypB012VpB012Uf5f5Q22Q10f5O2Q3tQ3}g03NXQ10Q10Q10Q10Q10Q10Q1VQ10f0pB012UQ10f0pB012UQ10f0pB012UQ1VQ10Q10Q22Q10g03O>Q10Q10g03OaQ1Vf1f0O2O4O2i2W1mpB012WpB012MQ1xQ1xQ22Q10Q1xO2Q3sQ3|g03PES3~g03PjS40Q10Q10Q10Q3rQ3rQ10f0pB012UQ10f0pB012UQ40Q22Q10Q3rf0O1O2pB012UQ3qQ3{Q3~Q10Q40Q10Q10Q3oQ10f0pB012UQ3rQ3zg03QIQ3pQ3pQ22Q10Q3pO2O<O<OBO<O6f4O4Q3yg03R6Q1xQ3pO2g01G\Q11Q2TQ1xQ3pO2Q1PQ10Q3xQ3pO3O2Q11Q12Q3pQ1xO2Q1PQ10Q3xQ1xO3O2O2Q3xQ10p,2SCQ2WQ11Q2SQ2VQ27Q1PQ10Q1Mp,1Xf>O2Q1MQ1VQ1Vp,1XQ1]O2S41Q1^f:Q1^Q1]Q40Q10Q3op,2scO1Q13Q14O1Q40Q10f0Q3KQ40Q10f0Q16Q40Q10f0Q13Q1ZO1S42Q40Q10f0Q1zQ40Q10f0Q13Q29O1Q40Q10f0Q13Q18O1Q40Q10f0Q1nQ40Q10f0Q13Q15Q1ZO1S43O1Q40Q10f0Q13Q1YQ1yO1S44O1Q40Q10f0Q13Q2:O1Q40Q10f0Q13Q19O1Q40Q10f0Q13Q1YQ43O1S45O1Q40Q10f0Q13Q1YQ44O1O1Q40Q10f0Q13Q15Q2:O1S46O1Q40Q10f0Q1vQ40Q10f0Q13Q1YQ45O1S47O1Q40Q10f0Q13Q1YQ15Q44O1O1S48O1Q40Q10f0Q13Q1YQ46O1O1Q40Q10f0Q13Q1;O1Q40Q10f0Q13Q1YQ47O1O1Q40Q10f0Q13Q1YQ48O1O1Q40Q10f0Q13Q1YQ15Q46O1O1S49O1Q40Q10f0Q13Q1<O1Q40Q10f0Q13Q1YQ15Q47O1O1S4:O1Q40Q10f0Q13Q1YQ15Q48O1O1S4;O1Q40Q10f0Q13Q1YQ49O1S4<O1Q40Q10f0Q2EQ40Q10f0Q13Q1YQ4:O1S4=O1Q40Q10f0Q13Q1YQ4;O1O1Q40Q10f0Q13Q15Q4<O1S4>O1Q40Q10f0Q13Q1>O1Q40Q10f0Q13Q1YQ4=O1S4?O1Q40Q10f0Q13Q1YQ15Q4;O1O1S4@O1Q40Q10f0Q13Q1YQ4>O1S4AO1Q40Q10f0Q13Q1?O1Q40Q10f0Q13Q15Q4?O1O1Q40Q10f0Q13Q1YQ4@O1O1Q40Q10f0Q13Q15Q4AO1O1Q40Q10f0Q13Q1@O1Q40Q10f0Q13Q1YQ1YQ15Q4=O1O1O1S4BO1Q40Q10f0Q13Q1YQ15Q4@O1O1S4CO1Q40Q10f0Q13Q1YQ1YQ15Q4>O1O1O1S4DO1Q40Q10f0Q13Q1AO1Q40Q10f0Q13Q1YQ4BO1O1Q40Q10f0Q13Q1YQ4CO1O1Q40Q10f0Q13Q1YQ4DO1O1Q40Q10f0Q1CQ40Q10f0Q1xQ1xn0112M0002001012Wn0112M0002001012Wn0112M0002001012Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112Wn0112M0002001112WS4EO2S4FO2O2Q42O2O3O1f0Q2SQ2Vp,1JQ2[Q11Q2YQ2ZQ27Q1PQ10Q1Mp,1XfCO2Q1MQ1VQ41Q1^f?Q4FO2O2Q42O2O3O1f0Q2YQ2Zp-0p-0Q10Q10Q10Q10Q10Q10g01[[Q2]g01g=S4Gg01\gS4HQ10g01_8S4IQ10g01_aS4JQ4JQ4Jg01`@S4KO1O1O1S4LO2S4Mg01]PQ10g01^9S4NQ10Q1`Q14O1O2Q4IQ10Q4KO2S4OO3O3Q4GQ4HQ10Q4MQ4IQ10Q4JQ4KO1O2S4PO3g01\;Q4HQ10g01giS4QQ10g02kMQ10g01i;Q10Q1[g01i\Q10Q4NQ10Q13Q14O1O2Q14Q4NQ10Q1xO2O4O3O2S4RQ4PO3Q4HQ10Q4QQ10Q4RQ4OO3Q4HQ10Q4QQ10g01hRQ10Q13Q1YQ1BO1O1O2S4SQ4QQ10Q4IQ10Q4JQ4JQ4JQ4LO1O1O1O2S4TQ4PO3O3Q4HQ10Q4QQ10Q4SQ4QQ10Q4TQ4OO3O3Q4QQ10Q4TQ4TO3O3O3O3O3g01`_O2O2O2Q2\Q2]O1O3Q2^Q2]O1Q2_Q10Q3_f1Q2_Q10Q2_Q10Q2`Q10f6O2f5Q3^Q10O1O4f3Q3^Q10O1O4O4Q2cQ10O1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3OQ2eQ10O1Q2fQ2gQ2gQ2hQ3aQ2eQ10O1Q2fQ2gQ2gQ2hf8O6Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2kQ10Q43O2Q3PQ2mQ10Q1CO2O4Q2wO7O7Q3NQ2gO1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3OQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3>Q3PQ2pO4Q2wO7Q2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2pQ3PQ2vO4Q2wO7O7Q3NQ2gO1Q3LQ2eQ10O1Q2fQ2gQ2gQ2hQ3OQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q3>Q3PQ2kQ10Q1yO2O4Q2wO7Q3aQ2eQ10O1Q2fQ2gQ2gQ2hf9O6O7Q3NQ2gO1Q3MQ2eQ10O1Q2fQ2gQ2gQ2hQ2dQ2eQ10O1Q2fQ2gQ2gQ2hQ2iQ10Q2uQ10Q2lQ2pO3Q2tQ2uQ10Q2jQ10Q2jQ10Q2lQ2nO3Q2oQ10Q2qQ2oQ10Q2nQ3`O3O3O3Q2mQ10Q42O2O3O4Q2wO7O6O8O8O8Q2xQ2{pB2124pB2125pB2126pB0127pB0128pB0129pB012Ni2X4__x5pB012Xi2Y4__x6pB012YpB012Oi2Z4__p2pB012Zp-0p-0Q10Q10Q10Q10Q10Q10Q11f6Q12f5Q1CO2O2Q3SQ11Q12Q13Q14O1f6O2f9O2Q1PQ10Q1Mf3f4O2Q1MQ1VQ1Vf3Q1]O2Q1^f5Q1^Q1]f6O2O2O2Q42O2O3Q3RpB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112NpB112XpB112YpB112OpB112Zf0Q12p,3cntQ13Q1YQ1\O1O1O2Q17p,3szcp,3cntQ4EfCfGp,1XfDfEp,3CNTO;pB212:pB012;pB012<f1f0O2n2001000010121000000pB212=pB012>pB012?f1f0O2n2001000010121000000pB212=i2[2z4pB212[pB212Ii2\3Hj0pB212\pB212@pB212ApB212BpB212CQ27Q1PQ10Q1Mp,1Xf5O2S4UQ1MQ1VQ1VQ1WQ1JQ10Q3mO3Q1]O2Q1^f1Q3nO2S4VO2Q42O2O3O1eQ27Q1PQ10Q4UQ1MQ1VQ1VQ1WQ1JQ10p,1pO3Q2GO2Q4VO2Q42O2O3O1ei2]2HjpB012]i2^1jpB012^O7O6Q1OQ10Q10Q1PQ1EQ1FQ1Gg03RXQ1UO2Q3lO2Q1Qf0O1O3pB0120O2ei2_3SZRpB212_pB0122i2`<CEIL_RANGE__pB212`pB0123o").
Qed.


Lemma slot_geom :
  m_mem (get_meta_rec st3 g) = Some b /\ (s_regions st3) !! (fst b) = Some r /\ r_kind r = RKGroup
  /\ 0 <= snd b /\ snd b mod 16 = 0 /\ 0 <= idx /\ 16 <= strideg /\ strideg mod 16 = 0
  /\ X + strideg <= round_up_pg (r_len r) /\ 0 <= strideg * idx
  /\ (forall b' gh, (s_groups st3) !! b' = Some gh -> fst b' = fst b -> snd b' + 9 <= X - 4 \/ X + strideg - 4 <= snd b').
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct SO as [Smem Sreg Skind Sb0 Sb16 Sidx Sli Sspan Ss16 Ssmod _ _ _ Snogrp _ _ _ _ _ _ _ _ _].
  fold strideg in Sspan, Ss16, Ssmod, Snogrp.
  assert (SK : 0 <= strideg * idx) by (apply Z.mul_nonneg_nonneg; lia).
  assert (SPAN1 : snd b + 16 + strideg * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact Sspan]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  repeat (split; [first [assumption | unfold X; lia] |]).
  intros b' gh Hb' Hf. unfold X. destruct (Snogrp b' gh Hb' Hf); lia.
Qed.

Lemma X_mod16 : X mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct slot_geom as (_ & _ & _ & B0 & B16 & IDX & S16 & SMOD & _).
  unfold X. rewrite Z.add_assoc, <- Z.add_mod_idemp_l, <- (Z.add_mod_idemp_l (snd b)), B16 by lia. cbn [Z.add].
  rewrite <- Z.mul_mod_idemp_l, SMOD by lia. reflexivity.
Qed.

Lemma nt_tail_hyps :
  meta_slot nt_stT mm
  /\ get_meta_rec nt_stT mm = mkMeta None None None 0 0 0 0 0 0
  /\ (s_regions nt_stT) !! (fst p) = Some r
  /\ 0 <= snd p /\ snd p mod 16 = 0 /\ snd p + 16 <= round_up_pg (r_len r)
  /\ (s_groups nt_stT) !! p = None
  /\ (forall b' gh, (s_groups nt_stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b')
  /\ (forall o v t, snd p <= o < snd p + 12 -> (r_cells (get_shadow nt_stT (fst p))) !! o = Some (v, t) -> (t < s_tick nt_stT)%N)
  /\ s_tick nt_stT = s_tick st3.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001Vp,4CE__O1g03TQg00V?S10g00NES11g0223g023Ig009:S12p,3st3p,1gO2S13O1g00CNS14g00D0S15p,1bO2O3S16Q10Q11g01<6S17g024`S18O1g01=8S19g01=LS1:Q18g01=jS1;Q1:g01>\S1<g01?oS1=Q18O4S1>g01@kS1?Q1:Q1<Q1=Q18O4S1@g01AdS1AQ1:g00N_S1Bp,1bO3S1Cg026:S1Dp,3st3O1O6Q14Q18p,1rO2S1EO3S1FQ10Q11g03VMg03Wfp,1rO1g03Y>O3S1GQ10g00TcS1Hg003RS1Ig01BAS1JQ1:Q1Bp,1bO3S1KO2S1LQ10Q11Q1Bg00Q7S1MQ1Kg00?3S1Ng00R4S1OQ1OQ1OQ1Og00?QS1PO1O1S1QO1S1RO1O1S1SO2S1TQ1IO3S1UQ10Q1HQ1Ip,3idxO2S1VQ10Q1HQ1Sp,7stridegO2S1WQ10Q11Q1BQ1Mp,7stridegQ1SO2S1XQ1IO3S1YQ10Q1Hg00K6S1Zp,1Xp,7stridegO2S1[g01U=g01P_p,1rO1O1S1\O2S1]Q10Q1HQ1Ig00jSS1^p,7stridegp,3idxO2S1_O2S1`g01<XS1aQ1:Q1BO2S1bg02:IS1cQ11Q17Q1cO1Q19Q1bQ1cQ1;Q15g01>>Q1:Q1<Q1Bg01?5S1dO4S1eg01?NQ1:Q1<Q1=Q1BQ1dg01@MS1fO6S1gQ1cO4S1hQ1?Q15Q1eQ1gQ1cO4S1if1g02;aS1jp,3st3O1O6Q14Q1cf0O2S1kO3Q11Q1:Q1AQ1:Q1Bf2O3S1lQ1CO3g01G\S1mQ1HQ1ZQ1JQ1:Q1Bf3O3S1nQ1Ng00RYS1oQ1QO1S1pO1S1qO2S1rg00AVS1sp,1XQ1NQ1QO1S1tO2S1uO2Q1HQ1sQ1[Q1tO2S1vQ1nO2O2pB1000pB1000i202ghpB1120i212b'pB1121S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2Q10Q16Q21Q10g01R6g03RXS22p,2mmO2S23Q10Q11g007bS24Q12Q22p,2mmO2S25g00O=g00PUS26Q15O1Q26Q15O1Q26Q15O1Q1IQ1IQ1IQ1IQ1IQ1IO9S27O3S28Q10Q11Q17Q18O1Q19Q1:Q18Q1>Q1@Q1AQ1:Q1Bp,1pO3S29Q1DQ22O1O6Q1EO3S2:Q10Q1HQ1IQ1JQ1:Q1Bp,1pO3S2;O2S2<Q10Q11Q1BQ1MQ2;Q1SO2Q1IO3S2=Q10Q1HQ1ZQ2;Q1SO2Q1\O2S2>Q10Q11Q17Q1cO1Q19Q15Q1cQ1hQ1ip,1pQ1jQ22O1O6Q26Q1cO1O3S2?Q10Q1bQ1cQ11Q17Q1cO1Q19Q1bQ1cQ1hQ1if1Q1jQ22O1O6Q1kO3S2@Q11Q1:Q1lQ29O3S2AQ1mQ1HQ1rQ2;O2Q1HQ1ZQ2;Q1qO2S2BQ1nO2O2pB1000pB1000pB1120pB1121S2CQ10Q1BQ1BQ1:Q10Q1HQ2;f2O2g0036S2Df2Q1ZQ2;Q1NQ1OQ1OQ1oQ1PO1O1S2EO1S2FO1S2GO2O2O2S2HQ11Q17Q1aQ1BQ1:O2S2IO1S2JQ19Q1BQ2IQ1;Q1BQ1dQ1fQ2IO4S2KQ1?Q1BQ1dQ1fQ2IO4S2Lf3g03ZWS2Mg02W4S2NQ22Q29O2O1O6Q14Q2Ig01ADS2OQ1BQ1:f2f1O4O2O3S2Pg03\0S2Qf2g02BTS2RQ22O1O2pB1000pB1000i221tpB1122i231vpB1123i241opB1124S2SQ11Q1:Q2RQ22O1Q2Rp,3st3O1O3S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]f0Q16Q21Q10Q1FQ20Q2]f0Q1FQ20Q10Q1GQ1~Q2]f0Q1GQ1~Q10Q1LQ1}Q2]f0Q1LQ1}Q10Q1UQ1|Q2]f0Q1UQ1|Q10Q1VQ1{Q2]f0Q1VQ1{Q10Q1WQ1zQ2]f0Q1WQ1zQ10Q1YQ1yQ2]f0Q1YQ1yQ10Q1]Q1xQ2]f0Q1]Q1xQ10Q1`Q1wQ2]f0Q1`Q1wg03\LQ10Q11Q1>Q1DQ22O1Q1Dp,3st3O1O3S2^Q10Q11Q1hQ1jQ22O1Q1jp,3st3O1O3S2_Q10Q11Q1;Q15Q1eQ1gg02?cO4S2`g02A;S2aQ22O1Q2ap,3st3O1O3S2bQ10Q2TQ10Q11Q1:g02ClS2cQ22O1Q2cp,3st3O1O3Q10Q11g00XmS2dQ1aQ1BQ1BO2O1g02EHS2eQ22O1Q2ep,3st3O1O3Q10Q11g03^Gg03__S2fQ22O1Q2fp,3st3O1O3Q11Q1;Q15Q1eQ1gQ1aQ15Q1BO2O4g01B^S2gQ22O1Q2gp,3st3O1O3O2O2O2S2hO2S2iO2S2jO2S2kO2Q10Q2^Q2kQ2]f0Q2^Q2kQ10Q2_Q2jQ2]f0Q2_Q2jQ10Q2bQ2iQ2]f0Q2bQ2iQ10Q2TQ2hQ2]f0Q2TQ2hg01fbS2lQ23Q2\g03a6p,4CE__p,3st3Q22p,2mmg007DS2mQ2`Q2ap,3st3O1Q2`Q11Q2`f0Q2ap,3st3O1O3i251gpB0125g00S>S2nQ2`Q2ap,3st3O1O2Q2aQ22O1f5O6p,4MSmmO6Q2lQ28Q2[Q2mQ24g039`S2oQ11Q15p,2mmp,2mmO3S2pg01GCS2qQ2pO1S2rQ24g03c1Q2pg03cEQ15Q15Q11Q15O1Q1ep,2mmp,2mmO6O2S2sQ27Q12p,3st3p,2mmO2S2tn200100000021000010000Q24Q11Q24f0Q27O3i261mpB0126Q2sQ2oQ2pQ2rO2Q2oQ2pQ2rQ11Q24Q2oQ2pQ2rQ24f0Q27Q2tn200100000021000010000Q27O3f0Q2pQ2nQ24Q27O2i271epB0127f0O1Q2rQ2nQ15p,2mmO2Q2pg03c]S2uQ11Q24Q2tQ27O3f1f0O1O2i283HeqpB2128i291npB0129f0O1i2:1sn200112:00021012710129pB212:Q25g03d<p,2mmO1O6Q2lQ2:Q2ZQ2mQ1>Q1Dp,3st3O1Q1>Q11Q17Q18O1Q19Q1:Q18Q1>Q1@Q29f0O6Q1EO3pB0125fbQ1DQ22O1f=O6Q2lQ2<Q2YQ2nQ1BQ1sQ1^g00k0S2vg00lFS2wp,2jnO1O2g03;7S2xO2S2yO2Q11Q1Bp,1NQ2yO3S2zeS2{Q2zQ2nQ1BQ1ZQ1KQ1ZQ1SQ1_O2O2S2|O2Q11Q1Bp,1XQ2|O3S2}eS2~Q2}Q2nQ1BQ2wp,2scO1O2Q11Q1Bp,3szcQ2wp,2scO1O3S30eS31Q30Q2nQ1Bg0040Q13O1S32O2Q11Q1Bp,7stridegQ32O3S33eS34Q33g03KBS35Q2TQ11Q1Bg03f6S36Q2RQ22O1O1S37Q36Q2Rp,3st3O1O1S38O3S39g03MUS3:Q1:Q1BQ11Q1:O1Q36Q11Q1BO1Q1:Q1:g03fTQ11Q1BQ36f1O1Q36f0O1O3Q11Q1:f1f0O3g03g1f1f0O2O3i2;1ypB012;i2<1xpB012<S3;Q2RQ22O1Q37Q2nQ1BQ37O2Q2Rp,3st3O1Q38Q2nQ1BQ38O2O<S3<f5O4S3=Q39g03gRS3>Q2Rp,3st3O1O1S3?Q1HQ1IQ38O2S3@Q3>Q2RQ22O1O1S3AQ1HQ1IQ37O2S3Bg03h5S3CQ1KQ1SfaO3S3DQ1HQ1IQ1SO2S3EQ1HQ1IQ1TO2S3FpB1000S3GQ3Cp,7stridegQ1SO2S3HQ1HQ1Ip,7stridegO2Q3EQ1HQ1IQ1XO2S3IpB1000pB1000S3Jp,2SCQ10Q1HQ1Ip,2scO2S3KQ2Dp,2scQ1NQ1OQ1OQ2FO1O1O1S3LO2S3MO2S3NQ10Q3KQ3MQ1HQ1IQ2|O2S3Of0Q3KQ3Mp,1JQ10Q1HQ1Ip,2jnO2S3PQ2Dp,2jnQ3LO2S3QO2S3RQ10Q3PQ3QQ3Of0Q3PQ3QQ1BQ1BQ1Bg01[[S3Sg00XAS3Tg01\;S3Ug01\gS3VQ1Bg01_8S3WQ1Bg01_aS3XQ3XQ3Xg01`@S3YO1O1S3ZO1S3[O2S3\Q3VQ1BQ3WQ1BQ3XQ3YO1O2S3]Q3WQ1BQ3YO2S3^O3S3_O3g01`_S3`O2g00WaS3aQ3TO1O3Q2dQ3TO1g01aKS3bQ1Bg00YMS3cQ1Bf2O2S3df1Q3cQ1Bf3O2S3eO4S3fg00YkS3gQ1BO1g00ZIS3hg00ZmS3iQ1BO1g00[XS3jg00\7S3kQ3kg00\WS3lg00][S3mQ3iQ1BO1Q3jQ3kQ3kQ3lg00^?S3nQ1Bg00^jS3oQ1BQ1IO2S3pg00_MS3qg01W7S3rQ1Bg00`4S3sQ1BQ1OQ1PO1O2S3tQ3sQ1BQ1oQ1PO1O2S3uO3S3vO4g00`WS3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3oQ1BQ1SO2S3xQ3qQ3tO4Q3wO7S3yQ26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3pQ3qQ3sQ1BQ1PO2S3zO4Q3wO7Q26Q3kO1Q3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3pQ3qg01XdS3{Q1BQ3zQ3{Q1BQ3xQ3vO3O3O4Q3wO7O8O8O8g00cBQ3iQ1BO1Q3lO2S3|g00cdf0f2Q2ng00dVS3}g00e6S3~O2Q11Q3}g00eVf0f2O2Q3~O3dg00fBQ1BQ1If1O3O4S40i2=4__ffpB212=i2>8__varmappB212>i2?5__witpB212?i2@4__x1pB012@i2A4__x2pB012Ai2B4__x3pB012BQ1BQ1BQ1BQ1HQ1IQ1^f1f2O2O2Q1HQ1Sf2O2Q1HQ1If2O2Q1HQ1IQ1Zf3Q1ZQ1SQ1^f4f5O2O2O2O2pB1000pB1000pB1000pB112@pB112ApB112Bf0p,3idxp,7stridegQ1KfVfbfnO6i2C7__arithpB212Ci2D2H2pB012Di2E2H1pB012Ef1f0O2n2001000000121000000i2F1apB212Fi2G2H0pB012Gi2H1HpB012Hf1f0O2n2001000000121000000pB212Fi2I7__sat17pB212Ii2J7__sat18pB212Ji2K5cstr0pB212Ki2L4cstrpB212Li2M3PT0pB212Mi2N;heq_stridegpB212Ni2O7heq_szcpB212Oi2P5heq_XpB212Pi2Q5heq_NpB212QQ1HQ1IQ1JQ1:Q1BQ2OQ1:Q1BQ1CQ2|O4O3O2eQ2<eQ2lQ2=Q2Xg03hfQ2lQ2>Q2WQ2{Q2zQ2~Q2}Q31Q30Q34Q33Q3=Q39Q3?Q3@Q3AQ3BQ3DQ3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ1HQ1Zp,1XQ1SO2Q1\O2S41f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ41f0Q3PQ3QQ1BQ1BQ1BQ3SQ3TQ3UQ3VQ1BQ3WQ1BQ3ZO2Q3_O3Q3`O2Q3aQ3TO1O3S42Q2dQ3TO1Q3bQ1BQ3bQ1BQ3ef2g00h@S43Q1BO1O4f1Q43Q1BO1O4S44Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3{Q1BQ3zQ3sQ1BQ1QO2S45O3Q3qQ3tO4Q3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3xQ3qQ45O4Q3wO7S46Q26Q3kO1Q3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3{Q1BQ3zQ3xO3Q3qQ3tO4Q3wO7O8O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012BQ1BQ1BQ1BQ1HQ1Zf0f2O2f1O2Q1HQ1Sf3O2S47Q1HQ1Zf2Q1SO2f3O2pB1000pB1000pB112@pB112ApB112Bf0p,7stridegQ1\p,1XfZfbO5pB212CpB012DpB012Ef1f0O2n2001000000121000000pB212FpB012GpB012Hf1f0O2n2001000000121000000pB212FpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QQ1HQ1ZQ1JQ1:Q1BQ2OQ1:Q1BQ1Cp,1XO4O3S48Q1SO2Q1\O2eQ2>eQ2lQ2?Q2VQ2mQ1hQ1jp,3st3O1Q1hQ11Q17Q1cO1Q19Q15Q1cQ1hQ1ip,1pf0O6Q26Q1cO1O3pB0125Q19Q15Q1cQ1hQ1ip,1pQ1jp,3st3O1O6S49Q17Q1cO1Q2nQ17Q1cO1f0O2Q11Q17Q1cO1Q49f0O3S4:Q17Q1cQ4:Q11Q17Q1cO1f1Q26Q1cO1O3i2R1EpB112Rf1Q1cQ11Q17Q1cO1Q49Q1kO3Q2uQ11Q17Q1cO1Q14Q1cf1O2Q26Q1cO1O3fFp,1pf1f0Q2nQ1:Q29O2O4Q1mQ1HQ2BQ1uO2S4;Q1HQ1vQ2;O2S4<O2Q1mQ4;Q4<g01jaS4=f0Q4;Q2nQ1BQ1sQ1^Q2vg03PjS4>Q1Bg03HBS4?p,2jnO1Q1NQ1PO1Q4>Q1Bf0Q1NQ1OQ1PO1O1S4@Q4>Q1Bf0Q1NQ1oQ1PO1O1S4AQ4>Q1Bf0Q1tQ4>Q1Bf0Q1NQ1oQ1OQ1PO1O1S4BO1Q4>Q1Bf0Q1NQ2EO1Q4>Q1Bf0Q1NQ1oQ1oQ1PO1O1S4CO1Q4>Q1Bf0Q1NQ1RO1Q4>Q1Bf0Q1qQ4>Q1Bf0Q1NQ1OQ4BO1S4DO1Q4>Q1Bf0Q2GQ4>Q1Bf0Q1NQ1oQ4CO1S4EO1Q4>Q1Bf0Q1NQ1OQ1pO1S4FO1Q4>Q1Bf0Q1NQ1OQ4DO1O1Q4>Q1Bf0Q1NQ1oQ2FO1S4GO1Q4>Q1Bf0Q1NQ1oQ4EO1S4HO1Q4>Q1Bf0Q1NQ1OQ4FO1S4IO1Q4>Q1Bf0Q1NQ1OQ1oQ4DO1O1S4JO1Q4>Q1Bf0Q1NQ1OQ4GO1O1Q4>Q1Bf0Q1NQ1oQ4HO1S4KO1Q4>Q1Bf0Q1NQ1OQ4IO1O1Q4>Q1Bf0Q1NQ1OQ4JO1O1Q4>Q1Bf0Q1NQ1OQ1oQ4GO1O1S4LO1Q4>Q1Bf0Q1NQ1oQ4KO1S4MO1Q4>Q1Bf0Q1NQ1OQ1oQ4IO1O1S4NO1Q4>Q1Bf0Q1NQ1OQ1oQ4JO1O1S4OO1Q4>Q1Bf0Q1NQ1OQ4LO1S4PO1Q4>Q1Bf0Q1NQ1oQ4MO1S4QO1Q4>Q1Bf0Q1NQ1OQ4NO1S4RO1Q4>Q1Bf0Q1NQ1OQ4OO1O1Q4>Q1Bf0Q1NQ1oQ4PO1S4SO1Q4>Q1Bf0Q1NQ1oQ4QO1S4TO1Q4>Q1Bf0Q1NQ1OQ4RO1S4UO1Q4>Q1Bf0Q1NQ1OQ1oQ4OO1O1S4VO1Q4>Q1Bf0Q1NQ1OQ4SO1S4WO1Q4>Q1Bf0Q1NQ1oQ4TO1S4XO1Q4>Q1Bf0Q1NQ1oQ4UO1O1Q4>Q1Bf0Q1NQ1OQ4VO1O1Q4>Q1Bf0Q1NQ1oQ4WO1O1Q4>Q1Bf0Q1NQ1oQ4XO1S4YO1Q4>Q1Bf0Q1NQ1OQ1OQ1oQ4RO1O1O1S4ZO1Q4>Q1Bf0Q1NQ1OQ1oQ4VO1O1S4[O1Q4>Q1Bf0Q1NQ1OQ1OQ1oQ4SO1O1O1S4\O1Q4>Q1Bf0Q1NQ1oQ4YO1S4]O1Q4>Q1Bf0Q1NQ1OQ4ZO1O1Q4>Q1Bf0Q1NQ1OQ4[O1O1Q4>Q1Bf0Q1NQ1OQ4\O1O1Q4>Q1Bf0Q1NQ1oQ4]O1O1S4^Q4>Q1Bf0Q1IQ1In0112900020010126n0112900020010126n0112900020010126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126n0112900020011126S4_n0112900020011126O2Q2xO2S4`O2Q11Q1Bp,1NQ4`O3S4aeS4bQ4aQ2~Q2}Q2nQ1BQ4>Q1BQ4?p,2scO1Q1NQ1PO1Q4_n0112900020011126S4cO2Q11Q1Bp,3szcQ4cO3S4deS4eQ4dQ34Q33Q35Q2TQ39Q3<f=O4S4fQ39Q3?Q3@Q3AQ3BQ3CQ1KQ1SfiO3S4gQ3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0Q1BQ3aQ3TO1Q2dQ3TO1Q3bQ1BQ3bQ1BQ43Q1BO1f1Q3bQ1BQ3cQ1Bf1O2S4hf1Q43Q1BO1O4O4f1Q43Q1BO1O4Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3{Q1BQ3sQ1BQ4DO2S4iQ3oQ1BQ1qO2S4jO3Q3qg00a7S4kQ1BQ4iQ3oQ1BQ1tO2S4lO3O4Q3wO7Q26Q3kO1g01JNS4mQ3iQ1BO1Q3jQ3kQ3kQ3lf3O6O8Q3|Q40pB212=pB212>pB212?pB012@i2S4__p1pB012Sp-0Q1BQ1HQ1Zf0Q1qO2S4nQ1sf0Q1tO2O2f2pB1000pB112@pB112Sf0Q4=p,1XfDO3pB212Ci2T2H3pB012TpB012Df1f0O2n2001000000121000000pB212FpB012EpB012Gf1f0O2n2001000000121000000pB212FpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QQ4=eQ4=epB012Hf0O1Q4<Q4bQ4aQ2~Q2}Q4eQ4dQ34Q33Q4fQ39Q3?Q3@Q3AQ3BQ4gQ3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0Q1BQ1BQ3aQ3TO1Q2dQ3TO1Q3bQ1BQ3bQ1BQ43Q1BO1f1Q3bQ1BQ3df2Q43Q1BO1O4O4f2Q43Q1BO1O4Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ4kQ1BQ3{Q1BQ4iQ3tO3Q4lO3Q3qQ4iO4Q3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3yQ26Q3kO1Q4mQ3iQ1BO1Q3jQ3kQ3kQ3lf4O6S4oO8O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012Sp-0Q1BQ1BQ1HQ1sQ1Zf1f0O2Q1tO2f1O2Q1HQ1Sf1O2f4pB1000pB1000pB112@pB112ApB112Sf0Q4=p,1Xp,7stridegfDfjO5pB212CpB012TpB012Df1f0O2n2001000000121000000pB212FpB012EpB012Gf1f0O2n2001000000121000000pB212FpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QQ4=eQ4=epB012Hf0O1n200100000021100011000pB2124O2pB012RpB0120f0O1Q11Q17Q1cO1Q49Q26Q1cO1O3Q2nQ17Q1cO1Q26Q1cO1O2pB012Rn10112400021112500f0O1pB212RpB2124Q1jQ22O1f9O6Q2lQ2CQ2UQ1bQ1cQ2@Q2Ag00h^S4pQ1hQ1jQ22O1Q1hQ11Q17Q1cO1Q19Q1bQ1cQ1hQ1if4f0O6Q14Q1cf3O2O3pB0125f1Q1jp,3st3O1f=O6Q11Q17Q1cO1Q19Q1bQ1cQ1hQ1if3Q1jp,3st3O1O6Q14Q1cf2O2O3fFf4f3f0f1O4Q1mQ1HQ1ZQ1JQ1:Q1Bf4O3S4qQ1qO2S4rQ1uO2Q1HQ1vQ4qO2O2Q1mQ1HQ1ZQ1JQ1:Q1Bf5O3S4sQ1qO2Q1uO2Q1HQ1vQ4sO2Q1mQ1HQ1ZQ1JQ1:Q1Bf6O3S4tQ1qO2S4up,1XO2Q1HQ1Zp,1XQ1qO2S4vQ4tO2O2f0Q1HQ4uQ1uO2Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q35Q11Q1:Q1AQ1:Q1Bf;O3S4wQ1CO3Q11Q1BQ36Q4wO1S4xQ36Q1CO1S4yO3S4zQ3:Q1:Q1BQ11Q1:O1Q36Q11Q1BO1Q3;Q4wQ4xQ2nQ1BQ4xO2Q1CQ4yQ2nQ1BQ4yO2O<f8O4S4{Q4zQ35Q2TQ39Q3<f>O4S4|Q39Q3>Q1AQ1:Q1Bf=O3S4}O1S4~Q1HQ1IQ36Q4}O1O2S50Q3?Q3@Q3AQ3BQ3>Q1CO1S51Q1HQ1IQ4yO2S52Q3CQ1KQ1SflO3S53Q3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ1mQ1HQ1ZQ1JQ1:Q1BfEO3S54Q1qO2p,1XO2Q1HQ4vQ54O2O2S55f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ1mQ1HQ1ZQ1JQ1:Q1BfJO3S56Q1qO2p,1XO2Q1HQ4vQ56O2O2S57f0Q3PQ3Qp-0Q1BQ1BQ3aQ3TO1Q2dQ3TO1Q3bQ1BQ3df1Q43Q1BO1O4Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3{Q1BQ3zQ4jO3S58Q3qQ4kQ1BQ3tQ4lO3O4Q3wO7Q26Q3kO1g02goS59Q3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ58Q3qQ3tO4Q3wO7Q4oO7O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012Sp-0Q1BQ1BQ1HQ4nQ1sf1Q1tO2O2Q1mQ1HQ1Zf1Q1qO2f2O2f3O2pB1000pB112@pB112ApB112Sf0Q1HQ4vQ1JQ1:Q1BfNO3S5:O2p,1XQ5:fGO4pB212CpB012TpB012Df1f0O2n2001000000121000000pB212FpB012EpB012Gf1f0O2n2001000000121000000pB212FpB212IpB212Ji2U5cstr2pB212Ui2V5cstr1pB212VpB212KpB212LpB212Mi2W3Hf0pB212WpB212NpB212OpB212PpB212QpB012Hf0O1Q1HQ1vQ4tO2Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q4{Q4zQ4|Q39Q4~Q50Q3?Q3@Q3AQ3BQ51Q52Q53Q3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ55f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ57f0Q3PQ3Qp-0Q1BQ1BQ1BQ42Q2dQ3TO1Q44Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ4kQ1BQ3{Q1BQ3tQ45O3Q4lO3Q3qQ3zO4Q3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ46Q26Q3kO1Q59Q3iQ1BO1Q3jQ3kQ3kQ3lQ4mQ3iQ1BO1Q3jQ3kQ3kQ3lf5O6S5;Q3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3{Q1BQ3tQ4jO3Q3qQ3zO4Q3wO7O7O8O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012BpB012Sp-0Q1BQ1BQ1BQ1HQ1sQ1Zf1f2O2Q1tO2f0O2Q47Q1mf5Q1HQ1Zf3Q1qO2f2O2O2pB1000pB1000pB112@pB112ApB112BpB112Sf0Q1HQ1ZQ5:Q1qO2p,1XO2p,7stridegp,1XQ5:fGfmO6pB212CpB012TpB012Df1f0O2n2001000000121000000pB212FpB012EpB012Gf1f0O2n2001000000121000000pB212FpB212IpB212JpB212UpB212VpB212KpB212LpB212MpB212WpB212NpB212OpB212PpB212QpB012Hf0O1n200100000021100011000pB2124Q1mQ1HQ4rQ48O2Q1HQ1ZQ48Q1qO2Q4qO2O2eQ1mQ1HQ4rQ2;O2Q1HQ2BQ4qO2O2ei2X3Hb'pB212Xi2Y2HfpB012YpB012XpB0120pB0121Q2lQ2SQ2TQ1BQ1BQ1:Q2HQ2PQ2mQ1:Q2Rp,3st3O1Q1:Q2Qf3f0O2pB0129Q4pQ2JQ19Q1BQ2IQ2KQ2Lf4Q2MQ2NQ22Q1CO2O1O6Q2JQ11Q2Jf0Q14Q2IQ2OQ1BQ1:f4f3O4O2O3pB0124f0Q19Q1BQ2IQ2KQ2Lf4Q2MQ2Np,3st3Q1CO2O1O6S5<g03j`f4g02lZQ10Q1HQ1NQ1PO1p,3szcO2Q1Hp,3szcQ4^O2O2g03lbS5=f5O1Q1mQ11Q1Bf6Q1sp,1XQ4AO2S5>O3Q1mQ11Q1Bf6Q1sp,1XQ4@O2S5?O3Q1mQ11Q1Bf6Q1sp,1XQ1NQ1PO1O2S5@O3g01H6S5AQ1BQ1BQ10Q10Q1HQ1If0O2Q1Hf0p,3cntO2O2S5BQ11Q1Bf7Q1ZQ1Zp,1XQ2GO2S5CQ1^f0Q1^Q1Sp,3szcO2S5DO2O2S5EO3O2i2Z1jpB012ZO2O2O2Q4=f0Q11Q1Bf7Q5>O3Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q4|Q39Q3?Q3@Q3AQ3BQ3CQ1KQ1SfjO3Q3GQ3HQ3Jg03?AS5Fp,7stridegQ1SO2S5GQ2qQ11Q1BQ1SQ1IO3O1S5HQ11Q1Bp,7stridegQ1ZQ1^Q1Sg02]`S5Ip,7stridegQ1SO2O2Q1XO2O3pB1000S5Jg03?bS5Kp,7stridegQ1SQ2ng00VZg03@IO2Q2DQ1IQ1SO2eS5LO3S5MQ10Q3IQ2DQ1XQ1SO2O2S5Ng03@oS5Og03AKS5Pp,7stridegQ1SO2S5QeS5RQ5QQ5FQ1KQ1SO2S5SQ5HQ11Q1BQ1KQ1ZQ1^Q1SQ5IQ1KQ1SO2O2Q1TO2O3pB1000S5TQ5KQ1KQ1SQ5LO3S5UQ10Q3FQ2DQ1TQ1SO2O2S5VQ5OQ5PQ1KQ1SO2S5WeS5XQ5Wp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0p-0Q1BQ1BQ3aQ3TO1Q2dQ3TO1Q3bQ1BQ3bQ1BQ3bQ1BQ43Q1BO1f2Q3dO4f2Q3bQ1BQ4hf2Q43Q1BO1O4O4f2Q43Q1BO1O4S5YQ3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3sQ1BQ2FO2S5Zg01X=S5[Q4kQ1BQ4iQ3oQ1BQ4AO2O3O4Q3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lg00]7S5\Q3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ4iQ3qQ5ZO4Q3wO7S5]Q4oO7Q26Q3kO1Q5;O8S5^O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012Si2[4__p2pB012[p-0p-0Q1BQ1BQ11Q1Bf1Q1sf0Q4AO2O3Q10Q1Hf1f2O2f3O2f5pB1000S5_pB1000pB112@pB112ApB112SpB112[f0Q4=Q2DfRQ5CO2fRp,1XfJfOO6pB212Ci2\2H9pB012\i2]2H8pB012]f1f0O2n2001000000121000000pB212Fi2^2H7pB012^i2_2H6pB012_f1f0O2n2001000000121000000pB212FQ4=ei2`2H5pB212`i2a2H4pB212apB212TpB212DpB212EpB212GpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB012Rf0O1Q1mQ11Q1Bf7Q5?O3Q1mQ11Q1Bf7Q5@O3Q5AQ1BQ1BQ10Q5BQ11Q1Bf8Q5EO3O2pB012ZO2O2O2Q1mQ11Q1Bf8Q5?O3Q1mQ11Q1Bf8Q5@O3Q5AQ1BQ1BQ10Q5BQ11Q1Bf9Q5EO3O2pB012ZO2O2Q4=f0Q11Q1Bf9Q5?O3Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q35Q2TQ39Q3<f@O4Q39Q3?Q3@Q3AQ3BQ53Q3GQ3HQ3JQ5GQ5JQ5MQ5NQ5RQ5QQ5SQ5TQ5UQ5VQ5XQ5Wp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0p-0Q1BQ1BQ3aQ3TO1Q2dQ3TO1Q5YQ3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5ZQ5[Q4kQ1BQ4iQ3oQ1BQ4@O2O3O4Q3wO7Q26Q3kO1Q5^O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012SpB012[p-0p-0Q1BQ1BQ11Q1Bf1Q1sf0Q4@O2O3Q5_pB1000pB112@pB112ApB112SpB112[f0Q4=Q2DfTQ5CO2fTp,1XfJfQO6pB212CpB012\pB012]f1f0O2n2001000000121000000pB212FpB012^pB012_f1f0O2n2001000000121000000pB212FQ4=epB212`pB212apB212TpB212DpB212EpB212GpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB012Rf0O1Q1mQ11Q1Bf9Q5@O3Q5AQ1BQ1BQ10Q5BQ11Q1Bf:Q5EO3O2pB012ZO2O2Q1mQ11Q1Bf:Q5@O3Q5AQ1BQ1BQ10Q5BQ11Q1Bf;Q5EO3O2pB012ZO2Q4=f0Q11Q1Bf;Q5@O3Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q35Q2TQ39Q3<fBO4Q39Q3?Q3@Q3AQ3BQ3CQ1KQ1SfnO3Q3GQ3HQ3JQ5GQ5JQ5MQ5NQ5RQ5QQ5SQ5TQ5UQ5VQ5XQ5Wp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0p-0Q1BQ1BQ3aQ3TO1Q2dQ3TO1Q5YQ3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5ZQ5[Q4kQ1BQ4iQ3oQ1BQ1NQ1PO1O2S5`O3O4Q3wO7Q26Q3kO1Q5^O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012SpB012[p-0p-0Q1BQ1BQ11Q1Bf1Q1sf0Q1NQ1PO1O2O3Q5_pB1000pB112@pB112ApB112SpB112[f0Q4=Q2DfVQ5CO2fVp,1XfJfSO6pB212CpB012\pB012]f1f0O2n2001000000121000000pB212FpB012^pB012_f1f0O2n2001000000121000000pB212FQ4=epB212`pB212apB212TpB212DpB212EpB212GpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB012Rf0O1Q5AQ1BQ1BQ10Q5BQ11Q1Bf<Q5EO3O2pB012ZO2Q5AQ1BQ1BQ10Q5BQ11Q1Bf=Q5EO3O2pB012ZQ4=f0Q1BQ10Q5BQ11Q1Bf?Q5EO3O2Q10Q10Q1HQ1If1O2Q1Hf1p,3cntO2O2Q11Q1Bf@Q1ZQ5CQ1^f1Q5DO2O2O3Q4=f0Q10Q1HQ1If3O2Q1Hf3p,3cntO2O2Q11Q1BfCQ1ZQ5CQ1^f4Q5DO2O2O3Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q35Q2TQ39Q3<fJO4Q39Q3?Q3@Q3AQ3BQ3CQ1KQ1SfvO3Q3GQ3HQ3JQ5GQ5JQ5MQ5NQ5RQ5QQ5SQ5TQ5UQ5VQ5XQ5Wp,2SCQ3NQ10Q3KQ3MQ4=f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ4=f0Q3PQ3Qp-0Q1BQ1BQ1BQ1BQ1BQ3SQ3Tg01g=S5aQ3VQ1Bg01]PQ1Bg01^9S5bQ1Bg01^ZQ1PO1O2Q3WQ1BQ3XQ3XQ3[O1O1S5cO2S5dO3Q3]O3Q5aQ3VQ1BQ3WQ1BQ3XQ5cO1O2S5eQ3\O3Q3UQ3VQ1Bg01giS5fQ1Bg02kMQ1Bg01i;Q1BQ1Qg01i\Q1BQ5bQ1BQ1NQ1PO1O2Q1PQ5bQ1BQ1IO2O4O3O2S5gQ3]O3Q3VQ1BQ5fQ1BQ5gQ3^O3Q3VQ1BQ5fQ1BQ5eQ5eO3Q3VQ1BQ5fQ1Bg01hRQ1BQ4@O2S5hQ5fQ1BQ5dQ3]O3O3Q5fQ1BQ5hQ5fQ1BQ5dQ3^O3O3O3O3O3O3Q3`O2O2O2Q3aQ3TO1O3Q2dQ3TO1Q3bQ1BQ3bQ1BQ3bQ1BQ43Q1BO1f5Q3cQ1Bf4O2O4f1Q3bQ1BQ3ef5Q43Q1BO1O4O4f5Q3bQ1BQ3bQ1BQ43Q1BO1f2Q3cQ1Bf5O2O4f5Q43Q1BO1O4O4Q3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5ZQ5[Q3{Q1BQ3{Q1BQ4iQ3oQ1BQ2GO2S5iO3S5jQ3rQ1BQ3sQ1BQ1oQ2EO1O2Q3rQ1BQ3xQ3sQ1BQ4BO2S5kO3O3O3O4Q3wO7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ5\Q3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5`Q3qQ5kO4Q3wO7Q3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5kQ3qQ3oQ1BQ4^O2O4Q3wO7O7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ5\Q3iQ1BO1Q3jQ3kQ3kQ3lQ5]Q3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ5Zg00aZS5lQ5jO4Q3wO7O7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3yQ26Q3kO1Q4mQ3iQ1BO1Q3jQ3kQ3kQ3lf7O6O8O8O8O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012Bi2b4__x4pB012bi2c4__x5pB012cpB012Sp-0Q1BQ1BQ1BQ1BQ1BQ11Q1Bf3Q1ZQ1Zf2Q2GO2Q1^f4Q1^Q1Sf1O2O2O2O3Q10Q1HQ1NQ1PO1f2O2Q1Hf2Q4^O2O2Q10Q1Hf4f5O2Q2Df5Q1Zf4Q2GO2O2O2Q47f9pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112bpB112cpB112Sf0Q4=fOf^p,1Xp,3szcp,7stridegfJfYf[f}O:pB212CpB012\pB012]f1f0O2n2001000000121000000pB212FpB012^pB012_f1f0O2n2001000000121000000pB212FQ4=epB212`pB212apB212TpB212DpB212EpB212GpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB012Ri2d2HjpB012df1f0O2n2001000000121000000pB012GpB012Zf1f0O2n200100000012112<000pB012Gf0O1n200100000021100011000pB012Gf0O1n201100000021100011000pB012Gf0O1n201100000021100011000pB012GQ2qQ5=f5O1O1epB212HO2O6Q11Q2JQ5<Q14Q2IQ2OQ1BQ1:f3f2O4O2O3p,6FRESH3f5f4f3Q2{Q2zQ2~Q2}Q31Q30Q34Q33Q35Q2TQ39Q3<f;O4Q39Q3?Q3@Q3AQ3BQ3CQ1KQ1SfgO3Q3GQ3HQ3Jp,2SCQ3NQ10Q3KQ3MQ10Q1Hp,1Xf@O2Q2Df@Q1vO2O2f0Q3KQ3Mp,1JQ3RQ10Q3PQ3QQ10Q1Hp,1XfEO2Q2DfEQ1vO2O2f0Q3PQ3QQ1BQ1BQ1BQ42Q2dQ3TO1Q3fQ3gQ1BO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ5\Q3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3zQ3qQ3tO4Q3wO7S5mQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3tQ5lQ3{Q1BQ3zQ5iO3O4Q3wO7O7Q26Q3kO1Q3hQ3iQ1BO1Q3jQ3kQ3kQ3lQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3xQ3qQ3uO4Q3wO7Q26Q3kO1Q5\Q3iQ1BO1Q3jQ3kQ3kQ3lQ5mQ3mQ3iQ1BO1Q3jQ3kQ3kQ3lQ3nQ1BQ3tQ5lQ4kQ1BQ3{Q1BQ3zQ3uO3Q4lO3O4Q3wO7O7O8O8Q3|Q40pB212=pB212>pB212?pB012@pB012ApB012BQ1BQ1BQ1BQ10Q1Hf0f1O2Q2Df1Q1Zf0Q2GO2O2O2Q47Q10Q1Hf2f3O2Q2Df3Q1sQ1Zf2f4O2Q1tO2O2O2pB1000pB1000pB112@pB112ApB112Bf0p,7stridegfIp,1XfFfhO5pB212CpB012DpB012Ef1f0O2n2001000000121000000pB212FpB012GpB012Hf1f0O2n2001000000121000000pB212FpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212Qf0O5i2e2HcpB212eQ2RQ22O1f6O6pB012ei2f2HopB012fpB0122pB0123pB0124f1O4O4O4O4O4O4O4O4O4i2g2_HpB012gi2h2PTpB012hf1f0O2n2011000010121000000pB012Hi2i2PApB012if1f0O2n2011000010121000000pB012Hi2j2PGpB012jf1f0O2n2011000010121000000pB012Hi2k2PRpB012kf1f0O2n2011000010121000000pB212Fi2l3NOGpB012li2m2SKpB012mf1f0O2n2011000010121000000pB012Hi2n4SPANpB012nf1f0O2n2011000010121000000pB012Hi2o4SMODpB012of1f0O2n2011000010121000000pB012Hi2p3S16pB012pf1f0O2n2011000010121000000pB012Hi2q3IDXpB012qf1f0O2n2011000010121000000pB012Hi2r3B16pB012rf1f0O2n2011000010121000000pB012Hi2s2B0pB012sf1f0O2n2011000010121000000pB012Hi2t5SkindpB012tf1f0O2n2011000010121000000pB012Hi2u4SregpB012uf1f0O2n2011000010121000000pB012Hi2v4SmempB012vf1f0O2n2011000010121000000pB212Fi2w<CEIL_RANGE__pB212wo").
Qed.



Let stF := st_model nt_stT sc cnt (cnt - 1) mm p.

Lemma ntF_rec_mt : get_meta_rec stF mm = sm_rec sc cnt (cnt - 1) 0 mm p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  apply smg_rec_mt; [exact SC| exact CNT| apply (proj1 (proj2 nt_tail_hyps))| apply (proj1 (proj2 (proj2 (proj2 nt_tail_hyps))))].
Qed.

Lemma ntF_stride : get_stride (get_meta_rec stF mm) = 16 * szc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite ntF_rec_mt, smg_stride by (exact SC || exact CNT). rewrite andb_false_r. reflexivity. Qed.

Lemma ntF_shadow_eq : s_shadow stF = s_shadow (hdr_havoc p nt_stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (proj1 (proj2 (smg_proj nt_stT sc cnt (cnt - 1) mm p))). Qed.

Lemma ntF_cell_read_other o : ~ (X <= o < X + 12) ->
  cell_read (get_shadow stF (fst b)) o = cell_read (get_shadow nt_stT (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). apply cell_read_hdr_havoc_other; [exact X_mod16| exact Ho].
Qed.

Lemma ntF_cells o : (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow nt_stT (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). rewrite (proj1 (cells_hdr_havoc nt_stT p)). reflexivity.
Qed.

Lemma ntF_havp : r_havp (get_shadow stF (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite (proj2 (cells_hdr_havoc nt_stT p)). unfold p. cbn [fst]. apply (proj2 ntT_hav).
Qed.

Lemma ntF_hav u : u <> X / 16 -> (r_hav (get_shadow stF (fst b))) !! u = (r_hav (get_shadow st3 (fst b))) !! u.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite hav_hdr_havoc_other by exact NE. unfold p. cbn [fst]. rewrite (proj1 ntT_hav). reflexivity.
Qed.


Lemma nt_slot_ok (req : Z) : 0 <= req -> req + 4 <= 16 * szc -> slot_ok stF mm p r 0 req.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g00N_S10g0000p,4CE__O1g001Vp,4CE__O1g00TcS11g003RS12f1O2S13Q11g00K6S14f2g00?3S15g00R4S16Q16g00?QS17O1O1S18O1S19O2g00jSS1:Q15Q16Q16Q18O1S1;O1S1<O1S1=p,3szcO2S1>O2g02lZg00V?S1?Q11Q15Q17O1p,3szcO2S1@Q11p,3szcQ15g00RYS1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ17O1O1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO2S1NO2g03TQQ1?g00NES1Og0223S1Pg023IS1Qg009:S1Rp,3st3p,1gO2S1SO1g00CNS1Tg00D0S1Up,1bO2O3S1VQ1?Q1Og01<6S1Wg024`S1XO1g01=8S1Yg01=LS1ZQ1Xg01=jS1[Q1Zg01>\S1\g01?oS1]Q1XO4S1^g01@kS1_Q1ZQ1\Q1]Q1XO4S1`g01AdS1aQ1ZQ10p,1bO3S1bg026:S1cp,3st3O1O6Q1TQ1Xp,1rO2S1dO3S1eQ1?Q1Og03VMg03Wfp,1rO1g03Y>O3S1fQ1?Q11Q12g01BAS1gQ1ZQ10p,1bO3S1hO2S1iQ1?Q1OQ10g00Q7S1jQ1hQ1=O2S1kQ12O3S1lQ1?Q11Q12p,3idxO2S1mQ1?Q11Q1=p,7stridegO2S1nQ1?Q1OQ10Q1jp,7stridegQ1=O2S1oQ12O3S1pQ1?Q11Q14p,1Xp,7stridegO2S1qg01U=g01P_p,1rO1O1S1rO2S1sQ1?Q11Q12Q1:p,7stridegp,3idxO2S1tO2S1ug01<XS1vQ1ZQ10O2S1wg02:IS1xQ1OQ1WQ1xO1Q1YQ1wQ1xQ1[Q1Ug01>>Q1ZQ1\Q10g01?5S1yO4S1zg01?NQ1ZQ1\Q1]Q10Q1yg01@MS1{O6S1|Q1xO4S1}Q1_Q1UQ1zQ1|Q1xO4S1~f1g02;aS20p,3st3O1O6Q1TQ1xf0O2S21O3Q1OQ1ZQ1aQ1ZQ10f2O3S22Q1bO3g01G\S23Q11Q14Q1gQ1ZQ10f3O3S24Q15Q1AQ18O1S25O1S26O2S27g00AVS28p,1XQ19O2S29O2Q11Q28Q1qQ19O2S2:Q24O2O2pB1000pB1000i202ghpB1120i212b'pB1121S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2Q1?Q1VQ2Dg01kgS2Ep,3stFp,2mmp,1pp,1rQ12f6O6f0Q1VQ2DQ1?Q1eQ2CQ2Ep,3stFp,2mmp,1pp,1rQ12f:O6f0Q1eQ2CQ1?Q1fQ2BQ2Ep,3stFp,2mmp,1pp,1rQ12f>O6f0Q1fQ2BQ1?Q1iQ2AQ2Ep,3stFp,2mmp,1pp,1rQ12fBO6f0Q1iQ2AQ1?Q1lQ2@Q2Ep,3stFp,2mmp,1pp,1rQ12fFO6f0Q1lQ2@Q1?Q1mQ2?Q2Ep,3stFp,2mmp,1pp,1rQ12fJO6f0Q1mQ2?Q1?Q1nQ2>Q2Ep,3stFp,2mmp,1pp,1rQ12fNO6f0Q1nQ2>Q1?Q1pQ2=Q2Ep,3stFp,2mmp,1pp,1rQ12fRO6f0Q1pQ2=Q1?Q1sQ2<Q2Ep,3stFp,2mmp,1pp,1rQ12fVO6f0Q1sQ2<Q1?Q1uQ2;Q2Ep,3stFp,2mmp,1pp,1rQ12fZO6f0Q1uQ2;g03n_Q1?g01R6S2Fg03RXS2Gp,2mmO2S2HQ1?Q1Og007bS2IQ1RQ2Gp,2mmO2g00O=g00PUS2JQ1UO1Q2JQ1UO1Q2JQ1UO1Q12Q12Q12Q12Q12Q12O9O3S2KQ1?Q1OQ1WQ1XO1Q1YQ1ZQ1XQ1^Q1`Q1aQ1ZQ10p,1pO3S2LQ1cQ2GO1O6Q1dO3S2MQ1?Q11Q12Q1gQ1ZQ10p,1pO3S2NO2S2OQ1?Q1OQ10Q1jQ2NQ1=O2S2PQ12O3S2QQ1?Q11Q14Q2NQ1=O2S2RQ1rO2S2SQ1?Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~p,1pQ20Q2GO1O6Q2JQ1xO1O3S2TQ1?Q1wQ1xQ1OQ1WQ1xO1Q1YQ1wQ1xQ1}Q1~f1Q20Q2GO1O6Q21O3Q1OQ1ZQ22Q2LO3S2UQ23Q11Q27Q2NO2Q11Q14Q2NQ26O2S2VQ24O2O2pB1000pB1000pB1120pB1121S2WQ1?Q10Q10Q1ZQ1?Q11Q2Nf2O2g0036S2Xf2Q14Q2NQ15Q16Q16Q1AQ17O1O1S2YO1S2ZO1S2[O2O2O2Q1OQ1WQ1vQ10Q1ZO2S2\O1Q1YQ10Q2\Q1[Q10Q1yQ1{Q2\O4Q1_Q10Q1yQ1{Q2\O4f3g03ZWg02W4S2]Q2GQ2LO2O1O6Q1TQ2\g01ADS2^Q10Q1Zf2f1O4O2O3g03\0f2g02BTS2_Q2GO1O2pB1000pB1000i221tpB1122i231vpB1123i241opB1124S2`Q1OQ1ZQ2_Q2GO1Q2_p,3st3O1O3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2Q1?Q2HQ2iQ2Ep,3stFp,2mmp,1pp,1rQ12f_O6f0Q2HQ2iQ1?Q2KQ2hQ2Ep,3stFp,2mmp,1pp,1rQ12fcO6f0Q2KQ2hQ1?Q2MQ2gQ2Ep,3stFp,2mmp,1pp,1rQ12fgO6f0Q2MQ2gQ1?Q2OQ2fQ2Ep,3stFp,2mmp,1pp,1rQ12fkO6f0Q2OQ2fQ1?Q2QQ2eQ2Ep,3stFp,2mmp,1pp,1rQ12foO6f0Q2QQ2eQ1?Q2SQ2dQ2Ep,3stFp,2mmp,1pp,1rQ12fsO6f0Q2SQ2dQ1?Q2TQ2cQ2Ep,3stFp,2mmp,1pp,1rQ12fwO6f0Q2TQ2cQ1?Q2WQ2bQ2Ep,3stFp,2mmp,1pp,1rQ12f{O6f0Q2WQ2bQ1?Q2`Q2aQ2Ep,3stFp,2mmp,1pp,1rQ12p+01@O6f0Q2`Q2ag040^Q1OQ10g0040S2jQ1Rp,3stFp,2mmO2S2kO1S2lQ1>O3g042[p,4CE__Q28p,3cntQ15Q17O1O2S2mg00S>S2nQ10Q28Q1:g00k0S2og00lFS2pp,2jnO1O2g03;7O2S2qO2Q1OQ10p,1NQ2qO3S2reS2sQ2rQ2nQ10Q14Q1hQ14Q1=Q1tO2O2S2tO2Q1OQ10p,1XQ2tO3S2ueS2vQ2uQ2nQ10Q2pp,2scO1O2Q1OQ10p,3szcQ2pp,2scO1O3S2weS2xQ2wQ2nQ10Q2jQ1SO1S2yO2Q1OQ10p,7stridegQ2yO3S2zeS2{Q2zg03KBS2|Q2aQ1OQ10g03f6S2}Q2_Q2GO1O1S2~Q2}Q2_p,3st3O1O1S30O3S31g03MUS32Q1ZQ10Q1OQ1ZO1Q2}Q1OQ10O1Q1ZQ1Zg03fTQ1OQ10Q2}f1O1Q2}f0O1O3Q1OQ1Zf1f0O3g03g1f1f0O2O3i251ypB0125i261xpB0126S33Q2_Q2GO1Q2~Q2nQ10Q2~O2Q2_p,3st3O1Q30Q2nQ10Q30O2O<S34f5O4S35Q31g03gRS36Q2_p,3st3O1O1S37Q11Q12Q30O2S38Q36Q2_Q2GO1O1S39Q11Q12Q2~O2S3:g03h5S3;Q1hQ1=fvO3Q11Q12Q1=O2S3<Q11Q12Q1kO2S3=pB1000S3>Q3;p,7stridegQ1=O2S3?Q11Q12p,7stridegO2Q3<Q11Q12Q1oO2S3@pB1000pB1000S3AQ3;Q2NQ1=fOO3Q3<Q11Q12Q2PO2S3BpB1000S3Cp,2SCQ1?Q11Q12p,2scO2S3DQ2Xp,2scQ15Q16Q16Q2ZO1O1O1S3EO2S3FO2S3GQ1?Q3DQ3FQ1?Q11Q12Q2mO2S3HQ11Q2mQ15Q1DO1S3IO2O2S3Jf0Q3DQ3Fp,1JQ1?Q11Q12p,2jnO2S3KQ2Xp,2jnQ3EO2S3LO2S3MQ1?Q3KQ3LQ3Jf0Q3KQ3LQ10g00WaS3Ng00XAS3OO1g00XmS3PQ3OO1g00YMS3QQ10f1O2S3Rg00YkS3SQ10O1g00ZIS3Tg00ZmS3UQ10O1g00[XS3Vg00\7S3WQ3Wg00\WS3Xg00]7S3YQ3UQ10O1Q3VQ3WQ3WQ3Xg00][S3ZQ3UQ10O1Q3VQ3WQ3WQ3Xg00^?S3[Q10g00^jS3\Q10Q15Q17O1O2S3]g00_MS3^g00`4S3_Q10Q17O2S3`O4g00`WS3aO7S3bQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q3^Q3\Q10Q15Q16Q1<O1S3cO1S3dO2S3eO4Q3aO7S3fO7Q2JQ3WO1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3\Q10Q12O2S3gQ3^g00a7S3hQ10Q3`Q3]O3S3iO4Q3aO7S3jQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3iQ3^Q3\Q10Q3IO2O4Q3aO7O7O8g00cBQ3UQ10O1Q3XO2S3kg00cdf0f2Q2ng00dVS3lg00e6S3mO2Q1OQ3lg00eVf0f2O2Q3mO3dg00fBQ10Q12f1O3O4S3ni274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:Q10Q1?Q11Q15Q17O1f0O2S3oQ11f0Q3dO2S3pO2Q1?Q11Q12Q28f1Q15Q17O1O2S3qO2S3rQ11Q3qQ3IO2O2pB1000pB112:f0p,3cntp,3CNTO2i2;7__arithpB212;i2<2H2pB012<i2=2H1pB012=f1f0O2n2001000000121000000i2>1apB212>i2?2H0pB012?i2@1HpB012@f1f0O2n2001000000121000000pB212>i2A7__sat17pB212Ai2B7__sat18pB212Bi2C7__sat19pB212Ci2D5cstr0pB212Di2E4cstrpB212Ei2F4TTK0pB212Fi2G;heq_stridegpB212Gi2H7heq_szcpB212Hi2I5heq_XpB212Ii2J5heq_NpB212JO3Q1?Q1?Q11Q15Q17O1g00FcQ2mO1S3sO2S3tQ2XQ3sg00QWS3uQ15Q16Q17O1O1S3vQ3dO2S3wO2O2S3xQ11Q3uQ3vQ2mO2S3yQ3sO2S3zO2Q1?Q3xQ3zQ2Ep,3stFp,2mmp,1pp,1rQ12p+01FO6f0Q3xQ3zg044Lp,4CE__Q2Gp,2scp,3cntQ2mp,2mmp,1pO7Q1?Q1OQ1^Q1cg0465Q2Gp,2scp,3cntQ2mp,2mmp,1pO6S3{O1Q1cQ2GO1O3S3|Q1?Q1OQ1[Q1ZQ1\Q1]g027UO4g028oS3}Q3{O1Q3}g00Ljp,1pQ2GO2O1O3S3~Q1?Q1OQ1}Q20Q3{O1g02=;Q1UQ1xQ1}g02=OQ1UQ1xQ1}g02=kQ1UQ1zQ1|Q1xO4O4p,1pg02>KQ1TQ1Up,2mmO2g00faQ2mQ3IO2O2S40Q20Q2GO1O7O3S41Q1?Q1OQ1[Q1UQ1zQ1|g02?cO4S42g02A;S43Q3{O1Q43Q2GO1O3S44Q1?Q1OQ1ZQ2_Q3{O1Q2_Q2GO1O3Q1?Q1OQ1Zg02ClS45Q3{O1Q45Q2GO1O3Q1?Q1OQ3PQ1vQ10Q10O2O1S46g02EHS47Q3{O1Q47Q2GO1O3Q1?Q1Og02Fdg02H@S48g02IWS49Q3{O1S4:O1Q48Q49Q2GO1O1O3Q1?Q1OQ10g02JlS4;Q4:O1Q4;Q49Q2GO1O1O3Q1OQ1Pg02LLS4<Q4:O1Q4<Q49Q2GO1O1O3O2O2O2O2O2S4=O2S4>O2S4?O2S4@O2Q1?Q3|Q4@Q2Ep,3stFp,2mmp,1pp,1rQ12p+01KO6f0Q3|Q4@Q1?Q3~Q4?Q2Ep,3stFp,2mmp,1pp,1rQ12p+01OO6f0Q3~Q4?Q1?Q41Q4>Q2Ep,3stFp,2mmp,1pp,1rQ12p+01SO6f0Q41Q4>Q1?Q44Q4=Q2Ep,3stFp,2mmp,1pp,1rQ12p+01WO6f0Q44Q4=g03\LQ1?Q1OQ1^Q1cQ2GO1Q1cp,3st3O1O3S4AQ1?Q1OQ1}Q20Q2GO1Q20p,3st3O1O3S4BQ1?Q1OQ42Q43Q2GO1Q43p,3st3O1O3S4CQ1?Q2aQ1?Q1OQ1ZQ45Q2GO1Q45p,3st3O1O3Q1?Q1OQ46Q47Q2GO1Q47p,3st3O1O3Q1?Q1Og03^Gg03__S4DQ2GO1Q4Dp,3st3O1O3Q1OQ1[Q1UQ1zQ1|Q1vQ1UQ10O2S4EO4S4Fg01B^S4GQ2GO1Q4Gp,3st3O1O3O2O2O2S4HO2S4IO2S4JO2S4KO2Q1?Q4AQ4KQ2Ep,3stFp,2mmp,1pp,1rQ12p+01\O6f0Q4AQ4KQ1?Q4BQ4JQ2Ep,3stFp,2mmp,1pp,1rQ12p+01`O6f0Q4BQ4JQ1?Q4CQ4IQ2Ep,3stFp,2mmp,1pp,1rQ12p+01dO6f0Q4CQ4IQ1?Q2aQ4HQ2Ep,3stFp,2mmp,1pp,1rQ12p+01hO6f0Q2aQ4Hg020Sp,3stFp,2mmp,1pp,1rQ12p+01kg007DS4LQ2Ig047^p,2scp,3cntQ2mQ12p,2mmp,1pO6S4MQ2IQ1OQ1PQ1Qf0O1Q1TQ1Up,1pO2S4NO3i2K1mpB012KQ2nQ1PQ4NO2Q2kg049ES4OO6Q4LQ1^Q1cQ2GO1Q1^Q1OQ1WQ1XO1Q1YQ1ZQ1XQ1^Q1`Q2Lf0O6Q1dO3i2L1gpB012LS4PQ4LQ1^Q1cp,3st3O1Q4Pp+01_Q1cQ2GO1f=O6Q1cp,3stFO1fNO6p+01[fmfiQ4LQ2IQ4MQ2IQ1?Q11Q12Q12O2S4QQ11Q12g00mbS4Rf0O1O2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q2|Q2aQ31Q34f]O4S4SQ31Q37Q38Q39Q3:Q3;Q1hQ1=p+01_O3S4TQ3>g00T;S4UQ3vQ2mO2S4VQ2XQ12Q3vO2S4WQ3HQ2XQ12Q3yO2pB1000S4XpB1000S4YQ11Q12Q3vO2S4Zg00U?S4[g00U[S4\Q3vQ2mf1O3pB0000i2M2HapB012MS4]Q4ZQ4[Q11Q12Q3yO2S4^pB1000pB112MS4_Q4UQ3vQ3dO2S4`Q4WQ11Q12Q3dO2Q2XQ12Q3wO2pB1000S4apB1000S4bQ4ZQ4[Q4\Q3vQ3df1O3pB0000pB012MS4cQ4ZQ4[Q11Q12Q3wO2S4dpB1000pB112MS4eQ3?Q3AQ3;Q2NQ1=f{O3S4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q4QQ3HO2S4gf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ4gf0Q3KQ3Lf=Q2ng00VZS4hg00W@Q12Q3vO2O2Q4WeS4iO1S4jQ4af@Q4iO1S4kQ4Xp-0Q10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3bg01JNS4lQ3UQ10O1Q3VQ3WQ3WQ3Xf3O6S4mO7S4nQ2JQ3WO1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q3gO4Q3aO7S4oQ3jO7O8Q3kQ3npB2127pB2128pB2129pB012:i2N4__p1pB012Np-0Q10Q1?Q3of1O2S4pQ1?Q4QQ3rO2pB1000pB112:pB112Nf0Q11p,3cntQ3dO2S4qp,3cntp,3CNTO3S4rpB212;i2O7__sat22pB212Oi2P7__sat20pB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212Pi2Q7__sat21pB212QpB212Oi2R7__sat23pB212RpB212DpB212EpB212Fi2S3PT0pB212SpB212GpB212HpB212IpB212JQ1?Q4QQ11Q12Q4RQ4MO1S4sO2O2eQ2kQ4OO6Q4LQ2IQ4MQ2IQ2XQ4Rf0O1Q3dO2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ2XQ2mQ3dO2S4tf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ4tf0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ4mQ3fO7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3ig00aZS4uQ3eO4Q3aO7O8Q3kQ3npB2127pB2128pB2129pB012:pB012Np-0Q10Q1?f1Q3pO2Q2XQ3qQ3dO2pB1000pB112:pB112Nf0Q11Q15Q17O1p,3cntO2S4vp,3cntp,3CNTO3pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ2XQ4sQ3dO2eQ2kQ4OO6Q4LQ10Q1>Q10Q11Q14Q2RQ1:f0Q14Q4RQ2kO1Q15Q17O1O2O2O2Q1rO2i2T1zpB012TQ4LQ2IQ4MQ2IQ11Q14Q2RQ1:Q1>Q14Q4Rf0O1Q15Q17O1O2O2O2Q1rO2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1OQ10p,3cntQ14Q2mQ15Q17O1O2S4wO3S4xf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ4xf0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`g01X=S4yg01XdS4zQ10Q3iQ3]O3O4Q3aO7Q3kQ3npB2127pB2128pB2129pB012:Q10Q1OQ10f0Q14Q28f0Q15Q17O1O2Q15Q17O1O2O3pB112:f0p,3cntO1pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ4xg00h^S4{Q10p,3cntQ10Q11Q14Q2RQ1:Q1>f0O2O2Q1rO2pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q2aQ31Q34f6O4S4|Q31Q2|Q2aQ31Q34f^O4S4}Q31Q37Q38Q39Q3:Q3;Q1hQ1=p+01`O3S4~Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=f|O3S50Q3Cg03?AS51Q2NQ1=O2S52g01GCS53Q1OQ10Q1=Q12O3S54O1S55Q1OQ10Q2NQ14Q1:Q1=g02]`S56Q2NQ1=O2O2Q2PO2O3pB1000S57g03?bS58Q2NQ1=Q2nQ4hg03@IO2Q2XQ12Q1=O2eS59O3S5:Q1?Q3BQ2XQ2PQ1=O2O2S5;g03@oS5<g03AKS5=Q2NQ1=O2S5>eS5?Q5>Q51p,7stridegQ1=O2S5@Q55Q1OQ10p,7stridegQ14Q1:Q1=Q56p,7stridegQ1=O2S5AO2Q1oO2O3pB1000S5BQ58p,7stridegQ1=Q59O3S5CQ1?Q3@Q2XQ1oQ1=O2O2S5DQ5<Q5=p,7stridegQ1=O2S5EeS5FQ5EQ51Q1hQ1=O2S5GQ55Q1OQ10Q1hQ14Q1:Q1=Q56Q1hQ1=O2S5HO2Q1kO2O3pB1000S5IQ58Q1hQ1=Q59O3S5JQ1?Q3=Q2XQ1kQ1=O2O2S5KQ5<Q5=Q1hQ1=O2S5LeS5MQ5Lp,2SCQ3GQ1?Q3DQ3FQ11Q14Q14Q2tQ1=O2Q1:Q1>p,3cntO2S5NO2Q1rO2S5Of0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ5Of0Q3KQ3Lf:Q4[Q4ZfGf0f1O2pB012>S5PQ4ZQ4dpB112>S5QfHQ4iO1S5RQ4af=Q4[Q4ZfLf0f1O2pB012>S5SQ4ZQ4^pB112>S5TfMQ4iO1S5UQ4Xp-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g01[[S5VQ3Og01g=S5Wg01\gS5XQ10g01]PS5YQ10g01^9S5ZQ10g01^ZQ17O1O2S5[g01giS5\Q10g02kMQ10g01i;S5]Q10Q16Q1BO1g01i\S5^Q10Q5ZQ10Q15Q17O1O2Q17Q5ZQ10Q12O2O4S5_O3O2S5`Q5XQ10Q5YQ10Q5[g01_8S5aQ10g01_aS5bQ5bQ5bQ5bQ5bQ5bQ5bQ5bQ5bg01`@S5cO1O1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO2S5lO3Q5YQ10Q5[Q5aQ10Q5hO2S5mO3S5nO3O3O3Q5XQ10Q5\Q10Q5`Q5aQ10Q5eO2S5oO3Q5YQ10Q5[Q5\Q10Q5`Q5aQ10Q5dO2S5pO3O3O3O3Q5WQ5XQ10Q5YQ10Q5[Q5\Q10Q5lQ5XQ10Q5YQ10Q5[Q5aQ10Q5bQ5kO1S5qO2S5rO3Q5YQ10Q5[Q5aQ10Q5iO2O3O3O3O3Q5XQ10Q5\Q10Q5lQ5aQ10Q5fO2S5sO3Q5YQ10Q5[Q5\Q10Q5lQ5oO3O3O3O3g01\;S5tQ5XQ10Q5\Q10g01hRS5uQ10Q15Q16Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1LO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5vO1O2S5wQ5\Q10Q5XQ10Q5YQ10Q5[Q5aQ10Q5bQ5bQ5qO1S5xO1O2S5yO3S5zQ5XQ10Q5YQ10Q5]Q10Q16Q17O1Q5^Q10Q5[Q17Q5[O4O3S5{Q5aQ10Q5xO2S5|O3Q5XQ10Q5lQ5XQ10Q5YQ10Q5{Q5aQ10Q5jO2S5}O3Q5nO3O3O3O3Q5rO3O3Q5XQ10Q5\Q10Q5wQ5\Q10Q5XQ10Q5yQ5XQ10Q5YQ10Q5]Q10Q16Q17O1Q5_O3S5~Q5|O3Q5XQ10Q5YQ10Q5~Q5}O3Q5XQ10Q5mQ5pO3S60O3O3O3Q5rO3O3Q5XQ10Q5\Q10Q5`Q5XQ10Q5zQ5XQ10Q5lQ5nO3O3O3Q5XQ10Q5\Q10Q5`Q5XQ10Q5YQ10Q5[Q5|O3Q5YQ10Q5[Q5}O3O3O3Q5XQ10Q5\Q10Q5`Q5XQ10Q5yQ60O3O3Q5XQ10Q5\Q10Q5rQ5rO3Q5XQ10Q5\Q10Q5uQ10Q1=O2S61Q5aQ10Q5bQ5cO1O2O3Q5\Q10Q5uQ10Q15Q16Q16Q16Q16Q5vO1O1O1O1O1O2Q5aQ10Q5cO2S62O3O3O3O3O3O3O3O3g01`_S63O2O2O2Q3NQ3OO1O3Q3PQ3OO1g01aKS64Q10Q64Q10Q64Q10Q3QQ10f8O2f4g00h@S65Q10O1O4f2Q64Q10Q64Q10Q65Q10O1f9Q3QQ10f=O2O4f6Q65Q10O1O4O4f1Q64Q10Q64Q10Q64Q10Q65Q10O1f=Q3QQ10f<O2O4f5Q65Q10O1O4f3Q64Q10Q3QQ10f:O2f7Q3QQ10f;O2O4O4O4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3TQ3UQ10O1Q3VQ3WQ3WQ3Xg01j=S66Q3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3\Q10Q1=O2S67Q4yQ3gO4Q3aO7O6S68Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q4yQ4zQ10g01W7S69Q10Q67Q3_Q10Q16Q1AQ2YO1O1O2O3Q3_Q10Q16Q1AQ16Q17O1O1S6:O1S6;O2S6<O3O4Q3aO7O8Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3TQ3UQ10O1Q3VQ3WQ3WQ3XQ68Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3_Q10Q16Q17O1O2S6=Q4yQ4zQ10Q69Q10Q67Q3_Q10Q1AQ2ZO1S6>O2O3Q3_Q10Q1AQ6:O1O2S6?O3O4Q3aO7O8Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ4lQ3UQ10O1Q3VQ3WQ3WQ3Xf?O6Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3_Q10Q1CO2Q4ug00bAS6@Q10Q3\Q10Q3vO2S6Ag00bdS6BQ3cO1O3S6CO4Q3aO7O7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q4zQ10Q3`Q4zQ10Q67Q69Q10Q6=Q3_Q10Q1AQ17O1O2S6DO3O3O3S6EQ6=O3Q3^Q3_Q10Q2YO2S6FO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q6?Q4yQ3gO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67Q3^Q6=O4Q3aO7S6GQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q6<Q4yQ3gO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q69Q10Q69Q10Q67Q3_Q10Q18O2S6HO3Q3_Q10Q6:O2S6IO3S6JQ67O3Q3^Q69Q10Q3_Q10Q1BO2S6KQ3_Q10Q1;O2O3S6LO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q6=Q4yQ6LO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3]Q3^Q6IO4Q3aO7Q4lQ3UQ10O1Q3VQ3WQ3WQ3Xf@O6O7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q4zQ10Q6EQ67O3Q6JO3Q3^Q6FO4Q3aO7O8O8O8O8O8O8O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:i2U4__x2pB012Ui2V4__x3pB012Vi2W4__x4pB012Wi2X4__x5pB012Xi2Y4__x6pB012Yi2Z4__x7pB012Zi2[4__x8pB012[i2\4__x9pB012\i2]5__x10pB012]i2^5__x11pB012^i2_5__x12pB012_i2`5__x13pB012`pB012Ni2a4__p2pB012ap-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q54g01jaS6MpB1000S6NQ1OQ10f1Q14Q1:Q1=f=O2S6Of9O2O3pB1000Q6NQ1OQ10f3Q14Q6Of;O2O3pB1000Q1?f?Q2Xf<Q3wO2O2Q11Q14Q14f3Q14Q1=Q1:f4f5O2O2O2f4O2f8O2Q1OQ10f=Q12O3Q11Q1=f6O2S6PQ1OQ10f>Q12O3Q11Q14Q1:Q1:Q1=f:O2f;O2Q1=O2Q1:f=f>O2O2Q1OQ10f9Q1:f>f?O2O3Q1?Q11Q15Q17O1f=O2fGO2Q11Q14Q14Q14f:Q14Q1=Q1:f;f<O2O2O2Q1=O2Q1:Q6Of>O2O2f?O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112XpB112YpB112ZpB112[pB112\pB112]pB112^pB112_pB112`pB112NpB112af0Q4qQ3tQ5HQ5AQ3sQ1oQ1kQ2pp,2jnO1Q2oQ1rp,3cntp,3szcp,3idxp,7stridegQ1hfCfFf}p+01mp+021p+025p+02=p,4FITNp,3STRp,3CNTOIpB212;pB212OpB212Qi2b2zhpB212bpB212PpB212CpB212bi2c3H11pB012ci2d3H10pB012df1f0O2n2001000000121000000pB212>i2e2H9pB012ei2f2H8pB012ff1f0O2n2001000000121000000pB212>Q5Oei2g2H7pB212gi2h2H6pB212hi2i2H5pB212ii2j2H4pB212ji2k2H3pB212kpB212<pB212=pB212?pB212@pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ11Q14Q14Q1gQ1ZQ10Q2^Q1ZQ10Q1bQ2tO4O3Q1=O2Q5NO2Q1rO2eQ11Q14Q2RQ5NO2Q1rO2eQ4wf0O6pB212@Q11Q14Q2RQ1:Q1>Q14Q4sQ15Q17O1O2O2O2Q1rO2eQ2kQ4OO6Q2lfWO6Q4LQ10Q1>Q10Q11Q1=f0O2pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ11Q1=Q1>O2S6Qf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ6Qf0Q3KQ3LQ4jQ4aQ4kQ4Xp-0p-0Q10Q10Q10Q5VQ3OQ5WQ62Q5tQ5XQ10g01k>Q10Q62Q5XQ10Q5\Q10Q5oQ62O3Q62O3O3Q5XQ10Q5\Q10Q5oQ5pO3Q5XQ10Q5oQ5pO3O3O3Q63O2O2Q3NQ3OO1O3Q3PQ3OO1Q64Q10Q3QQ10f2O2S6Rf1Q3QQ10f3O2S6SO4S6TQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67Q3^Q6DO4Q3aO7S6UQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3bQ4lQ3UQ10O1Q3VQ3WQ3WQ3Xf5O6S6VO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3]Q3^Q6=O4Q3aO7S6WQ4lQ3UQ10O1Q3VQ3WQ3WQ3Xf6O6S6XO7S6YQ2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67Q3^Q69Q10Q67Q3`O3S6ZO4Q3aO7O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012NpB012ap-0p-0Q10Q10Q10Q11Q1=f2O2S6[Q1?Q11Q15Q17O1f1O2S6\f4O2Q1?Q11Q15Q17O1f3O2S6]f6O2Q11Q1=Q1:Q1=f3O2S6^O2pB1000pB1000pB1000pB112:pB112UpB112VpB112NpB112af0Q4qQ1Np,7stridegp,3cntp,3szcp+01gp+02Cp,3CNTO8pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ2lfWO6Q4LQ10Q1>Q10Q1OQ10Q1jf0Q1=O2Q12O3pB012TS6_Q4LQ10Q1:p,3szcQ1=O2Q6_g01YGp,3szcQ1=O2Q1>g02_`S6`Q1=p,3szcO2O6Q2lfWO6Q4LQ10Q1>Q10Q2XQ28Q28f0Q19O2p+01lO2Q3uQ3vQ3IO2S6aO2pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3CQ4UQ3vQ3IO2Q4WQ11Q12Q3IO2Q2XQ12Q6aO2pB1000S6bpB1000Q4ZQ4[Q4\Q3vQ3If1O3pB0000pB012MQ4ZQ4[Q11Q12Q6aO2pB1000pB112Mp,2SCQ3GQ1?Q3DQ3FQ2XQ28Q28Q1>Q19O2S6cp+02>O2Q6aO2f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ2XQ28Q6cp+02CO2Q6aO2f0Q3KQ3Lf;Q4iO1Q6bQ4kQ4afCQ4iO1S6dQ4Xp-0p-0Q10Q10Q10Q10Q5VQ3OQ5tQ5XQ10Q5\Q10Q61Q5oO3S6eQ5XQ10Q5pQ62O3S6fO3Q63O2Q3NQ3OO1O3Q3PQ3OO1Q64Q10Q64Q10Q3QQ10f4O2S6gf2Q65Q10O1O4f1Q6SO4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67Q3^Q6HO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ6XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q3^Q3\Q10Q1MO2S6hO4Q3aO7O7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q6=O4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3]Q3^Q6DO4Q3aO7Q4lQ3UQ10O1Q3VQ3WQ3WQ3Xf7O6S6iO7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3hQ10Q3hQ10Q6ZQ3\Q10Q19O2S6jO3Q6=O3Q4uQ6@Q10Q6AQ6BQ1DO1O3O4Q3aO7O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012NpB012ap-0p-0Q10Q10Q10Q10Q11Q1=f3O2S6kQ1?f5Q11f1Q1MO2O2Q11Q12f3O2Q1?Q11Q15Q17O1f5O2S6lf8O2Q2XQ28Q28Q1:Q1=f4O2S6mQ19O2f5O2Q6aO2pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112NpB112af0Q4qQ1@p,7stridegp,3cntp+02Jp,3szcp+01jp+02Fp+02Hp,3CNTO:pB212;i2l7__sat24pB212lpB212OpB212BpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212li2m7__sat25pB212mpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ2lfWO6p+01iQ4LQ10Q1>Q10Q11Q14p+01lQ19O2f0O2pB012Tp+01hQ2lfWO6Q4LQ10Q1>Q10Q1wQ1xQ1OQ1WQ1xO1Q1YQ1wQ1xQ1}Q1~f1Q20p,3stFO1O6Q21O3S6nQ2UQ23Q11Q27Q28Q14Q2RQ1:f4Q12O2O2S6oQ19O2O2Q11Q28Q14Q6of4O2Q19O2Q24O2O2pB1000pB1000pB1120pB1121pB012TQ1wQ1xQ6nQ2Ug04;Bp,4CE__Q2Gp,2scp,3cntQ2mp,2mmp,1pf3f2f1O:Q23Q1?Q1OQ1Uf3p,1pO3S6pQ1OQ1xf2Q40O3O2Q1?Q53Q6pO1Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f3Q20Q2GO1O6Q1TQ1xf2O2O3O2O2Q23Q1?Q1OQ1Uf4p,1pO3S6qQ1OQ1xf3Q40O3O2Q1?Q53Q6qO1Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f4Q20Q2GO1O6Q1TQ1xf3O2O3O2Q23Q11Q14Q1gQ1ZQ10f5O3S6rQ26O2Q28Q14Q2RQ1:Q1>Q12O2S6sO2S6tQ19O2S6uO2Q11Q28Q14Q6tQ1>O2Q19O2S6vQ6rO2O2f0Q1?Q1OQ1Uf5p,1pO3S6wQ1OQ1xf4Q40O3O2Q1?Q1OQ1Uf6p,1pO3S6xQ1OQ1xf5Q40O3Q23Q11Q14Q1gQ1ZQ10f7O3S6yQ26O2Q6uO2Q11Q6vQ6yO2O2S6zf0Q1OQ1Uf8p,1pO3S6{Q4LQ1Up,1pQ1UQ1OQ1WQ1xO1Q1YQ1wQ1xQ1}Q1~f0Q20p,3stFO1O6Q1TQ1xf9O2S6|O3Q1OQ1ZQ1aQ1ZQ10f1O3Q2LO3Q1OQ1xf;Q40O3Q23Q11Q27Q6uO2Q11Q6vQ24O2O2pB1000i2n2HfpB112ni2o3Hb'pB112opB0121Q1OQ1WQ1xO1Q1YQ1wQ1xQ1}Q1~p,1pQ20p,3stFO1O6Q1TQ1xf8O2S6}O3Q1OQ1ZQ2LQ2LO3S6~Q1OQ1xf:Q40O3g02SdS70Q11Q2VQ6uO2S71Q11Q6vQ2NO2Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q6~Q1OQ10Q2}Q2LO1S72Q72O3S73Q32Q1ZQ10Q1OQ1ZO1Q2}Q1OQ10O1Q33Q2LQ72Q2nQ10Q72O2S74Q2LQ72Q74O<f5O4Q73Q2|Q2aQ31Q34fCO4Q31Q2|Q2aQ31Q34fkO4Q31Q36Q2LO1Q11Q12Q72O2Q37Q38Q39Q3:Q3;Q1hQ1=p+01nO3Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=p+01KO3Q3Cp,2SCQ3GQ1?Q3DQ3FQ11Q14p,1XQ26O2Q28Q14Q14p,1XQ1=O2S75Q6sO2S76Q19O2S77O2S78f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ78f0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q10Q3NQ3OO1Q3PQ3OO1Q64Q10Q6Rf1Q65Q10O1O4S79Q3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q3`Q3\Q10Q26O2O3S7:Q3^Q3hQ10Q4zQ10Q4zQ10Q3`Q67O3S7;Q69Q10Q69Q10Q67Q6=O3S7<Q3gO3O3S7=Q6jO3S7>O4Q3aO7Q3kQ3npB2127pB2128pB2129pB012:pB012UQ10Q10Q11Q14f0Q26O2S7?Q28Q14Q14f0Q1=O2S7@Q1:Q1:Q1=f1O2S7AQ12O2O2S7BQ19O2S7CO2pB112:pB112Uf0p,3szcp,1XO2S7DpB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212Ri2p5cstr1pB212ppB212DpB212EpB212FpB212Si2q3Hf0pB212qpB212GpB212HpB212IpB212JQ11Q14Q1gQ1ZQ10Q2^Q1ZQ10Q1bp,1XO4S7EO3S7FQ26O2Q28Q14Q14Q7FQ1=O2S7GQ6sO2S7HQ19O2S7IO2eQ71eO3i2r2_HpB012rpB012npB012of9f0f7f6O8pB012@f1f0O2n2001000010121000000pB012@f0O1Q1?Q53Q6wO1Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f5Q20Q2GO1O6Q1TQ1xf4O2O3O2Q1?Q53Q6xO1Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f6Q20Q2GO1O6Q1TQ1xf5O2O3Q6zf0Q53Q6{O1Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f9Q20Q2GO1O6Q6}O3Q4{Q1}Q20Q2GO1Q1}Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f;f0O6Q1TQ1xf:O2O3pB012Lf0Q20p,3st3O1fDO6Q1OQ1WQ1xO1Q1YQ1UQ1xQ1}Q1~f:Q20p,3st3O1O6Q6|O3p+01Jf;f:f0f8O4Q23Q11Q14Q1gQ1ZQ10f;O3S7JQ26O2S7KQ29O2Q11Q2:Q7JO2O2Q23Q11Q14Q1gQ1ZQ10f<O3S7LQ26O2Q29O2Q11Q2:Q7LO2Q23Q11Q14Q1gQ1ZQ10f=O3S7MQ26O2S7NQ77O2Q11Q28Q14Q76Q1>O2Q19O2S7OQ7MO2O2f0Q11Q7NQ29O2Q70Q11Q14Q1gQ1ZQ10f>O3S7PQ26O2Q77O2S7QQ11Q7OQ7PO2S7RQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q1OQ1ZQ1aQ1ZQ10fBO3S7SQ1bO3Q1OQ10Q2}Q7SO1S7TQ2}Q1bO1S7UO3S7VQ32Q1ZQ10Q1OQ1ZO1Q2}Q1OQ10O1Q33Q7SQ7TQ2nQ10Q7TO2Q1bQ7UQ2nQ10Q7UO2S7WO<f?O4S7XQ7VQ2|Q2aQ31Q34fEO4S7YQ31Q2|Q2aQ31Q34fmO4S7ZQ31Q36Q1aQ1ZQ10fEO3S7[O1S7\Q11Q12Q2}Q7[O1O2S7]Q37Q38Q39Q3:Q36Q1bO1S7^Q11Q12Q7UO2S7_Q3;Q1hQ1=p+021O3S7`Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=p+01NO3S7aQ3Cp,2SCQ3GQ1?Q3DQ3FQ11Q14Q1gQ1ZQ10fRO3Q26O2Q77O2f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ11Q14Q1gQ1ZQ10fWO3Q26O2Q77O2f0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q10Q10Q3NQ3OO1Q3PQ3OO1Q6TQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q7:Q3^Q3hQ10Q6=Q6jO3O4Q3aO7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q7:Q3^Q3hQ10Q4zQ10Q4zQ10Q6=Q67O3Q69Q10Q69Q10Q67Q6DO3Q3gO3O3Q6jO3O4Q3aO7O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VQ10Q10Q10Q11Q7?Q28f1Q19O2O2Q11Q14f1Q26O2Q28Q14Q14f2Q1=O2Q1:Q6^Q12O2O2Q19O2O2pB1000pB112:pB112UpB112Vf0p,3szcp,1XQ1gQ1ZQ10f]O3fOO4pB212;pB212OpB212PpB012kpB012<f1f0O2n2001000000121000000pB212>pB012=pB012?f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212Ri2s5cstr2pB212spB212ppB212DpB212EpB212FpB212SpB212qpB212GpB212HpB212IpB212JO3pB012@f0O1Q11Q2:Q7MO2g04=1Q7QQ7Rg04=KQ15Q17O1p,3cntQ1>Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ7XQ7VQ7YQ31Q7ZQ31Q7\Q7]Q37Q38Q39Q3:Q7^Q7_Q7`Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ7aQ3Cp,2SCQ3GQ1?Q3DQ3FQ11Q12Q1>O2S7bf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ7bf0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q10Q10Q10Q5VQ3OQ5WQ62Q5tQ5XQ10Q5\Q10Q61Q62O3S7cQ5XQ10Q5sQ5oO3O3Q63O2O2Q3NQ3OO1O3Q3PQ3OO1Q64Q10Q64Q10Q65Q10O1f2Q6gO4S7df1Q6SO4S7eQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6UQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q6FQ6jO3Q3^Q6ZO4Q3aO7S7fQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q6FO4Q3aO7S7gQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6YQ2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q6ZO4Q3aO7O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012Np-0Q10Q10Q10Q10Q6[Q11Q14f4Q19O2Q7AO2S7hQ11Q12f5O2S7iQ1?Q11Q15Q17O1f4O2S7jf7O2S7kQ11Q12Q6mO2pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112Nf0Q4qp+02Yp,7stridegp,3cntp,3szcp+029p+02Vp+02Wp,3CNTO9pB212;pB212OpB212PpB012kpB012<f1f0O2n2001000000121000000pB212>pB012=pB012?f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212spB212ppB212DpB212EpB212FpB212SpB212qpB212GpB212HpB212IpB212JQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ7XQ7VQ7YQ31Q7ZQ31Q7\Q7]Q37Q38Q39Q3:Q7^Q7_Q7`Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ7aQ3Cp,2SCQ3GQ1?Q3DQ3FQ4vf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ4vf0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ4nQ2JQ3WO1Q3bO8Q3kQ3npB2127pB2128pB2129pB012:pB012Np-0Q10Q4pQ6\pB1000pB112:pB112NQ4rpB212;pB212OpB212PpB012kpB012<f1f0O2n2001000000121000000pB212>pB012=pB012?f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212spB212ppB212DpB212EpB212FpB212SpB212qpB212GpB212HpB212IpB212JO5Q11Q1:Q1>Q15Q17O1O2Q5NO2Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q1OQ1ZQ1aQ1ZQ10fCO3S7lQ1bO3Q1OQ10Q2}Q7lO1S7mQ7UO3S7nQ32Q1ZQ10Q1OQ1ZO1Q2}Q1OQ10O1Q33Q7lQ7mQ2nQ10Q7mO2Q1bQ7UQ7WO<f@O4Q7nQ2|Q2aQ31Q34fFO4Q31Q2|Q2aQ31Q34fnO4Q31Q36Q1aQ1ZQ10fFO3S7oO1Q11Q12Q2}Q7oO1O2Q37Q38Q39Q3:Q7^Q7_Q3;Q1hQ1=p+022O3Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=p+01OO3Q3Cp,2SCQ3GQ1?Q3DQ3FQ11Q7OQ1gQ1ZQ10fSO3O2f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ11Q7OQ1gQ1ZQ10fXO3O2f0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q10Q10Q10Q10Q10Q10Q5VQ3OQ5tQ5XQ10Q5mQ5XQ10Q5aQ10Q5gO2S7pQ5XQ10Q5oQ5XQ10Q5YQ10Q5[Q5pO3Q62O3O3O3O3Q63O2Q3NQ3OO1O3Q3PQ3OO1Q64Q10Q64Q10Q6gf2Q3QQ10f6O2O4f1Q64Q10Q3QQ10f5O2S7qf3Q3QQ10f7O2O4O4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q69Q10Q7<Q3]O3Q3^Q69Q10Q7<Q6HO3S7rO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3hQ10Q4zQ10Q3`Q6IO3Q6jO3Q3^Q6DO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67Q3^Q6IO4Q3aO7S7sQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q7rQ67O3Q3^Q69Q10Q6FQ6KO3S7tO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q6IQ4yQ7tO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3]Q3^Q6HO4Q3aO7S7uQ4lQ3UQ10O1Q3VQ3WQ3WQ3Xf9O6O7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3hQ10Q4zQ10Q7=Q7<O3Q6jO3Q3^Q6DO4Q3aO7O8O8O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012XpB012YpB012ZpB012Np-0Q10Q10Q10Q10Q10Q10Q10Q11Q1:Q7AQ15Q17O1O2Q1:Q7Af3O2O2Q11Q28Q14f1f5O2Q19O2f3O2Q6PQ11Q14Q1:Q6mf6O2Q1=O2Q1:f8f9O2O2Q1OQ10f8Q1:f9f:O2O3Q1?Q11Q15Q17O1f8O2f<O2Q11Q28Q14Q14Q14f6Q1=O2Q1:Q1:Q1=f7O2S7vQ12O2O2Q7vO2Q19O2f8O2pB1000pB1000pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112XpB112YpB112ZpB112Nf0Q4qQ2pp,2jnO1Q2op,7stridegp,3cntQ1gQ1ZQ10f^O3p,3szcp,1XfOfPp+02:p,4FITNp,3STRp,3CNTO>pB212;pB212OpB212PpB012kpB012<f1f0O2n2001000010121000000pB212>pB012=pB012?f1f0O2n2001000010121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212spB212ppB212DpB212EpB212FpB212SpB212qpB212GpB212HpB212IpB212Ji2t4MM__pB212tO3pB012@f0O1n200100001021100011000pB2124Q23Q11Q7KQ7IO2Q11Q28Q14Q7HQ1>O2Q19O2Q7JO2O2eQ23Q11Q7KQ6uO2Q11Q6vQ7JO2O2ei2u3Hb3pB212upB012ui2v2NEpB012vf1f0O2n2001000010121000000pB012@f0O1n200100001021100011000pB2124pB012npB012opB0120pB0121Q2lfWO6Q4LQ10Q1>Q10Q1Og02T>S7wg02UYS7xQ2]p,3stFQ2LO2S7yQ28Q14Q2RQ1:f0Q12O2O2S7zQ19O2O2g02XPS7{Q12O1O3pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1OQ10Q14p,1XQ2[O2S7|Q77O3S7}f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ7}f0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q10Q3NQ3OO1Q3PQ3OO1Q79Q3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q3`Q3\Q10Q2[O2O3S7~Q4yQ7>O4Q3aO7Q3kQ3npB2127pB2128pB2129pB012:pB012UQ10Q10Q1OQ10Q14f0Q2[O2S80Q7CO3pB112:pB112UQ7DpB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ7}Q4{Q10Q7|Q10Q1OQ7wQ7xQ2]p,3stFQ1bO2S81f0O2Q7{Q12O1O3pB012TQ4LQ7wQ7xQ2]Q2GQ1bO2S82Q7|O2Q7wQ1OQ7wf0Q7{Q12O1O3i2w1cpB012wQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ4|Q31Q4}Q31Q37Q38Q39Q3:Q4~Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ50Q3Cp,2SCQ3GQ1?Q3DQ3FQ1OQ10Q14Q7|Q1:Q12Q1>O2O2S83Q7|O3S84f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ84f0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q10Q3NQ3OO1Q3PQ3OO1Q79Q3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q7~Q69Q10Q3gQ7<O3O3Q4yQ7~O4Q3aO7Q3kQ3npB2127pB2128pB2129pB012:pB012UQ10Q10Q1OQ10Q14Q80Q1:Q12Q7AO2O2Q80O3pB112:pB112UQ7DpB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ84Q4{Q10Q83Q10Q1OQ7wQ7xQ82f0O2Q7{Q12O1O3pB012Tg04>9Q12Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q2aQ31Q34f7O4Q31Q2|Q2aQ31Q34f_O4Q31Q37Q38Q39Q3:Q3;Q1hQ1=p+01aO3Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=f}O3S85Q3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q4QQ11Q12p,3cntO2O2S86f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ86f0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ4nQ2JQ3WO1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ4oQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q3`O4Q3aO7S87O7O8Q3kQ3npB2127pB2128pB2129pB012:pB012Np-0Q10Q4pQ1?Q4QQ13O2pB1000pB112:pB112NQ4rpB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JO2Q7|f0O6pB212@Q7xQ81Q7|O2g04@>Q7|Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ4|Q31Q4}Q31Q37Q38Q39Q3:Q4~Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ50Q3Cp,2SCQ3GQ1?Q3DQ3FQ53Q1?Q11p,1XQ7|O2S88Q2XQ7|Q7|O2O2O1S89f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ89f0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q66Q3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ4mQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q7~Q4uQ7~O4Q3aO7O7O6Q3kQ3npB2127pB2128pB2129pB012:pB012Np-0Q10Q1?f1Q2XQ80Q80O2O2Q6MpB1000pB112:pB112Nf0Q88p,1XO2pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JO2O6Q77f0O6pB212@Q1OQ7wQ7xQ2]p,3stFQ1aQ1ZQ10Q7EO3O2Q7IO2Q7{Q12O1O3eQ1OQ7wQ7xQ7yQ6uO2Q7{Q12O1O3eQ2lfWO6Q4LQ10Q1>Q10Q10Q11Q12f0O2S8:Q11Q14Q14Q7Ap+01nO2Q19O2f2O2Q2XQ56Q14Q1:f3Q12O2Q1:Q1=f2O2S8;O2Q1=O2Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q3cO1O1O1O1O1O1O1O1O1O1O1O1S8<O2pB1000pB1000i2x3offpB112xpB012TQ10Q8:Q11Q14Q14Q7Ap+01mO2Q19O2Q1>O2Q4LQ10Q12Q10Q2XQ56Q14f0Q6^O2Q1=O2Q8<O2pB012TQ4LQ10Q8;Q10Q2XQ56f0Q1=O2Q8<O2pB012TS8=Q4LQ10Q1:f2Q1=O2S8>Q8=Q4LQ10f2Q10Q2Xf0Q8<O2pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ2|Q2aQ31Q34f8O4S8?Q31Q2|Q2aQ31Q34f`O4S8@Q31Q37Q38Q39Q3:Q3;Q1hQ1=p+01bO3S8AQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ3;Q2NQ1=f~O3S8BQ3Cp,2SCQ3GQ1?Q3DQ3FQ2XfCQ8<O2f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ2XfHQ8<O2f0Q3KQ3LQ4jQ4aQ4kQ4Xp-0p-0Q10Q10Q10Q10Q10Q5VQ3OQ5tQ5XQ10Q7pQ5XQ10Q6eQ5XQ10Q5pQ7cO3O3O3Q63O2Q3NQ3OO1O3Q3PQ3OO1Q64Q10Q7df1Q64Q10Q65Q10O1f3Q7qO4O4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q4zQ10Q4zQ10Q6ZQ6KO3Q6jO3Q3^Q69Q10Q67Q6FO3O4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6UQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ6iQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q6FQ3^Q6hO4Q3aO7O7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q6KO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ6WQ4lQ3UQ10O1Q3VQ3WQ3WQ3Xf8O6O7Q2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q4uQ3\Q10Q8<O2O4Q3aO7O8O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012XpB012NpB012ap-0p-0Q10Q10Q10Q10Q10Q11Q14Q14Q1:Q1=f0O2f4O2Q19O2Q6^O2Q6kQ1?f7Q11f5Q1MO2O2Q11Q12f7O2Q1?Q6lf:O2Q2Xf5Q8<O2pB1000pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112XpB112NpB112af0Q4qQ1@p+02Jp,3szcp,7stridegp,3cntfNfLp+01jp+02Fp+02Hp,3CNTO<pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ56Q8>Q1=O2g02^=f2Q1=Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ8?Q31Q8@Q31Q37Q38Q39Q3:Q8AQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ8BQ3Cp,2SCQ3GQ1?Q3DQ3Fg02^]Q1=Q12O2S8Cf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8Cf0Q3KQ3LQ4jQ4aQ4kQ4XQ3NQ3OO1Q3PQ3OO1Q65Q10O1Q3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q67g02_9Q3gO4Q3aO7Q3kQ3npB2127pB2128pB2129Q8Cf0pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JO3O6Q8;Q6`Q1=f2O2O6Q14Q12Q8;O2g02`BQ8;O1O6Q6sg02`cQ1>O1O6i2y2OFpB012yi2z2O0pB012zpB012xQ2lfWO6Q4LQ10Q1>Q10Q1OQ1WQ4EO1S8DQ1YQ1wQ4EQ4FQ1_Q1UQ1zQ1|Q4EO4S8EQ2^Q1ZQ10Q2LQ7zO4Q4Gp,3stFO1O6Q1TQ4EQ2^Q1UQ10p,2mmQ12O4O2S8FO3pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1OQ10Q75Q14Q75Q1:Q1:Q1=g03PjS8GQ10g03HBp,2scO1Q15Q17O1Q8GQ10f0Q3vQ8GQ10f0Q15Q1AQ17O1O1Q8GQ10f0Q19Q8GQ10f0Q15Q6:O1Q8GQ10f0Q15Q2YO1Q8GQ10f0Q15Q1BO1Q8GQ10f0Q15Q1;O1Q8GQ10f0Q26Q8GQ10f0Q15Q6;O1Q8GQ10f0Q2[Q8GQ10f0Q15Q1CO1Q8GQ10f0Q15Q16Q25O1S8HO1Q8GQ10f0Q15Q16Q6;O1S8IO1Q8GQ10f0Q15Q6>O1Q8GQ10f0Q3IQ8GQ10f0Q15Q16Q8HO1S8JO1Q8GQ10f0Q15Q16Q1AQ6;O1O1S8KO1Q8GQ10f0Q15Q16Q6>O1O1Q8GQ10f0Q15Q1EO1S8LQ8GQ10f0Q15Q16Q8JO1O1Q8GQ10f0Q15Q16Q8KO1O1Q8GQ10f0Q15Q16Q1AQ6>O1O1S8MO1Q8GQ10f0Q15Q1FO1Q8GQ10f0Q15Q16Q1AQ8JO1O1S8NO1Q8GQ10f0Q15Q16Q1AQ8KO1O1S8OO1Q8GQ10f0Q15Q16Q8MO1S8PO1Q8GQ10f0Q15Q1GO1Q8GQ10f0Q15Q16Q8NO1S8QO1Q8GQ10f0Q15Q16Q8OO1O1Q8GQ10f0Q15Q1AQ8PO1S8RO1Q8GQ10f0Q15Q1HO1Q8GQ10f0Q15Q16Q8QO1S8SO1Q8GQ10f0Q15Q16Q1AQ8OO1O1S8TO1Q8GQ10f0Q15Q16Q8RO1S8UO1Q8GQ10f0Q15Q1IO1Q8GQ10f0Q15Q1AQ8SO1O1Q8GQ10f0Q15Q16Q8TO1O1Q8GQ10f0Q15Q1AQ8UO1O1Q8GQ10f0Q15Q1JO1Q8GQ10f0Q15Q16Q16Q1AQ8QO1O1O1S8VO1Q8GQ10f0Q15Q16Q1AQ8TO1O1S8WO1Q8GQ10f0Q15Q16Q16Q1AQ8RO1O1O1S8XO1Q8GQ10f0Q15Q1KO1Q8GQ10f0Q15Q16Q8VO1O1Q8GQ10f0Q15Q16Q8WO1O1Q8GQ10f0Q15Q16Q8XO1O1Q8GQ10f0Q1MQ8GQ10f0Q12Q12i2{1nn0112{0002001012Kn0112{0002001012Kn0112{0002001012Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112Kn0112{0002001112KS8YO2Q12O2O2O3S8Zf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8Zf0Q3KQ3LQ4jQ4aQ4kQ4XQ10Q10Q3NQ3OO1Q3PQ3OO1Q79Q3SQ10O1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q7;Q4yQ7=O4Q3aO7Q3kQ3npB2127pB2128pB2129pB012:pB012UQ10Q10Q1OQ10Q7@Q7BO3pB112:pB112Uf0Q8Yp,1XO2pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000010121000000pB212>pB012?pB012@f1f0O2n2001000010121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ1OQ10Q7GQ76O3eQ1OQ10Q2RQ76O3S8[eQ8[Q4{Q10Q2RQ10Q1OQ8DQ1YQ1wQ4EQ4FQ8EQ2^Q1ZQ10Q2Lf0O4Q4Gp,3stFO1O6Q8FO3pB012Tg04BDp,4CE__Q2Gp,2scp,3cntQ2mQ12p,2mmp,1pp,2SCp,3CNTfvQ4{Q2IQ2kQ2IQ2XQ12Q2jf0O1O2pB012KQ4LQ10Q1>Q10Q2XQ12f0O2pB012TQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ4|Q31Q4}Q31Q37Q38Q39Q3:Q4~Q3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ50Q3Cp,2SCQ3GQ1?Q3DQ3FQ2XQ12Q1>O2S8\f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8\f0Q3KQ3LQ4jQ4aQ4kQ4Xp-0Q10Q10Q10Q10Q5VQ3OQ5tQ5XQ10Q5oQ6fO3Q63O2Q3NQ3OO1O3Q3PQ3OO1Q7eQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6UQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ7fQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ7gQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6YQ2JQ3WO1Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ4uQ6ZO4Q3aO7O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012Np-0Q10Q10Q10Q10Q6[Q7hQ7iQ7kQ2XQ12Q6mO2pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112Nf0Q4qp+02Hp,7stridegp,3cntp,3szcp+01hp+02Ep+02Fp,3CNTO9pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ2lfXO6Q4MQ4OO6O<Q76f0O6pB212@Q1OQ8DQ1YQ1wQ4EQ4FQ8EQ2^Q1ZQ10Q2LQ7HO4Q4Gp,3stFO1O6Q8FO3eQ1OQ8DQ1YQ1wQ4EQ4FQ8EQ2^Q1ZQ10Q2LQ6tO4Q4Gp,3stFO1O6Q8FO3eQ2lfWO6g01ERQ2HQ2FQ3{p,2mmO2S8]pB1000Q8]Q2HpB1000g04Cnp,4CE__Q2Gp,2scp,3cntQ2mp,2mmp,1pp,2mmO8fyO4Q4LQ2IQ4MQ2IQ1?Q11Q12g01OFS8^f0O1O2Q2XQ8^f0O1Q3wO2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4`Q4bQ4cQ4eQ4VQ4YQ4]Q4_Q3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q11Q12Q28Q3sQ15Q17O1O2S8_O2Q2XQ8_Q3wO2O2S8`f0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8`f0Q3KQ3LQ4jQ4XQ4kQ4aQ10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3bQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q4uQ6CO4Q3aO7O7Q2JQ3WO1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3jQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3iQ4uQ6CO4Q3aO7O7O8Q3kQ3npB2127pB2128pB2129pB012:Q10Q1?Q3oQ2Xf0Q3wO2O2Q1?Q3rQ2XQ3qQ3wO2O2pB1000pB112:f0Q3sfoO2pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ1?Q11Q12Q8^Q4MO1S8aO2Q2XQ8aQ3wO2O2eQ2kQ4OO6Q4LQ2IQ4MQ2IQ1?Q11Q12g02e:S8bf0O1O2Q2XQ8bf0O1Q3wO2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4`Q4bQ4cQ4eQ4VQ4YQ4]Q4_Q3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q11Q12Q28Q3sQ3sO2S8cO2Q2XQ8cQ3wO2O2S8df0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8df0Q3KQ3LQ4jQ4XQ4kQ4aQ10Q3NQ3OO1Q3PQ3OO1Q3RQ3SQ10O1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q3hQ10Q3`Q3`O3S8eO4Q3aO7Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q8eQ4uQ6CO4Q3aO7O7Q3kQ3npB2127pB2128pB2129pB012:Q10Q1?Q11Q12Q28f0f0O2S8fO2Q2XQ8fQ3wO2O2pB112:f0Q3sO1pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ1?Q11Q12Q8bQ4MO1S8gO2Q2XQ8gQ3wO2O2eQ2kQ4OO6Q4LQ2IQ4MQ2IQ1?Q11Q12g02fSS8hf0O1O2Q2XQ8hf0O1Q3vO2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q11Q12Q15Q17O1O2Q2XQ15Q17O1Q3vO2O2S8if0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8if0Q3KQ3LQ4jQ4aQ4kQ4XQ3NQ3OO1Q3PQ3OO1Q65Q10O1Q3SQ10O1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ3^Q3]O4Q3aO7Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3]Q4uQ6AO4Q3aO7O7Q3kQ3npB2127pB2128pB2129Q8if0pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ1?Q11Q12Q8hQ4MO1S8jO2Q2XQ8jQ3vO2O2eQ2kQ4OO6Q4LQ2IQ4MQ2IQ1?Q11Q12g00o>S8kf0O1O2Q2XQ8kf0O1Q3uQ3vQ15Q16Q8IO1S8lO1S8mO2S8nO2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ4UQ3vQ8mO2Q4WQ11Q12Q8mO2Q2XQ12Q8nO2S8opB1000S8ppB1000Q4ZQ4[Q4\Q3vQ8mf1O3pB0000pB012MQ4ZQ4[Q11Q12Q8nO2pB1000pB112MQ3?Q3AQ85Q3Cp,2SCQ3GQ1?Q3DQ3FQ1?Q4QQ8oO2S8qf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8qf0Q3KQ3LQ4jQ8pQ4kQ4aQ6dQ4XQ3NQ3OO1Q3PQ3OO1Q65Q10O1Q3SQ10O1Q3YQ3UQ10O1Q3VQ3WQ3WQ3XQ4oQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3gQ4uQ6@Q10Q6AQ6BQ8lO1O3O4Q3aO7O7Q3kQ3npB2127pB2128pB2129Q8qf0pB212;pB212lpB212OpB212PpB012<pB012=f1f0O2n2001000000121000000pB212>pB012?pB012@f1f0O2n2001000000121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212lpB212mpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ1?Q11Q12Q8kQ4MO1S8rO2Q2XQ8rQ8nO2O2eQ2kQ4OO6Q4LQ2IQ4MQ2IQ23Q1?Q11Q12g010XS8sf0O1O2Q2XQ8sf0O1Q3EO2O2Q1?Q1OQ10Q8sf0O1Q8LO3Q1?Q1OQ10Q4Rf0O1Q12O3Q2XQ12Q8kf0O1O2O2O2O2pB012KQ2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ35Q31Q4SQ31Q37Q38Q39Q3:Q4TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ4fQ3Cp,2SCQ3GQ1?Q3DQ3FQ23Q3GQ1?Q1OQ10p,2scQ8LO3Q1?Q1OQ10Q4sQ12O3Q2XQ12Q8rO2O2S8tO2S8uO2S8vf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ8vf0Q3KQ3LQ4jQ4aQ4kQ4Xp-0p-0Q10Q10Q10Q3NQ3OO1Q3PQ3OO1Q64Q10Q64Q10Q6Rf3Q65Q10O1O4f1Q64Q10Q6Sf3Q65Q10O1O4O4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3`Q4uQ3\Q10Q3EO2S8wO4Q3aO7S8xQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ87Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ7sQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ7uQ6VO7Q2JQ3WO1g02goS8yQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ87Q8xO7Q6XO7O8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012NpB012ap-0p-0Q10Q10Q10Q2Xf0Q3EO2Q13Q11Q1=f4O2Q1?Q7jf6O2Q23Q1?Q11Q12f4O2Q2Xf4Q3EO2O2f8O2pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112NpB112af0Q8uQ4qp,7stridegp,3cntp,2scf8f9p+01gp,3CNTO9pB212;pB212OpB212PpB012<pB012=f1f0O2n2001000010121000000pB212>pB012?pB012@f1f0O2n2001000010121000000pB212>pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212JQ23Q1?Q11Q12Q8sQ4MO1S8zO2Q2XQ8zQ3EO2O2Q1?Q1OQ10Q8zQ8LO3Q8tO2O2eQ2kQ4OO6Q4LQ10Q1>Q10g02hSQ2kO1S8{Q10Q1?Q11Q14Q2RQ1:f2Q12O2O2S8|f0O2Q2Xf0Q28Q14Q8|f2O2Q19O2O2O2Q1OQ7wQ7xQ7yf1O2Q7{Q12O1O3S8}pB1000pB1124pB1000pB012TQ8{g03c]Q10Q1?Q11Q6tf0O2Q2Xf0Q6vO2O2Q8}pB1000pB1124Q4{Q10Q2lQ10Q23Q11Q3EQ8sQ2kO1S8~O2S90Q2Xf0Q1:Q1=Q2pQ8~O1O2S91O2O2pB012Tf0Q1>fXO6Q23Q90Q2XQ1>Q91O2O2Q4{Q2IQ2kQ2IQ23Q11Q3EQ8sf0O1O2Q2XQ1>Q1:Q1=Q2pQ8sf0O1O1O2O2O2pB012Kf0Q4MQ4OO6Q23Q11Q3EQ8zO2Q2XQ1>Q1:Q1=Q2pQ8zO1O2O2O2Q2sQ2rQ2vQ2uQ2xQ2wQ2{Q2zQ8?Q31Q8@Q31Q37Q38Q39Q3:Q8AQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ4eQ3?Q3AQ8BQ3CQ52Q57Q5:Q5;Q5?Q5>Q5@Q5BQ5CQ5DQ5FQ5EQ5GQ5IQ5JQ5KQ5MQ5Lp,2SCQ3GQ1?Q3DQ3FQ6Mf0Q3DQ3Fp,1JQ3MQ1?Q3KQ3LQ6Mf0Q3KQ3Lf:Q4[Q5PQ5QQ5RQ4af=Q4[Q5SQ5TQ5UQ4Xp-0p-0Q10Q10Q10Q10Q3NQ3OO1Q3PQ3OO1Q64Q10Q64Q10Q65Q10O1f2Q64Q10Q64Q10Q6gf4Q65Q10O1O4f4Q65Q10O1O4O4f1Q64Q10Q6Sf4Q65Q10O1O4O4Q3SQ10O1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q3_Q10Q8HO2S92Q4uQ8wO4Q3aO7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ8yQ3UQ10O1Q3VQ3WQ3WQ3XQ3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q8wQ3^Q92O4Q3aO7Q3ZQ3UQ10O1Q3VQ3WQ3WQ3XQ3[Q10Q69Q10Q67Q6IO3S93Q4uQ93O4Q3aO7O7Q2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ6GQ2JQ3WO1Q3TQ3UQ10O1Q3VQ3WQ3WQ3XQ3YQ3UQ10O1Q3VQ3WQ3WQ3XQ3bQ6XO7Q2JQ3WO1Q6iO8O8O8O8Q3kQ3npB2127pB2128pB2129pB012:pB012UpB012VpB012WpB012NpB012ap-0p-0Q10Q10Q10Q10Q2Xf3Q3EO2Q23Q11Q3Ef4O2Q2XQ6^Q6^O2O2Q6kQ1?Q6]f7O2f9pB1000pB1000pB1000pB1000pB112:pB112UpB112VpB112WpB112NpB112af0Q6MQ4qp,2scp,3szcp,7stridegp,3cntf<fYp+027p,3CNTO:pB212;pB212OpB212QpB212bpB212PpB212CpB212bpB012cpB012df1f0O2n2001000000121000000pB212>pB012epB012ff1f0O2n2001000000121000000pB212>Q6MepB212gpB212hpB212ipB212jpB212kpB212<pB212=pB212?pB212@pB212ApB212BpB212CpB212PpB212QpB212OpB212RpB212DpB212EpB212FpB212SpB212GpB212HpB212IpB212Ji2|4AZ__pB212|pB212|O2pB012|Q2lfWO6ONpB012ri2}2PTpB012}f1f0O2n2011000000121000000pB012@i2~2PApB012~f1f0O2n2011000000121000000pB012@i302PGpB0130f1f0O2n2011000000121000000pB012@i312PRpB0131f1f0O2n2011000000121000000pB212>pB012ri323PF4pB0132f1f0O2n2011000000121000000pB012@i333PF3pB0133f1f0O2n2111000000121000000pB012@i343PF2pB0134f1f0O2n2011000000121000000pB012@i353PF1pB0135f1f0O2n2011000000121000000pB212>i362C2pB0136i372C1pB0137f1f0O2n2001000000121000000pB212@i383STFpB2138i393TTKpB0139i3:4TOLDpB013:f1f0O2n2101000000121000000pB012@i3;4TNOGpB013;f1f0O2n2111000000121000000pB012@i3<3TGNpB013<f1f0O2n2011000000121000000pB012@i3=5TPENDpB013=f1f0O2n2011000000121000000pB012@i3>4TP16pB013>f1f0O2n2011000000121000000pB012@i3?3TP0pB013?f1f0O2n2011000000121000000pB012@i3@4TREGpB013@f1f0O2n2011000000121000000pB012@i3A4TRECpB013Af1f0O2n2011000000121000000pB012@i3B3TMSpB013Bf1f0O2n2011000000121000000pB212>i3C3NOGpB013Ci3D2SKpB013Df1f0O2n2011000000121000000pB012@i3E4SPANpB013Ef1f0O2n2011000000121000000pB012@i3F4SMODpB013Ff1f0O2n2011000000121000000pB012@i3G3S16pB013Gf1f0O2n2011000000121000000pB012@i3H3IDXpB013Hf1f0O2n2011000000121000000pB012@i3I3B16pB013If1f0O2n2011000000121000000pB012@i3J2B0pB013Jf1f0O2n2011000000121000000pB012@i3K5SkindpB013Kf1f0O2n2011000000121000000pB012@i3L4SregpB013Lf1f0O2n2011000000121000000pB012@i3M4SmempB013Mf1f0O2n2011000000121000000pB212>i3N3SZRpB213Ni3O3FITpB013Oi3P2RQpB013Pi3Q<CEIL_RANGE__pB213Qi3R3reqpB013Ro").
Qed.


Lemma ntF_span_cells o : X + 16 <= o < X + 16 + 16 * szc - 4 ->
  (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho. pose proof szc_range. rewrite ntF_cells. apply ntT_cells_other.
  intros [E|[E|[E|(j & Hj & E)]]]; try lia. assert (j = 0 \/ 1 <= j) as [->|J1] by lia; nia.
Qed.

Lemma ntF_span_hav o : X + 16 <= o -> (r_hav (get_shadow stF (fst b))) !! (o / 16) = (r_hav (get_shadow st3 (fst b))) !! (o / 16).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. apply ntF_hav. pose proof X_mod16. Z.div_mod_to_equations. lia. Qed.


Lemma ntF_rdv13 o :
  (r_cells (get_shadow st3 (fst b))) !! (X + 13) = None ->
  (r_hav (get_shadow st3 (fst b))) !! ((X + 13) / 16) = None ->
  (r_havp (get_shadow st3 (fst b))) !! ((X + 13) / 4096) = None ->
  rdv pans_mem o stF (fst b, X + 13) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HC HH HP. pose proof szc_range. unfold rdv. cbn [fst snd]. rewrite ntF_cell_read_other by lia.
  rewrite ntT_cell_read_other. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; nia. }
  unfold cell_read. rewrite HC, HH, HP. cbn. reflexivity.
Qed.


Lemma ntF_unknown off h : 0 <= off ->
  cell_read (get_shadow stF (fst b)) off = Unknown h ->
  grp_hdr_cov stF (fst b) off
  \/ (cell_read (get_shadow st3 (fst b)) off = Unknown h /\ ~ (X - 3 <= off < X) /\ ~ (exists j, 0 <= j <= cnt /\ off = X + 12 + j * (16 * szc))).
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p%4p%5p%6p'2g00N_S10Q10g0000p,4CE__O1g001Vp,4CE__O1g00TcS11g003RS12f2O2S13g00NES14g02T>S15g02UYS16g02W4S17p,3stFg01Adg01=LS18Q10p,1bO3S19O2S1:f3O2g02ZHS1;f2O1O3g02lZg00V?S1<Q11g00?3S1=g00?QS1>O1p,3szcO2Q11p,3szcQ1=g00RYS1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1>O1O1S1@O1O1O1O1O1O1O1O1O1O1O1S1AO2S1BO2g04E\S1Cf5p,1XO2g039`S1Dg0036S1Ef5p,1XO2Q11p,1Xf5O2O2Q1DQ1Ef6p,1XO2Q11p,1Xf6O2g01G\S1Fg04FCS1Gp,3stFQ19f7O3Q1<Q14Q15Q16Q17p,3st3Q19O2S1Hf7O2Q1;f6O1O3Q1<g01GCS1IQ1<Q11g00AVS1Jp,1XQ1=Q1?Q1>O1O1S1KO2S1Lf7O2Q1Ef7p,1XO2S1MO2O1Q1Ig01H6S1NQ10Q10Q1<Q1<Q11Q12f0O2S1OQ11f0p,3cntO2O2S1PQ14Q10f8g00K6S1QQ1Qp,1XQ1=g00R4S1RQ1RQ1?Q1>O1O1S1SO1S1TO1S1UO2S1Vg00jSS1Wf0Q1WQ1=Q1RQ1RQ1RQ1RQ1>O1O1S1XO1S1YO1S1ZO1S1[p,3szcO2S1\O2O2S1]O3O2i201jpB0120O2O1O2O2O2f0Q1Mg04=1S1^Q1Gp,3stFQ19f8O3Q1<Q14Q15Q16Q1Hf8O2Q1;f7O1O3Q1<Q1IQ1<Q11Q1Lf8O2Q1Ef8p,1XO2O2O1Q1IQ1NQ10Q10Q1<Q1PQ14Q10f9Q1]O3O2pB0120O2O1O2O2g00h^S1_Q15Q16Q1:f8O2Q15Q14Q15f0Q1;f8O1O3i211cpB0121f4Q16Q17g03RXS1`Q19O2S1af8O2S1bg04@>S1cf8g00S>S1dQ10Q1JQ1Wg00k0g00lFS1ep,2jnO1O2g03;7O2S1fO2Q14Q10p,1NQ1fO3S1geS1hQ1gQ1dQ10Q1Qg01BAS1iQ18Q10p,1bO3Q1QQ1[Q1Wp,7stridegp,3idxO2O2O2S1jO2Q14Q10p,1XQ1jO3S1keS1lQ1kQ1dQ10Q1ep,2scO1O2Q14Q10p,3szcQ1ep,2scO1O3S1meS1nQ1mQ1dQ10g0040g009:p,3st3p,1gO2O1S1oO2Q14Q10p,7stridegQ1oO3S1peS1qQ1pp,2SCQ1<Q11Q12p,2scO2S1rQ1Ep,2scQ1=Q1RQ1RQ1TO1O1O1S1sO2S1tO2S1uQ1<Q1rQ1tQ1IQ1<Q11p,1Xf>O2Q1Ef>Q1VO2O2O1f0Q1rQ1tp,1JQ1<Q11Q12p,2jnO2S1vQ1Ep,2jnQ1sO2S1wO2S1xQ1<Q1vQ1wQ1IQ1<Q11p,1XfCO2Q1EfCQ1VO2O2O1f0Q1vQ1wp-0Q10Q10g00WaS1yg00XAS1zO1g00XmS1{Q1zO1g01aKS1|Q10g00YMS1}Q10f2O2S1~f1g00h@S20Q10O1O4S21g00YkS22Q10O1g00ZIS23g00ZmS24Q10O1g00[XS25g00\7S26Q26g00\WS27g00][S28Q24Q10O1Q25Q26Q26Q27g00^?S29Q10g00`4S2:Q10Q1RQ1>O1O2S2;g00aZS2<Q2:Q10Q1>O2S2=O4g00`WS2>O7S2?g00PUS2@Q26O1g01j=S2AQ24Q10O1Q25Q26Q26Q27g00]7S2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2=g00_MS2CQ2;O4Q2>O7S2Dg01JNS2EQ24Q10O1Q25Q26Q26Q27f4O6S2FO7O6O8g00cBQ24Q10O1Q27O2S2Gg00cdf0f2Q1dg00dVS2Hg00e6S2IO2Q14Q2Hg00eVf0f2O2Q2IO3dg00fBQ10Q12f1O3O4S2Ji224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__p1pB0127p-0Q10Q10Q1Ef1f0O2Q1<Q11f1f2O2S2Kf3O2g01jaS2LpB1000pB1000pB1125pB1126pB1127f0Q1EfGQ1VO2fGp,1Xf?O4i287__arithpB2128i292H2pB0129i2:2H1pB012:f1f0O2n2001000000121000000i2;1apB212;i2<2H0pB012<i2=1HpB012=f1f0O2n2001000000121000000pB212;i2>;heq_stridegpB212>i2?7heq_szcpB212?i2@5heq_XpB212@i2A5heq_NpB212AO2O6Q14Q15Q1bQ1;f7O1O3Q1Cf9Q1LO2Q1DQ1Ef9Q1LO2Q11Q1Lf9O2O2Q1DQ1Ef:Q1LO2Q11Q1Lf:O2S2MQ1<Q14Q15Q16Q1Hf;O2Q1;f:O1O3Q1<Q1IQ1<Q11Q1Lf;O2S2NQ1Ef;p,1XO2O2O1Q1IQ1NQ10Q10Q1<Q1PQ14Q10f<Q1]O3O2pB0120O2O1O2O2S2Of0Q1Ef;Q1LO2Q1_Q15Q16Q1af<O2Q15Q14Q15f0Q1;f<O1O3pB0121f3Q16Q1Hf<O2S2Pg04GeS2Qf<g03lbS2Rf<O1Q1FQ14Q10f=Q1LO3Q1FQ14Q10f=Q1Jp,1XQ1=Q1RQ1>O1O1S2SO2S2TO3Q1FQ14Q10f=Q1Jp,1XQ1=Q1>O1O2S2UO3Q1NQ10Q10Q1<Q1PQ14Q10f>Q1]O3O2pB0120O2S2VO2O2Q2Lf0Q14Q10f>Q1LO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10g01[[S2WQ1zg01\;S2Xg01\gS2YQ10g01]PS2ZQ10g01^9S2[Q10g01^ZS2\Q1>O1O2S2]g01_8S2^Q10g01_aS2_g01`@S2`O1O2S2aO3Q2^Q10Q2`O2S2bO3g01`_S2cO2Q1yQ1zO1O3S2dQ1{Q1zO1Q1|Q10Q1|Q10Q20Q10O1f2Q1}Q10f1O2S2eO4f2Q1|Q10Q20Q10O1f2Q1~O4O4S2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q1SO2S2gg01X=S2hg00a7S2iQ10Q2:Q10Q1@O2S2jg00^jS2kQ10Q1KO2S2lO3S2mO4Q2>O7S2nQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2gQ2<Q2mO4Q2>O7S2oQ2@Q26O1Q2FO8S2pO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127p-0Q10Q10Q14Q10f0Q1Jf1Q1KO2S2qO3S2rQ1Ef1Q1Jf2Q1KO2O2f4pB1000S2spB1000pB1125pB1126pB1127f0Q2Lp,1XfNf?fBO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212Ai2B1EpB012Bf0O1Q1FQ14Q10f>Q2TO3Q1FQ14Q10f>Q2UO3Q1NQ10Q10Q1<Q1PQ14Q10f?Q1]O3O2pB0120S2tO2S2uO2O2Q1FQ14Q10f?Q2TO3Q1FQ14Q10f?Q2UO3Q1NQ10Q10Q1<Q1PQ14Q10f@Q1]O3O2pB0120O2O2Q2Lf0Q14Q10f@Q2TO3S2vQ1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10Q2dQ1{Q1zO1Q2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2gQ2hQ2iQ10Q2jQ2kQ10Q2SO2O3O4Q2>O7S2wQ2@Q26O1Q2pO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127p-0Q10Q10Q14Q10f0Q1Jf1Q2SO2O3S2xQ2spB1000pB1125pB1126pB1127f0Q2Lp,1XfPf?fDO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bf0O1Q1FQ14Q10f@Q2UO3Q1NQ10Q10Q1<Q1PQ14Q10fAQ1]O3O2S2ypB0120O2S2zO2S2{Q1FQ14Q10fAQ2UO3S2|Q1NQ10Q10Q1<Q1PQ14Q10fBQ1]O3O2pB0120S2}O2S2~Q2Lf0Q14Q10fBQ2UO3S30Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10Q2dQ1{Q1zO1Q2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2gQ2hQ2iQ10Q2jQ2kQ10Q1=Q1>O1O2S31O3O4Q2>O7S32Q2@Q26O1Q2pO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127p-0Q10Q10Q14Q10f0Q1Jf1Q1=Q1>O1O2O3S33Q2spB1000pB1125pB1126pB1127f0Q2Lp,1XfRf?fFO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bf0O1Q1NQ10Q10Q1<Q1PQ14Q10fCQ1]O3O2pB0120O2S34Q1NQ10Q10Q1<Q1PQ14Q10fDQ1]O3O2S35pB0120S36Q2Lf0Q10Q1<Q1PQ14Q10fFQ1]O3O2S37Q1<Q1<Q11Q12f1O2Q11f1p,3cntO2O2S38Q14Q10fGQ1QQ1VQ1Wf1Q1\O2O2S39O3Q2Lf0Q1<Q11Q12f3O2Q11f3p,3cntO2O2S3:Q14Q10fJQ1QQ1VQ1Wf4Q1\O2O2S3;O3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q2WQ1zQ2XQ2YQ10g01giS3<Q10g01hRS3=Q10Q1[O2S3>g01k>S3?Q10Q2YQ10Q3<Q10Q2^Q10Q2_Q2_Q2_Q2`O1O1S3@O1S3AO2S3BQ2aO3Q2YQ10Q2ZQ10g01i;S3CQ10Q1@g01i\S3DQ10Q2[Q10Q1=Q1>O1O2Q1>Q2[Q10Q12O2S3EO4S3FO3Q2^Q10Q2_Q2_Q3AO1S3GO1O2S3HO3Q3BO3O3Q2YQ10Q3<Q10Q2bQ2aO3S3IQ2bO3O3O3Q3?Q10Q2YQ10Q2ZQ10Q3CQ10Q1@Q3DQ10Q2[Q10Q2\Q1ZO1O2Q1>Q3EO4O3Q3HO3Q2YQ10Q2ZQ10Q2]Q2^Q10Q3GO2O3Q2^Q10Q3@O2S3JO3S3KO3Q2YQ10Q3IQ2YQ10Q2bQ3<Q10Q3>Q2aO3S3LO3O3O3O3Q2cO2Q1yQ1zO1O3Q1{Q1zO1Q1|Q10Q1|Q10Q1|Q10Q1}Q10f5O2S3Mf6Q20Q10O1O4f6Q1}Q10f3O2S3NO4f1Q1|Q10Q1|Q10Q20Q10O1f2Q1}Q10f6O2O4f6Q1}Q10f4O2S3OO4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q1?Q1RQ1>O1O1S3PO2S3QQ2hQ2:Q10Q1?Q1SO1O2O4Q2>O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2gQ2hg01XdS3RQ10Q3RQ10Q2jQ2kQ10Q1UO2S3SO3S3Tg01W7S3UQ10Q2:Q10Q1YO2S3VQ3UQ10Q2kQ10Q1[O2S3WQ3QO3O3O3O4Q2>O7S3XQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2kQ10Q12O2S3YQ2CQ3VO4Q2>O7S3ZQ2EQ24Q10O1Q25Q26Q26Q27f8O6S3[O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2oQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q31Q2CQ3QO4Q2>O7S3\Q2EQ24Q10O1Q25Q26Q26Q27f9O6O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q31Q2CQ2=O4Q2>O7S3]Q2EQ24Q10O1Q25Q26Q26Q27f:O6O7Q2@Q26O1Q2EQ24Q10O1Q25Q26Q26Q27f;O6O8O8O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126i2C4__x3pB012Ci2D4__x4pB012Di2E4__x5pB012Ei2F4__x6pB012FpB0127i2G4__p2pB012Gi2H4__p3pB012Hi2I4__p4pB012Ip-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q14Q10f1f5O3Q14Q10f3Q1QQ1Qf4Q1UO2Q1Wf5Q1WQ1[f2O2S3^O2O2O3Q1<Q11Q12f6O2f8O2Q1Ef5Q1Jf6Q1KO2O2Q1<Q11Q1=Q1>O1f5O2S3_f;O2Q1<Q3_f=O2f?pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB112CpB112DpB112EpB112FpB1127pB112GpB112HpB112If0Q2LQ11p,3cntQ1=Q1RQ1ZO1O1S3`O2S3aQ1BQ11fDp,3cntO2S3bQ1ep,2scO1fDp,1XfZp,3szcp,3cntf<f?f@fNfUp,3CNTO@pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bi2J2HjpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2i2K1xn200100000012112K000pB012=f0O1n200100000021100011000pB012=f0O1n201100000021100011000pB012=f0O1n201100000021100011000pB012=Q1IQ2Rf<O1O1eO2O6Q14Q15Q2PQ1;f;O1O3S3cg01fbS3dQ14Q15Q16Q1Hf=O2Q1;f<O1O3Q1<Q1IQ1<Q11Q1Lf=O2Q1Ef=p,1XO2O2O1S3eQ1IQ2VO1S3fO2f0Q3dQ3eQ3fQ1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ1IQ1<Q11Q1LfCO2Q1EfCp,1XO2O2O1S3gf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1IQ1<Q11Q1LfHO2Q1EfHp,1XO2O2O1f0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2;Q2<Q2iQ10Q2=Q2lO3S3hO4Q2>O7Q2@Q26O1Q2AQ24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3hQ2CQ2;O4Q2>O7S3iQ2FO7O6O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127p-0Q10Q10Q1Ef1Q1Jf0Q1KO2S3jO2Q1<Q11Q2qf2O2f3O2Q2LpB1000pB1000pB1125pB1126pB1127f0Q1EfLp,1XO2fLp,1Xf@O4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AQ2VQ1NQ10Q2tQ2Lf0Q10Q2yQ1<Q38Q14Q10fBQ39O3Q2Lf0Q3:Q14Q10fEQ3;O3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0p-0Q10Q10Q10Q10Q2WQ1zQ2XQ2YQ10Q3<Q10Q3>Q3<Q10g02kMQ10Q3CQ10Q1XQ3FO3O2S3kQ2YQ10Q3<Q10Q2aQ3BO3Q3BO3S3lO3O3Q2YQ10Q3<Q10Q3kQ3KO3Q2YQ10Q3<Q10Q3>Q3<Q10Q2aQ2aO3O3Q2YQ10Q3<Q10Q3=Q10Q3`O2Q3<Q10Q2bQ3lO3O3Q3<Q10Q3=Q10Q2SO2Q3<Q10Q2bQ3KO3O3O3O3O3O3Q2cO2Q1yQ1zO1O3Q1{Q1zO1Q1|Q10Q1|Q10Q1|Q10Q3Of4Q20Q10O1O4f4Q1~O4f4Q1|Q10Q2ef4Q3NO4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3XQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q3ZQ2EQ24Q10O1Q25Q26Q26Q27f6O6S3mO7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2oQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q3\Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3QQ2CQ2kQ10Q1AO2O4Q2>O7O7Q2@Q26O1Q2EQ24Q10O1Q25Q26Q26Q27f7O6S3nO8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB012DpB0127pB012Gp-0p-0Q10Q10Q10Q10Q14Q10f1Q1QQ1Qf2Q1UO2S3oQ1Wf3Q1WQ1[f0O2S3pO2O2O3Q1<Q11Q12f4O2f5O2Q1Ef3Q1Jf4Q1KO2O2Q1<Q11Q1=Q1>O1f3O2S3qQ11f3Q1AO2O2f9pB1000pB1000pB1000pB1000pB1125pB1126pB112CpB112DpB1127pB112Gf0Q2LQ3bfDp,1XfUp,3szcf?f@fIfPO:pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012BpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2n200100000012112K000pB012=Q3feO4O4i2L2HcpB212Li2M2L3pB012Mf0O1Q2Ng03c]S3rQ1<Q3cQ1<Q1IQ1<Q11Q1Lf<O2Q1Ef<p,1XO2O2O1Q1IQ1NQ10Q10Q1<Q1PQ14Q10f=Q1]O3O2pB0120O2O1O2O2g04IkQ1Jp,1Xf<O2Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ1<Q11Q1=Q1>O1Q1Jp,1XfBO2S3sO2Q11Q3sQ1KO2O2f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1<Q11Q1=Q1>O1Q1Jp,1XfGO2S3tO2Q11Q3tQ1KO2O2f0Q1vQ1wQ10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q3iQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2?Q2@Q26O1Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q31Q2CQ2iQ10Q2=Q2;O3S3uO4Q2>O7Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3uQ2CQ2lO4Q2>O7O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126Q10Q10Q11Q3jf1O2Q1Ef2f1O2S3vQ1<Q11Q1=Q1>O1Q1Jf2f3O2S3wO2Q11Q3wQ1KO2O2pB1000pB1000pB1125pB1126f0fKp,1Xf?fCO4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AO2Q1NQ10Q10Q14Q15Q16Q1aQ1Jp,1XQ1Jp,1Xf=O2O2O2g02XPS3xf0O1O3i2N1vpB012NO2Q1NQ10Q10Q14Q15Q16Q1aQ1Jp,1XQ1Jp,1Xf>O2O2O2Q3xf0O1O3pB012NQ2Lf0Q10Q14Q15Q16Q1aQ1Jp,1XQ1Jp,1Xf@O2O2O2Q3xf0O1O3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ14Q10fGQ1Jp,1XQ3tO2O3f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ14Q10fLQ1Jp,1XQ1Jp,1XfLO2O2O3f0Q1vQ1wQ10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2=Q2hQ2iQ10Q2;Q2iQ10Q2;Q2=O3O3O4Q2>O7Q2GQ2JpB2122pB2123pB2124pB0125pB0126Q10Q10Q14Q10f0Q1Jf1Q1Jf1f0O2O2O3pB1125pB1126f0p,1XfPO2pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AQ14Q10fAQ1Jp,1XQ1Jp,1XfAO2O2O3g007DS3yQ10Q1Jp,1XQ3sO2Q10Q14Q15Q16Q1af0O2S3zQ3xf3O1O3i2O1zpB012Of1fBf0O6Q14Q15Q16Q1afBO2S3{Q3xf2O1O3Q1_Q15Q16Q1afCO2Q15Q14Q15f0Q1;fCO1O3pB0121f:Q3xf3O1f0O6Q14Q15Q3xf3O1Q1;fBO1O3Q1_Q15Q3xf4O1Q15Q15p-0f0g00U?Q2Li2P4hintn0112100021012N1012Pi2Q1epB012QS3|g03@oS3}Q1;fCO1f0O6Q2LQ3rQ2Lf0O2S3~pB212=pB212Li2R2HvpB212RpB212=pB012RpB012Nf1f0O2n200100000012112K000pB212QO2i2S3GE3pB012Sf0O1i2T1si2U1ln200112T01021112U1112UpB212TpB212LO3i2V1LpB012Vf0O1Q11p,1Xf7O2Q1Cf8Q1VO2Q1DQ1Ef8Q1VO2Q11Q1Vf8O2O2Q1DQ1Ef9Q1VO2Q11Q1Vf9O2Q1FQ1Gp,3stFQ19f:O3Q1<Q14Q15Q16Q1Hf:O2Q1;f9O1O3Q1<Q1IQ1<Q2MQ1Ef:p,1XO2O2O1Q1IQ1NQ10Q10Q1<Q1PQ14Q10f;Q1]O3O2pB0120O2O1O2O2O2f0Q1Ef:Q1VO2g02SdQ1Gp,3stFQ19f;O3S40Q2Og04Kop,4CE__Q1`p,2scp,3cntQ1Jp,3cntQ1=Q1>O1O2p,2mmp,1pp,2SCf;Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ1<Q11p,1XfAO2Q1EfAQ1VO2O2S41f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1<Q11p,1XfFO2Q1EfFQ1VO2O2S42f0Q1vQ1wQ10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2;Q2<Q3RQ10Q2=Q3SO3S43O4Q2>O7S44Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2DQ2@Q26O1Q2BQ24Q10O1Q25Q26Q26Q27Q2DQ44O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126Q10Q10Q1Ef1Q1Qf0Q1UO2S45O2Q2KQ1<Q11f2f3O2S46Q1Ef3Q3oO2O2pB1000pB1000pB1125pB1126f0fJp,1Xf?fBO4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AQ1<Q11Q1iQ18Q10g01ADQ18Q10Q19p,1XO4O3S47f;O2Q1Ef;Q1QQ47Q1UO2O2O2eQ1<Q11Q1iQ18Q10p,1pO3S48f;O2Q1Ef;Q1QQ48Q1UO2O2O2eO:O3i2W2L2pB012Wf0O1Q11Q1Vf:O2Q1^Q40Q2OQ1_Q15Q16Q1:f;O2Q15Q14Q15f0Q1;f;O1O3pB0121f7Q16Q1af;O2S49Q1cf;Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ1IQ41O1f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1IQ42O1f0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q43Q2CQ2;O4Q2>O7Q2@Q26O1Q2AQ24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q2FQ44O7O6O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127p-0Q10Q10Q11Q45f1O2Q1<f3Q1Ef2Q1Qf1Q1UO2S4:O2O2Q2LpB1000pB1000pB1125pB1126pB1127f0Q11p,1XfJO2fJp,1Xf?O4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AO2O6Q14Q15Q49Q1;f:O1O3g039@g00Q7S4;Q1JQ1Jf<p,1XO2Q1UO2Q1\O2S4<Q12O2Q1DQ14Q10Q4<Q12O3S4=Q1IQ4=O1O2Q1DQ14Q10Q4;Q1JQ1Jf=p,1XO2Q1UO2Q1\O2Q12O3S4>Q1IQ4>O1Q1<Q14Q15Q16Q1Hf>O2Q1;f=O1O3Q1<Q1IQ1<Q11Q1Lf>O2Q1Ef>p,1XO2O2O1Q1IQ2uO1O2O2f0Q14Q10Q4;Q1JQ1Jf>p,1XO2Q1UO2Q1\O2Q12O3S4?Q1Cp,3cntg02]`S4@Q1JQ1Jf?p,1XO2Q1UO2Q1\O2S4AO2Q1DQ1Ep,3cntQ4AO2Q11Q4Ap,3cntO2O2Q1DQ1Ep,3cntQ4@Q1JQ1Jf@p,1XO2Q1UO2Q1\O2S4BO2Q11Q4Bp,3cntO2Q1<Q14Q15Q16Q1HfAO2Q1;f@O1O3Q1<Q1IQ1<Q11Q1LfAO2Q1EfAp,1XO2O2O1Q1IQ2~O1O2O2f0Q1Ep,3cntQ4@Q1JQ1JfAp,1XO2Q1UO2Q1\O2S4CO2Q1_Q15Q3{Q15Q14Q15f0Q1;fBO1O3pB0121f6Q16Q1HfBO2S4DQ2QfBQ2RfBO1Q1FQ14Q10fCQ1LO3Q1FQ14Q10fCQ2TO3S4EQ1FQ14Q10fCQ2UO3Q1NQ10Q36O2S4FO2S4GO2Q2Lf0Q14Q10fDQ1LO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pg03h5S4HQ1JQ1JfIp,1XO2Q1UO2S4IQ1\O2S4JQ11Q12Q4IO2Q11Q12Q1\O2S4KQ11Q12Q4;Q1JQ1JfKp,1XO2Q1UO2S4LQ1\O2O2pB1000pB1000S4Mg03>PS4NQ1JQ1JfJp,1XO2Q1UO2S4OQ1\O2S4PQ11Q12Q4OO2S4QQ4KQ11Q12Q4@Q1JQ1JfLp,1XO2Q1UO2S4RQ1\O2S4SO2pB1000pB1000S4Tp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q2nQ2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2jQ2CQ2gO4Q2>O7Q2@Q26O1Q2FO8S4UO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127S4Vp-0Q10Q10Q2rQ11f2f1O2f4pB1000S4WpB1000pB1125pB1126pB1127S4Xf0Q2Lp,1XfVfAfNO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;i2X6__sat4pB212Xi2Y6__sat5pB212YpB212>pB212?pB212@pB212ApB012Bf0O1Q1FQ14Q10fDQ2TO3Q1FQ14Q10fDQ2UO3S4YQ1NQ10Q10Q1<Q1PQ14Q10fEQ1]O3O2pB0120S4ZO2S4[O2O2Q1FQ14Q10fEQ2TO3Q1FQ14Q10fEQ2UO3S4\Q1NQ10Q10Q37pB0120O2S4]O2Q2Lf0Q14Q10fFQ2TO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ4LQ1\O2S4^Q11Q12Q4LO2S4_Q4KQ11Q12Q4;Q1JQ1JfMp,1XO2Q1UO2S4`Q1\O2O2pB1000pB1000S4aQ4NQ4RQ1\O2S4bQ11Q12Q4RO2Q4KQ11Q12Q4@Q1JQ1JfNp,1XO2Q1UO2S4cQ1\O2S4dO2S4epB1000pB1000S4fp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q2wQ2@Q26O1Q4UO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127S4gp-0Q10Q10Q2xQ4WpB1000pB1125pB1126pB1127S4hf0Q2Lp,1XfXfAfPO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212ApB012Bf0O1Q1FQ14Q10fFQ2UO3Q1NQ10Q10Q1<Q1PQ14Q10fGQ1]O3O2S4ipB0120S4jO2O2Q1FQ14Q10fGQ2UO3Q1NQ10Q10Q1<Q1PQ14Q10fHQ1]O3O2pB0120O2Q2Lf0Q14Q10fHQ2UO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ4`Q1\O2Q11Q12Q4`O2S4kQ4KQ11Q12Q4;Q1JQ1JfOp,1XO2Q1UO2S4lQ1\O2O2pB1000pB1000Q4NQ4cQ1\O2Q11Q12Q4cO2Q4KQ11Q12Q4@Q1JQ1JfPp,1XO2Q1UO2Q1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q2fQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q32Q2@Q26O1Q4UO8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127S4mp-0Q10Q10Q33Q4WpB1000pB1125pB1126pB1127S4nf0Q2Lp,1XfZfAfRO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212ApB012Bf0O1Q1NQ10Q10Q1<Q1PQ14Q10fIQ1]O3O2S4opB0120O2Q1NQ10Q10Q1<Q1PQ14Q10fJQ1]O3O2pB0120Q2Lf0Q10Q1<Q1PQ14Q10fLQ1]O3O2Q1<Q38Q14Q10fMQ39O3Q2Lf0Q3:Q14Q10fPQ3;O3Q3yQ10Q1QQ1VQ1Wf5Q1\O2O2S4pQ10Q1OQ14Q15Q16Q1af1O2S4qQ1;fRO1O3Q11p,1Xf2O2S4rQ11Q1Vf3O2S4sQ14Q10Q4;Q1JQ1Jf4p,1XO2Q1UO2Q1\O2Q12O3S4tQ1Ep,3cntQ4@Q1JQ1Jf5p,1XO2Q1UO2S4uQ1\O2O2Q14Q10f<Q4@Q1JQ1Jf6p,1XO2Q1UO2Q1\O2O3i2Z2QBpB112Zi2[2M0pB112[i2\3GE2pB112\i2]2GEpB112]S4vpB112Li2^2HopB112^i2_3offpB012_Q11Q12Q4pO2S4wQ14Q15Q16Q1aQ1QQ1VQ1Wf6Q1\O2O2S4xO2S4yQ1;fQO1O3Q11p,1XQ1QQ1VQ1Wf7Q1\O2O2O2S4zQ11Q1VQ1QQ1VQ1Wf8Q1\O2O2O2S4{Q14Q10Q4;Q1JQ1JQ1QQ1VQ1Wf9Q1\O2O2p,1XO2Q1UO2Q1\O2Q12O3S4|Q1Ep,3cntQ4@Q1JQ1JQ1QQ1VQ1Wf:Q1\O2S4}O2p,1XO2Q1UO2S4~Q1\O2O2S50Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ1JQ1JQ1QQ1VQ1Wf?Q1\O2O2p,1XO2Q1UO2S51Q1\O2Q11Q12Q51O2Q4KQ11Q12Q4;Q1JQ1JQ1QQ1VQ1WfAQ1\O2O2p,1XO2Q1UO2S52Q1\O2O2pB1000pB1000Q4NQ1JQ1JQ1QQ1VQ1Wf@Q1\O2S53O2p,1XO2Q1UO2S54Q1\O2Q11Q12Q54O2S55Q4KQ11Q12Q4@Q1JQ1JQ1QQ1VQ1WfBQ1\O2O2p,1XO2Q1UO2S56Q1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ14Q10Q1WfCQ1\O2S57Q1JQ1JQ1QQ1VQ57O2p,1XO2Q1UO2S58O3f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ14Q10Q1WfHQ1\O2S59Q1JQ1JQ1QQ1VQ59O2p,1XO2Q1UO2O3f0Q1vQ1wQ10Q10Q10Q1yQ1zO1Q1{Q1zO1Q1|Q10Q1~f1Q3NO4Q22Q10O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3UQ10Q2=Q3UQ10Q3WQ2;O3O3S5:Q2hQ2iQ10Q2iQ10Q3RQ10Q3RQ10Q2:Q10Q1?Q1>O1O2S5;Q3SO3Q5:O3Q5;O3Q3SO3O4Q2>O7Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CS5<Q10Q10Q10Q14Q10Q1Wf0Q1WQ1[f1O2O2S5=Q1JQ1JQ1QQ3oQ5=O2f2O2Q1UO2O3pB1125pB1126pB112CS5>f0p,1Xp,3szcfLO3pB2128pB0129pB012:f1f0O2n2001000010121000000pB212;pB012<pB012=f1f0O2n2001000010121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AS5?Q14Q10Q1Wf;Q1\O2S5@Q1JQ1JQ1QQ1VQ5@O2p,1XO2Q1UO2S5AO3S5BQ1_Q10Q1Wf<Q1\O2S5CQ10Q14Q10f=Q4@f0Q1\O2O3pB012OS5DQ3yQ10f<Q10Q14Q10f=f0O3pB012OS5EQ1dQ10f<O2S5FQ4@Q5CQ1\O2S5Gg02^=S5Hf<Q1\Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ54Q1\O2S5IQ55Q4KQ11Q12Q4;Q56Q1\O2O2pB1000pB1000S5JQ4NQ52Q1\O2S5KQ11Q12Q52O2Q4KQ11Q12Q4@Q58Q1\O2O2pB1000pB1000S5Lp,2SCQ1uQ1<Q1rQ1tg02^]S5MQ1\Q12O2S5Nf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5Nf0Q1vQ1wp-0Q10Q10Q10Q2WQ1zQ2XQ2YQ10Q3LQ2bO3S5OQ2cO2Q1yQ1zO1O3S5PQ1{Q1zO1Q1|Q10Q1|Q10Q20Q10O1f3Q1~O4f1Q1|Q10Q20Q10O1f3Q3NO4O4S5QQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ10Q2gQ3SO3S5RQ2CQ3RQ10Q5RQ3UQ10Q2jQ3UQ10Q3WQ2=O3S5SO3O3O4Q2>O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q3]Q2EQ24Q10O1Q25Q26Q26Q27f5O6O7S5TQ2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q5Sg02_9Q3YO4Q2>O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB0127S5Up-0Q10Q10Q10Q11Q4:Q1QQ4:Q1Wf2Q3pO2O2O2Q1<Q11Q1=Q1>O1f1O2S5Vf4O2S5WQ5MQ3^Q12O2pB1000pB1000pB1125pB1126pB112CpB1127S5Xf0Q1BfMp,1Xp,3szcfDfdO6pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AO3O6Q1JQ1JQ1QQ1VQ5CO2p,1XO2Q1UO2S5Yf0O6pB212=pB012ZpB012[pB012\pB012]pB012LpB012^fQf0fNfEfIfFfBf?O<Q14Q10f5Q4@Q1JQ1JfQp,1XO2Q1UO2S5ZQ1\O2O3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ1JQ1JfVp,1XO2Q1UO2S5[Q1\O2Q11Q12Q5[O2Q4KQ11Q12Q4;Q1JQ1JfXp,1XO2Q1UO2S5\Q1\O2O2pB1000pB1000Q4NQ1JQ1JfWp,1XO2Q1UO2S5]Q1\O2Q11Q12Q5]O2Q4KQ11Q12Q4@Q1JQ1JfYp,1XO2Q1UO2Q1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wp-0p-0Q10Q10Q10Q10Q10Q2WQ1zQ2XQ2YQ10Q2ZQ10Q2]Q3BO3Q2YQ10Q3JQ2aO3O3Q2cO2Q1yQ1zO1O3Q1{Q1zO1Q1|Q10Q1|Q10Q20Q10O1f5Q1|Q10Q3Mf2Q20Q10O1O4O4f1Q1|Q10Q1|Q10Q3Of5Q20Q10O1O4f5Q3NO4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2:Q10Q1RQ3PO1O2S5^Q2hQ2:Q10Q1?Q1XO1O2S5_O4Q2>O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q3nQ28Q24Q10O1Q25Q26Q26Q27Q29Q10Q5^Q2CQ2=O4Q2>O7O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2=Q2<Q5_O4Q2>O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3TQ2CQ2gO4Q2>O7S5`Q2@Q26O1Q3[O8O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB012DpB012EpB0127pB012GS5ap-0p-0Q10Q10Q10Q10Q10Q14Q10f4f3O3Q1<f6Q11f5f1O2O2Q1Ef2f5O2Q11Q1Qf5Q1UO2f4O2f:pB1000pB1000pB1000pB1000pB1125pB1126pB112CpB112DpB112EpB1127pB112GS5bf0Q2LQ11Q12fGO2S5cfGQ4@Q1JQ1Jfcp,1XO2Q1UO2Q1\O2p,1Xfcp,3cntfAfCfQfXO;pB2128i2`2H3pB012`pB0129f1f0O2n2001000000121000000pB212;pB012:pB012<f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212ApB212=pB012BpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2n200100000012112K000pB012=f0O1n200100000021100011000pB012=f0O1n201100000021100011000pB012=f0O1n201100000021100011000pB012=Q1IQ2RfBO1O1eO2O6Q14Q15Q4DQ1;fAO1O3S5dQ3dQ14Q15Q16Q1HfCO2Q1;fBO1O3Q1<Q3gQ1IQ4FO1S5eO2f0Q3dQ3gQ5eQ1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ1JQ1JfGp,1XO2Q1UO2S5fQ1\O2Q11Q12Q5fO2S5gQ4KQ11Q12Q4;Q4IQ1\O2O2pB1000pB1000Q4NQ1JQ1JfHp,1XO2Q1UO2S5hQ1\O2Q11Q12Q5hO2Q4KQ11Q12Q4@Q4OQ1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ1IQ1<Q11Q1LfKO2Q1EfKp,1XO2O2O1S5if0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1IQ1<Q11Q1LfPO2Q1EfPp,1XO2O2O1f0Q1vQ1wp-0Q10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q2DQ2@Q26O1Q2AQ24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q2FQ2?O7O6O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB0127S5jp-0Q10Q10Q11f0f1O2Q1<f3Q3vO2Q2LpB1000pB1000pB1125pB1126pB1127S5kf0Q11Q1LfTO2fTp,1XfLO4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AQ4FQ1NQ10Q4ZQ2Lf0Q10Q4iQ1<Q38Q14Q10fHQ39O3Q2Lf0Q3:Q14Q10fKQ3;O3Q3yQ10Q4pQ10Q1OQ14Q15Q16Q1Hf1O2S5lQ1;fMO1O3Q4vpB112LpB112^pB012_Q4wQ14Q15Q16Q1HQ4xO2S5mQ1;fLO1O3Q4zQ4{Q4|Q50Q5?Q5BQ1_Q10Q5CQ5DQ3yQ10f<Q5EQ5FQ5GQ5Hf<Q1\Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ5IQ5JQ5KQ5Lp,2SCQ1uQ1<Q1rQ1tQ5Nf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5Nf0Q1vQ1wQ5UQ5Xf0Q1BfMp,1Xp,3szcfDf_O6pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AO3O6Q5Yf0O6pB212=pB012ZpB012[pB012\pB012]pB012LpB012^fLf0fIf9fDfAf=f:O<Q14Q10f5Q4SO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ5ZQ1\O2Q11Q12Q5ZO2Q4KQ11Q12Q4;Q1JQ1JfSp,1XO2Q1UO2S5nQ1\O2O2pB1000pB1000Q4NQ1JQ1JfRp,1XO2Q1UO2S5oQ1\O2Q11Q12Q5oO2S5pQ4KQ11Q12Q4@Q1JQ1JfTp,1XO2Q1UO2Q1\O2S5qO2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wQ5aQ5bf0Q2LQ5cfGQ4@Q1JQ1Jf^p,1XO2Q1UO2Q1\O2p,1Xf^p,3cntfAfCfLfSO;pB2128pB012`pB0129f1f0O2n2001000000121000000pB212;pB012:pB012<f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212ApB212=pB012BpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2n200100000012112K000pB012=Q5eeO4O4pB212LpB012Zf0O1Q11Q4Cp,3cntO2Q3rQ1<Q5dQ1<Q1IQ1<Q11Q1LfBO2Q1EfBp,1XO2O2O1Q1IQ34O1O2O2g03?AQ1JQ1JfBp,1XO2Q1UO2S5rQ1\Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ1JQ1JfFp,1XO2Q1UO2S5sQ1\O2Q11Q12Q5sO2Q4KQ11Q12Q4;Q5hQ1\O2O2pB1000pB1000Q4NQ5fQ1\O2Q5gQ4KQ11Q12Q4@Q4IQ1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ1IQ14Q10Q1\Q12O3O1S5tf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5tf0Q1vQ1wp-0Q10Q10Q10Q5PQ1{Q1zO1Q5QQ22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q5`Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q5TQ2@Q26O1Q2AQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q5SQ2hQ3YO4Q2>O7O6O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB0127p-0Q10Q10Q10Q11Q3of1O2S5uQ5WQ14Q10Q3^Q12O3Q2LpB1000pB1000pB1000pB1125pB1126pB112CpB1127f0Q1Bp,1XfSp,3szcfHfNO6pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AO3Q14Q10Q5rQ1QQ1WQ1\Q4@Q5rQ1\O2O2Q4;Q5rQ1\O2O2O3Q1_Q10Q4;Q1JQ1JfCp,1XO2Q1UO2S5vQ1\O2Q10Q14Q10Q1JQ1JfDp,1XO2Q1UO2S5wQ1QQ1WQ1\Q4@Q5wQ1\O2O2S5xf0O2O3pB012Of0Q12f4O6Q14Q10Q5vQ1QQ1WQ1\Q4@Q5vQ1\O2O2Q12O2O3Q1_Q10Q1QQ5xQ12O2Q10Q14Q10Q1JQ1JfEp,1XO2Q1UO2S5yf0O3pB012Of0Q5xg04M_Q5xO1O6Q14Q10Q5wQ5xO3g04N@Q5yQ1\Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4JQ4MQ4PQ4Tp,2SCQ1uQ1<Q1rQ1tQ4kf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5pf0Q1vQ1wQ10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3RQ10Q2;Q3SO3S5zQ2CQ2=O4Q2>O7S5{Q2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3YQ2CQ2iQ10Q3uQ3SO3S5|O4Q2>O7O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126Q10Q10Q11Q4:f0O2Q11Q12Q1JQ1Jf1f2O2Q1UO2O2pB1000pB1125pB1126f0p,1XfVfKO3pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AQ1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4JQ4MQ4PQ4Tp,2SCQ1uQ1<Q1rQ1tQ1EQ12Q1\O2S5}f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5}f0Q1vQ1wp-0p-0Q10Q10Q10Q10Q2WQ1zQ2XQ2YQ10Q3<Q10Q3>Q3<Q10Q3JQ2aO3O3Q2YQ10Q3<Q10Q2aQ2bO3Q2YQ10Q3<Q10Q3>Q3JO3Q5OO3O3O3Q2cO2Q1yQ1zO1O3Q1{Q1zO1Q1|Q10Q1|Q10Q20Q10O1f2Q3NO4f1Q1|Q10Q20Q10O1f4Q3OO4O4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q5`Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q3]Q3mO7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2BQ24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q31Q2CQ2;O4Q2>O7Q3nO7Q2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3YQ2<Q5SO4Q2>O7O8O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB012DpB0127pB012Gp-0p-0Q10Q10Q10Q10Q11Q1Qf3Q1UO2S5~f2O2Q1<Q5Vf5O2Q1<Q3qf7O2Q1EQ12Q1WQ1[f3O2S60O2pB1000pB1000pB1000pB1125pB1126pB112CpB112DpB1127pB112Gf0Q3aQ1Bp,1XfVp,3cntp,3szcfKfQp,3CNTO9pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AO4Q11Q12Q4@Q5yQ1\O2O2g04>9Q4@Q5sQ1\O2S61Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4HQ4OQ1\O2Q4QQ4KQ11Q12Q4;Q4RQ1\O2O2pB1000pB1000Q4NQ4LQ1\O2Q4_Q4KQ11Q12Q4@Q4`Q1\O2O2pB1000pB1000p,2SCQ1uQ1<Q1rQ1tQ1<Q4eQ11Q4dp,3cntO2O2f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ1<Q11Q12Q4@Q5nQ1\O2S62O2Q11Q62p,3cntO2O2f0Q1vQ1wQ10Q10Q1yQ1zO1Q1{Q1zO1Q21Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q3YQ2CQ2=O4Q2>O7S63Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q2DQ2@Q26O1Q2BQ24Q10O1Q25Q26Q26Q27Q63Q2DO7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126Q10Q10Q1OQ2KQ1<Q13Q46O2pB1000pB1000pB1125pB1126f0p,3cntQ4@Q5]Q1\O2fAfEO4pB2128pB0129pB012:f1f0O2n2001000010121000000pB212;pB012<pB012=f1f0O2n2001000010121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AO2Q14Q15Q16Q1aQ1QQ1VQ1WQ61Q1\O2O2O2Q3xQ12O1O3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pQ4^Q4aQ4bQ4fp,2SCQ1uQ1<Q1rQ1tQ14Q10fOQ1QQ1VQ1WQ4@Q4lQ1\O2Q1\O2O2O3f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ14Q10fTQ1QQ1VQ1WQ5qQ1\O2O2O3f0Q1vQ1wQ10Q10Q10Q10Q2WQ1zQ2XQ2YQ10Q2ZQ10Q2]Q3JO3Q2bO3Q2cO2Q1yQ1zO1O3Q1{Q1zO1Q1|Q10Q1|Q10Q3Of2Q20Q10O1O4f1Q3NO4Q22Q10O1Q23Q24Q10O1Q25Q26Q26Q27Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q5|Q2hQ3UQ10Q3UQ10Q3WQ2:Q10Q1XO2O3S64Q5;O3O4Q2>O7Q2@Q26O1Q23Q24Q10O1Q25Q26Q26Q27Q5{Q2@Q26O1Q28Q24Q10O1Q25Q26Q26Q27Q29Q10Q2=Q2hQ3RQ10Q5zQ3UQ10Q5;Q64O3O3O4Q2>O7O8O8Q2GQ2JpB2122pB2123pB2124pB0125pB0126pB012CpB012DQ10Q10Q10Q10Q14Q10Q1JQ1Jf0f1O2Q1UO2Q1WQ60f2O2O3Q5uQ14Q10f2Q1QQ5~Q1Wf4Q1WQ1[f5O2O2O2O3pB1000pB1000pB1125pB1126pB112CpB112Df0p,3szcQ4@Q5\Q1\O2p,1XfXfCfMO6pB2128pB0129pB012:f1f0O2n2001000010121000000pB212;pB012<pB012=f1f0O2n2001000010121000000pB212;pB212XpB212YpB212>pB212?pB212@pB212AQ14Q10fGQ1QQ1VQ1WQ4@Q5fQ1\O2Q1\O2O2O3Q3yQ10Q1QQ1VQ1WQ4@Q5hQ1\O2Q1\O2O2Q10Q14Q15Q3zQ3xQ12O1O3pB012Of1fHf0O6Q14Q15Q16Q1afHO2Q3xQ12O1O3Q1_Q15Q16Q1afIO2Q15Q14Q15f0Q1;fIO1O3pB0121f=Q3xQ12O1f0O6Q14Q15Q3xQ12O1Q1;fHO1O3Q1_Q15Q3xQ12O1Q3|Q3}Q1;fIO1f0O6Q2LQ3~pB212=pB212Li2a2HzpB212apB212=pB212ai2b2QPpB212bi2c2DMpB212cpB212cpB212cO2i2d2QSpB012df0O1n200112T01021112U1112UpB212TpB012[f0O1Q1IQ4?O1Q1_Q15Q16Q1af?O2Q15Q14Q15f0Q1;f?O1O3pB0121f3Q16Q1Hf?O2S65Q2Qf?Q2Rf?O1Q1FQ14Q10f@Q1LO3Q1FQ2vQ2{O2Q2Lf0Q14Q10fAQ1LO3Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wQ4VQ4Xf0Q2Lp,1XfQf?fIO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bf0O1Q1FQ14Q10fAQ2TO3Q1FQ2|Q2~O2O2Q1FQ14Q10fBQ2TO3Q1FQ30Q34O2Q2Lf0Q4EQ1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wQ4gQ4hf0Q2Lp,1XfSf?fKO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bf0O1Q4GQ1FQ4YQ4[Q2Lf0Q4\Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ2Lf0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ2Lf0Q1vQ1wQ4mQ4nf0Q2Lp,1XfUf?fMO5pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212ApB012Bf0O1Q4]Q1NQ10Q4jQ2Lf0Q10Q4oQ1<Q38Q14Q10fJQ39O3Q2Lf0Q3:Q14Q10fMQ3;O3f?Q3yQ10Q4pQ10Q1OQ14Q15Q4qQ1;fOO1O3Q4rQ4sQ1IQ4tO1Q14Q10Q4;Q4uQ1\O2Q12O3i2e2M1pB112epB112\pB112]S66pB112LpB112^pB012_Q4wQ14Q15Q4yQ1;fNO1O3Q4zQ4{Q1IQ4|O1Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ14Q10Q53Q54O3f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ14Q10Q1WfEQ1\O2S67Q1JQ1JQ1QQ1VQ67O2p,1XO2Q1UO2O3f0Q1vQ1wQ5<Q5>f0p,1Xp,3szcfIO3pB2128pB0129pB012:f1f0O2n2001000010121000000pB212;pB012<pB012=f1f0O2n2001000010121000000pB212;pB212>pB212?pB212@pB212AQ14Q10Q4}Q4~O3Q1_Q10Q5@Q10Q14Q10Q4;f0Q1\O2Q12O3pB012Og01YGf;Q1\O2Q5Af0O6pB212=pB012epB012\pB012]S68pB012LpB012^fNf0fKfBfFfCf?O;O1pB012BpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2n200100000012112K000pB012=f0O1n200100000021100011000pB012=f0O1n201100000021100011000pB012=f0O1n201100000021100011000pB012=Q1IQ2Rf?O1O1eO2O6Q14Q15Q65Q1;f>O1O3Q3dQ14Q15Q16Q1Hf@O2Q1;f?O1O3Q1<Q1IQ1<Q11Q1Lf@O2Q1Ef@p,1XO2O2O1S69Q1IQ2zO1S6:O2f0Q3dQ69Q6:Q1hQ1gQ1lQ1kQ1nQ1mQ1qQ1pp,2SCQ1uQ1<Q1rQ1tQ1IQ1<Q11Q1LfFO2Q1EfFp,1XO2O2O1f0Q1rQ1tp,1JQ1xQ1<Q1vQ1wQ5if0Q1vQ1wQ5jQ5kf0Q11Q1LfOO2fOp,1XfGO4pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB012<pB012=f1f0O2n2001000000121000000pB212;pB212>pB212?pB212@pB212AQ2zQ1NQ10Q2}Q2Lf0Q10Q35Q1<Q38Q14Q10fEQ39O3Q2Lf0Q3:Q14Q10fHQ3;O3f:Q3yQ10Q4pQ10Q1OQ14Q15Q5lQ1;fJO1O3Q66pB112LpB112^pB012_Q4wQ14Q15Q5mQ1;fIO1O3Q68pB012LpB012^fIf0fFf9fAf>f:O;O1pB012BpB012Jf1f0O2n2001000000121000000pB012=pB0120f1f0O2n200100000012112K000pB012=Q6:eO4O4pB212LpB012ef0O1i2f1nn200112T01021112Q1112fpB212TpB212LO3pB012\f0O1n200112T01021112U1112UpB212TpB012]f0O1n200112T01021112U1112UpB212Ti2g3SZRpB212gpB012LpB012^i2h<CEIL_RANGE__pB212hi2i1hpB012ipB012_o").
Qed.

Lemma ntF_shadow_other q : q <> fst b -> get_shadow stF q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold stF. rewrite (smg_shadow_other nt_stT sc cnt (cnt - 1) mm p q) by exact NE. apply ntT_shadow_other. exact NE.
Qed.
End NEST.
End WithCeiling0.
End ASlot_M5P.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS.MallocNat OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocFacts_AS OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.Malloc_fp.ASlot_W1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_W9 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W12 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W13 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W14 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_W18 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_I OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M0 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M4P OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M4 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.ASlot_M5D.ASlot_M5P.
Import ListNotations.
Open Scope Z_scope.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma slot_ok_N st g b r idx n N :
  slot_ok st g b r idx n -> get_stride (get_meta_rec st g) = N + 4 -> 0 <= N -> slot_ok st g b r idx N.
Proof. ltac2:(KReplay.run1 (kr_t_ASlot_M5D ()) [] "p%1p%2p%3p'2g04Nag00D0S10Q10g024`S11g00N_S12Q12Q12g0000p,4CE__O1g001Vp,4CE__O1g01kgS13f7f6f5f4f3f2O6g00NES14Q12g0040S15g009:S16f8f7O2O1g00K6S17f2g00?3S18g00R4S19Q19g00?QS1:O1O1S1;O1S1<O2S1=O3g00TcS1>g003RS1?f3O2Q13f:f9f8f7f6f5Q13f;f:f9f8f7f5O6f2Q14g0223g023IQ16fRfQO2O1g00CNS1@Q10fPO2O3Q14g01<6S1AQ11O1g01=8S1Bg01=LS1CQ11g01=jS1DQ1Cg01>\S1Eg01?oS1FQ11O4g01@kS1GQ1CQ1EQ1FQ11O4g01AdS1HQ1CQ12fQO3g026:fSO1O6Q1@Q11fPO2O3Q14g03VMg03WffQO1g03Y>O3Q1>Q1?g01BAS1IQ1CQ12fSO3O2Q14Q12g00Q7S1JQ1IQ1CQ12fTO3Q18Q19Q19Q1;O1O1S1KO1S1LO2Q1?O3g00V?S1MQ1>Q1?fSO2Q1>fSg00mbS1NQ16fWfVO2O1O2O2g0036S1OQ1NQ16fXfWO2O1Q18Q19Q1KO1S1PO1S1QO2Q1>Q17Q17Q1IQ1CQ12fWO3Q1LO2g00jSS1RQ15Q16fYfXO2S1SO1Q17Q1NQ1SO1Q18Q1:O1O2O2O2g01U=g01P_fVO1O1O2Q1>Q1LQ15Q16fZfYO2O1O2Q14Q12Q1JQ15Q16f[fZO2O1Q1LO2Q1?O3Q1Og00AVS1TQ1TQ15Q16f\f[O2O1Q1<O2fWO2g00QWS1UQ18Q19Q1:O1O1S1VQ18g00RYS1WQ1WQ1WQ1WQ1:O1O1S1XO1O1S1YO1S1ZO2S1[O2Q1>Q1?fXO2Q1>Q17fYQ1<O2Q15Q16f^f]O2O1O2g01<XS1\Q1CQ12O2S1]g02:IS1^Q14Q1AQ1^O1Q1BQ1]Q1^Q1DQ10g01>>Q1CQ1EQ12g01?5S1_O4S1`g01?NQ1CQ1EQ1FQ12Q1_g01@MO6S1aQ1^O4Q1GQ10Q1`Q1aQ1^O4f1g02;afaO1O6Q1@Q1^f0O2O3Q14Q1CQ1HQ1CQ12f2O3Q1HQ1CQ12f`O3S1bO3g01G\S1cQ1>Q17Q1IQ1CQ12f3O3S1dQ18Q1WQ1;O1O1O2Q1TQ17Q17Q1IQ1CQ12faO3Q1LO2Q1RQ15Q16fcfbO2O1S1ef_O2O2S1fQ1<O2O2Q1>Q1TQ17Q1fQ1eO2Q1<O2Q1dO2O2pB1000pB1000i202ghpB1120i212b'pB1121Q14g02T>S1gg02UYS1hg02W4S1if`Q1HQ1CQ12f^O3O2Q1TQ17Q17Q1IQ1CQ12f^O3Q1LO2Q1RQ15Q16f`f_O2O1f\O2O2Q1<O2O2g02XPS1jQ1?O1O3Q12Q1>Q1?f0O2S1kQ1>Q17Q17Q1RQ1Lf1O2S1lf^O2Q1<O2Q1eO2Q1Og02]`Q17Q1RQ15Q16fdfcO2S1mO1f`O2Q1RQ1Lf2O2O2Q1LO2Q18Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1PO1O1O1O1O1O1O1O1O1O1O1O1O2pB1000pB1000i223offpB1122Q14Q1AQ1\Q10Q12O2S1nO1Q1BQ1]Q1nQ1DQ10Q1`Q1aQ1nO4Q1GQ10Q1`Q1aQ1nO4g01ADS1oQ1CQ12Q1bQ17Q17Q1IQ1CQ12f`O3Q1LO2Q1RQ15Q16fbfaO2O1f^O2O2O4g01B^fbO1O6Q1@Q1nQ1oQ10Q12faf^O4O2O3g01R6fcfbO2Q1MQ1>Q1?g01OFQ1mO1S1pO2Q1OQ1pQ1UQ1VQ1QO2S1qO2O2Q1MQ1>Q1?g02e:Q16fefdO2O1S1rO2Q1OQ1rQ1qO2O2Q1MQ1>Q1?g02fSQ16fffeO2O1S1sO2Q1OQ1sQ1VO2O2Q1MQ1>Q1?g00o>S1tQ16fgffO2O1S1uO2Q1OQ1uQ1UQ1VQ18Q19Q19Q19Q1WQ19Q1:O1O1O1O1O1O1S1vO2S1wO2O2Q1cQ1MQ1>Q1?g010XQ16fhfgO2S1xO1S1yO2Q1OQ1yQ18Q19Q19Q19Q19Q1WQ1:O1O1O1O1O1O1O2O2Q1MQ14Q12Q1yQ18Q1WQ1YO1O1O3Q1MQ14Q12Q1NQ1xO1Q1?O3Q1OQ1?Q1tQ1xO1O2O2O2O2g02hSQ16fifhO2O1Q12Q1MQ1>Q17Q17Q1IQ1CQ12fiO3S1zQ1LO2Q1RQ15Q16fkfjO2O1S1{fgO2O2S1|f0O2Q1Of0Q1TQ17Q1|Q1{O2Q1<O2O2O2Q14Q1gQ1hQ1iflQ1HQ1CQ12fjO3O2f1O2Q1jQ1?O1O3pB1000i231opB1123pB1000g020SfjfifhfgfffdfGfFfEfDfCfBfAf@f?f>g03h5S1}Q1IQ1CQ12fhO3Q1LfDO3S1~Q1>Q1?Q1LO2S20Q1>Q1?Q1JQ1zQ1LO2O2pB1000S21g00T;S22Q1VQ1QO2S23Q1OQ1?Q1VO2S24Q1>Q1?Q1QO2Q1OQ1?Q1qO2pB1000S25pB1000S26Q1>Q1?Q1VO2S27g00U?S28g00U[S29Q1VQ1Qf1O3pB0000i242HapB0124S2:Q27Q28Q1>Q1?Q1qO2pB1000pB1124S2;Q22Q1VQ1vO2S2<Q24Q1>Q1?Q1vO2Q1OQ1?Q1wO2pB1000S2=pB1000S2>Q27Q28Q29Q1VQ1vf1O3pB0000pB0124S2?Q27Q28Q1>Q1?Q1wO2pB1000pB1124S2@Q1}Q15Q16fofnO2O1S2AQ1LO2S2BQ1>Q1?Q2AO2Q20Q1>Q1?Q1JQ15Q16fqfpO2O1Q1LO2O2pB1000pB1000S2CQ22Q1VQ1ZO2S2DQ24Q1>Q1?Q1ZO2Q1OQ1?Q1[O2pB1000S2EpB1000S2FQ27Q28Q29Q1VQ1Zf1O3pB0000pB0124S2GQ27Q28Q1>Q1?Q1[O2pB1000pB1124S2Hf1g00S>S2Ig00VZg00W@Q1?Q1VO2O2Q24eS2JO1S2KQ2Ef5Q2JO1S2LQ2=f8Q2JO1S2MQ25Q12Q12g00WaS2Ng00XAS2OO1g00XmS2PQ2OO1g01aKS2QQ12g00YMS2RQ12f2O2f1g00h@S2SQ12O1O4S2Tg00YkS2UQ12O1g00ZIS2Vg00ZmS2WQ12O1g00[XS2Xg00\7S2YQ2Yg00\WS2Zg00][S2[Q2WQ12O1Q2XQ2YQ2YQ2Zg00^?S2\Q12g00`4S2]Q12Q1:O2S2^g01X=S2_g01XdS2`Q12Q2]Q12Q19Q1:O1O2S2ag00^jS2bQ12Q1<O2S2cO3S2dO4g00`WS2eO7g00PUS2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12g00a7S2gQ12Q2gQ12Q2^Q2cO3Q2aO3g00aZg00bAQ12Q2bQ12Q1VO2g00bdQ1YO1O3O4Q2eO7O8g00cBQ2WQ12O1Q2ZO2S2hg00cdf0f2Q2Ig00dVS2ig00e6S2jO2Q14Q2ig00eVf0f2O2Q2jO3dg00fBQ12Q1?f1O3O4S2ki254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__x2pB0129Q12Q12Q14Q12f0Q17f1Q1<O2O3Q1OQ1TQ1Tf1Q1<O2f2O2Q1[O2pB1000pB1128pB1129f0fpQ15Q16fvfuO2O1S2lfmO3i2:7__arithpB212:i2;7__sat38pB212;i2<7__sat36pB212<i2=7__sat33pB212=i2>7__sat32pB212>pB212=i2?7__sat34pB212?i2@7__sat35pB212@pB212<i2A7__sat37pB212ApB212;i2B7__sat39pB212Bf`Q1~Q21Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2BQ2CQ2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q12g01[[S2mQ2Og01\;S2ng01\gS2oQ12g01]PQ12g01^9Q12g01^ZQ1:O1O2g01_8S2pQ12g01_aS2qQ2qg01`@S2rO1O1S2sO2S2tO3Q2pQ12Q2rO2S2uO3g01`_S2vO2Q2NQ2OO1O3Q2PQ2OO1Q2TQ2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2aQ2_Q2`Q12Q2^Q2cO3S2wO4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2bQ12Q1LO2S2xg00_MS2yQ2aO4Q2eO7Q2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2wQ2yQ2aO4Q2eO7O8O8Q2hQ2kpB2125pB2126pB2127pB0128pB0129Q12Q12Q14Q12f1Q17f0Q1<O2O3Q1>Q1Lf2O2Q1>Q1=f3O2pB1000pB1000pB1128pB1129f0Q2lfpfmfKO4pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212Bf:f9Q12Q1kQ1>Q17Q17Q1lffO2Q1<O2Q15Q16flfkO2O1O2f;f2Q1}Q1IQ1CQ12fkO3Q1LfGO3S2zQ20Q1>Q1?Q1JQ1IQ1CQ12flO3Q1LO2O2pB1000S2{Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q1}Q15Q16frfqO2O1S2|Q1LO2S2}Q1>Q1?Q2|O2Q20Q1>Q1?Q1JQ15Q16ftfsO2O1Q1LO2O2pB1000pB1000S2~Q2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q2NQ2OO1Q2PQ2OO1Q2RQ12f1O2Q2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2bQ12Q1?O2Q2yQ2^O4Q2eO7S30Q2fQ2YO1Q30O8Q2hQ2kpB2125pB2126pB2127pB0128Q12Q1kQ1>Q1?f1O2pB1000pB1128f0f>f=O2pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212BQ2zQ2{Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2}Q2~Q2DQ2FQ2GQ2HQ2KQ2EQ2LQ2=Q2MQ25Q12Q12Q12Q12Q2mQ2OQ2nQ2oQ12Q2pQ12Q2qQ2qQ2sO1S31O1O2Q2oQ12Q2pQ12Q31O2Q2oQ12Q2tQ2uO3O3O3Q2vO2Q2NQ2OO1O3Q2PQ2OO1Q2QQ12Q2QQ12Q2SQ12O1f2Q2QQ12Q2SQ12O1f4Q2RQ12f4O2O4O4f1Q2RQ12f3O2O4Q2UQ12O1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2`Q12Q2`Q12g01W7Q12Q2xQ2^O3S32Q2]Q12Q19Q1XO1O2S33O3Q2cO3Q2yQ2]Q12Q1WQ1:O1O2S34O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q34Q2_Q2`Q12Q33Q2cO3O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2dQ2yQ34O4Q2eO7Q2fQ2YO1Q2VQ2WQ12O1Q2XQ2YQ2YQ2ZQ2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2xQ2yQ34O4Q2eO7Q2fQ2YO1Q2[Q2WQ12O1Q2XQ2YQ2YQ2ZQ2\Q12Q2`Q12Q2`Q12Q32Q2aO3Q2cO3Q2yQ34O4Q2eO7O8O8O8O8Q2hQ2kpB2125pB2126pB2127pB0128pB0129i2C4__x3pB012Ci2D4__x4pB012DQ12Q12Q12Q12Q1>Q17Q17Q1RQ1Lf0O2f3O2Q1<O2f2O2Q14Q12f3Q17f4Q1<O2O3Q1>Q17f3Q1<O2f4O2Q1>Q1Lf5O2Q1>Q17Q17Q1RQ1Lf4O2f5O2Q1<O2f6O2pB1000pB1000pB1000pB1000pB1128pB1129pB112CpB112Df0fsQ15Q16fyfxO2O1ftf>f<fpfJfNO8pB212:pB212;pB212<pB212=pB212>pB212=pB212?pB212@pB212<pB212ApB212;pB212BO3i2E2OFpB012Ei2F2O0pB012FpB0122f7f6f5f4f3f2f1f0ONi2G5so_azpB012Gi2H5so_scpB012Hi2I9so_maplenpB012Ii2J;so_freeablepB012Ji2K8so_freedpB012Ki2L8so_availpB012Li2M8so_mslotpB012Mi2N7so_slotpB012Ni2O6so_q16pB012Oi2P7so_hdr0pB012Pi2Q8so_nogrppB012Qi2R6so_fitpB012Ri2S4so_npB012Si2T6so_s31pB012Ti2U7so_smodpB012Ui2V6so_s16pB012Vi2W7so_spanpB012Wi2X5so_lipB012Xi2Y6so_idxpB012Yi2Z6so_b16pB012Zi2[5so_b0pB012[i2\7so_kindpB012\i2]6so_regpB012]i2^6so_mempB012^fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OHn600000010000001H112^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12Gi2_2N0pB012_i2`3STRpB012`i2a2SOpB012ai2b<CEIL_RANGE__pB212bi2c1NpB012ci2d1npB012di2e3idxpB012ei2f1rpB012fi2g1bpB012gi2h1gpB012hi2i2stpB012io").
Qed.

Lemma outside_app' W1 W2 a : outside (W1 ++ W2) a <-> outside W1 a /\ outside W2 a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction W1 as [|[lo hi] W1 IH]; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma arith_prog_dec a c s n : 0 < s ->
  (exists j, 0 <= j <= n /\ a = c + s * j) \/ (forall j, 0 <= j <= n -> a <> c + s * j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hs. destruct (Z.eq_dec ((a - c) mod s) 0) as [M0|M1].
  - pose proof (Z.div_mod (a - c) s ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
    destruct (Z_le_dec 0 ((a - c) / s)) as [L0|L0]; [destruct (Z_le_dec ((a - c) / s) n) as [L1|L1]|].
    + left. exists ((a - c) / s). split; [lia|]. lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
  - right. intros j Hj E. apply M1. subst a. replace (c + s * j - c) with (j * s) by lia. apply Z_mod_mult.
Qed.

Lemma meta_slot_mono stA stB g :
  (forall a, is_Some ((s_areas stA) !! a) -> is_Some ((s_areas stB) !! a)) -> meta_slot stA g -> meta_slot stB g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HA (ar & arr & kk & Ha & Hk & E). destruct (HA ar ltac:(rewrite Ha; eexists; reflexivity)) as [arr' Ha'].
  exists ar, arr', kk. auto.
Qed.


Definition nreq (sc cnt1 : Z) : Z := UNIT + cnt1 * (UNIT * size_class sc) - IB.
Definition ncls (sc cnt1 : Z) : Z := size_to_class (nreq sc cnt1).

Lemma nest_class sc (SC : 0 <= sc < 48) cnt1 : 1 <= cnt1 <= 32 -> size_class sc * UNIT * cnt1 + UNIT <= 2048 ->
  nreq sc cnt1 = size_class sc * 16 * cnt1 + 12 /\ 0 <= ncls sc cnt1 <= 26 /\ 16 * size_class sc * cnt1 + 16 <= UNIT * size_class (ncls sc cnt1)
  /\ sc < ncls sc cnt1 /\ 0 <= nreq sc cnt1 < 2^32 /\ nreq sc cnt1 + 4 <= 16 * size_class (ncls sc cnt1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C1 SM. pose proof (size_class_range sc SC) as SZR.
  assert (E : nreq sc cnt1 = size_class sc * 16 * cnt1 + 12) by (unfold nreq, UNIT, IB; lia).
  assert (QR : 1 <= size_class sc * cnt1 <= 127) by (unfold UNIT in SM; nia).
  pose proof (stc_q_eq (size_class sc) cnt1 SZR C1 ltac:(unfold UNIT in SM; lia)) as EJ.
  assert (EJ' : ncls sc cnt1 = stc_q (size_class sc * cnt1)) by (unfold ncls; rewrite E; exact EJ).
  destruct (nest_class_props (size_class sc * cnt1) QR) as [J1 J2]. rewrite <- EJ' in J1, J2.
  split; [exact E|]. split; [exact J1|]. split; [unfold UNIT; nia|].
  split.
  { destruct (Z_lt_le_dec sc (ncls sc cnt1)) as [L|GE]; [exact L|]. exfalso.
    destruct (Z.eq_dec (ncls sc cnt1) sc) as [EQ|NE]; [rewrite EQ in J2; nia|].
    pose proof (size_class_mono (ncls sc cnt1) sc ltac:(lia) ltac:(lia)). nia. }
  split; [lia|]. nia.
Qed.


Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.

End LEVEL.
End WithCeiling0.
