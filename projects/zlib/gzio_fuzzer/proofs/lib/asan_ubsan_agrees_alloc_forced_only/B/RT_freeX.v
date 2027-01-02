(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_freeX.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 14 of its 211 lines of code are new or changed and 14 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_freeX.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_qenqueue_M R_qenqueue_MF R_asan_free R_prim_kit R_refill RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2 RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeE RT_freeH RT_freeI RT_freeJ RT_freeK RT_freeL RT_freeM RT_freeS RT_freeT RT_freeU RT_freeW RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_count.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeX () := "C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC5ARocqVerifyHarness?AgentSubmission1B8RT_state5batchC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC46Stdlib5Lists4List6nth_okC46Stdlib5Lists4List8map_consC5ARocqVerifyHarness?AgentSubmission1B8RT_freeT;pend_room_eK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C5ARocqVerifyHarness?AgentSubmission1B;RT_refillwf:refill_wf0K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01c5ARocqVerifyHarness?AgentSubmission1B8RT_freeX7mx_roomC5ARocqVerifyHarness?AgentSubmission1B8RT_freeT=pend_refill_eC5ARocqVerifyHarness?AgentSubmission1B8RT_state2prC5ARocqVerifyHarness?AgentSubmission1B=RT_refillstmt9refill_caC5ARocqVerifyHarness?AgentSubmission1B8RT_state2caC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z8eqb_reflC5ARocqVerifyHarness?AgentSubmission1B=RT_refillstmt8refillΣC5ARocqVerifyHarness?AgentSubmission1B8RT_state2qlI47Corelib4Init9Datatypes4prod00C5ARocqVerifyHarness?AgentSubmission1B8RT_state3layC5ARocqVerifyHarness?AgentSubmission1B8RT_state4l_SBC5ARocqVerifyHarness?AgentSubmission1B8RT_state6p_abegK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes6lengthK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2or00C47Corelib4Init9Datatypes3fstK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List9in_or_appC46Stdlib5Lists4List7map_appC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List2InI47Corelib4Init9Datatypes3nat00I5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst00K5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst01K5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst04K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission1B8RT_state7l_ACEILC5ARocqVerifyHarness?AgentSubmission1B8RT_state4liveC5ARocqVerifyHarness?AgentSubmission1B8RT_state6framesC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7rt_presC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA2:icpt_frameK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1B8RT_state3l_TC45stdpp9bitvector;definitions7Z_to_bvC5ARocqVerifyHarness?AgentSubmission1B6R_qput:qput_frameK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01C5ARocqVerifyHarness?AgentSubmission1B<RT_freestate4ARTcC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass9ClassSizeC56Stdlib6ZArith6BinInt1Z3mulC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit3W_RC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchC5ARocqVerifyHarness?AgentSubmission1B8RT_state6rt_wf0C5ARocqVerifyHarness?AgentSubmission1B8RT_freeS6pend_eC5ARocqVerifyHarness?AgentSubmission1B7RT_geo0:geo_of_wf0C5ARocqVerifyHarness?AgentSubmission1B7RT_geo06geo_okC5ARocqVerifyHarness?AgentSubmission1B8RT_freeL5ng_jBK47Corelib4Init9Datatypes6option01C5ARocqVerifyHarness?AgentSubmission1B8RT_freeC6se_geoC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_PRBC56Stdlib6ZArith6BinInt1Z3powC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs2rbC5ARocqVerifyHarness?AgentSubmission1B8RT_freeI7enq_newC5ARocqVerifyHarness?AgentSubmission1B8RT_freeG8enq_postC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs7pc_addrC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs6cacheTC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs7qcacheTC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC7se_disjC5ARocqVerifyHarness?AgentSubmission1B7RT_geo05g_prbC5ARocqVerifyHarness?AgentSubmission1B8RT_state7qent_okC5ARocqVerifyHarness?AgentSubmission1B8RT_state5qentsC47Corelib4Init5Logic3notK5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst03C5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass7rz_sizeC56Stdlib6ZArith6BinInt1Z3subC5ARocqVerifyHarness?AgentSubmission1B8RT_state3secC5ARocqVerifyHarness?AgentSubmission1B8RT_state6s_quarC5ARocqVerifyHarness?AgentSubmission1B8RT_state4s_mbC5ARocqVerifyHarness?AgentSubmission1B8RT_state3s_nC5ARocqVerifyHarness?AgentSubmission1B8RT_freeU4pe_nC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit6rz_geoC5ARocqVerifyHarness?AgentSubmission3Lib5Frame=disjoint_fromC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit7rz_shadC5ARocqVerifyHarness?AgentSubmission1A6Shadow4shadK46Stdlib9micromega7EnvRing5PExpr05C5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs6RIS_ofC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs5rinfoC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC46Stdlib9micromega;ZifyClasses;rew_iff_revC5ARocqVerifyHarness?AgentSubmission3Lib5FrameBrw_cells_transportC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_PABC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_TCXC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_DTVC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_FSBC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_DNBC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_SSBC5ARocqVerifyHarness?AgentSubmission1B8RT_state>startup_grantsC5ARocqVerifyHarness?AgentSubmission1B7RT_geo07g_grantC5ARocqVerifyHarness?AgentSubmission1B8RT_state8grant_okC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:consts_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep8prim_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep9cache_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep9chunk_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep7sec_repC5ARocqVerifyHarness?AgentSubmission1B8RT_state3depC5ARocqVerifyHarness?AgentSubmission1B8RT_state9rtA_allowC5ARocqVerifyHarness?AgentSubmission1B6RT_rep8quar_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep7vis_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep7dep_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6fs_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6ia_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:shadow_repC5ARocqVerifyHarness?AgentSubmission1B8RT_freeU9new_wfx_eC5ARocqVerifyHarness?AgentSubmission1B;RT_freestmt6rt_wfxC5ARocqVerifyHarness?AgentSubmission1B8RT_state8rt_countC5ARocqVerifyHarness?AgentSubmission1B8RT_freeF8qwf_ql_xC5ARocqVerifyHarness?AgentSubmission1B;R_quar_defs3qwfC5ARocqVerifyHarness?AgentSubmission1B8RT_state9layout_okC5ARocqVerifyHarness?AgentSubmission1B8RT_state7regs_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state7live_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state6sec_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state7quar_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state5fs_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state9budget_wfC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs8depot_okC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs3d_nC56Stdlib6ZArith6BinInt1Z2ltC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs5d_totC5ARocqVerifyHarness?AgentSubmission1B8RT_state7dep_invC5ARocqVerifyHarness?AgentSubmission1B8RT_state6qbytesC5ARocqVerifyHarness?AgentSubmission1B8RT_state2qgI47Corelib5Lists7ListDef6Forall00I35stdpp4base5NoDup00C47Corelib4Init9Datatypes3sndI47Corelib4Init5Peano2le00C5ARocqVerifyHarness?AgentSubmission1B;R_quar_defs6qbytesC5ARocqVerifyHarness?AgentSubmission1B8RT_freeD9qbytes_eqC5ARocqVerifyHarness?AgentSubmission1B8RT_state7ca_initC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:pclass_repC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass8MaxCountC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs8pc_cellsC47Corelib5Lists7ListDef6firstnC5ARocqVerifyHarness?AgentSubmission1B6RT_rep3cpwC47Corelib4Init5Logic9False_indC5ARocqVerifyHarness?AgentSubmission1B8RT_freeJ8fl_hit_wC47Corelib4Init3Nat3subC46Stdlib5Lists4List9nth_errorC46Stdlib5Lists4List4lastC46Stdlib5Lists4List9last_lastC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith4Znat5Nat2Z2idC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs:chunk_addrC5ARocqVerifyHarness?AgentSubmission1B8RT_freeJ;fl_hit_addrC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass>MaxCount_rangeC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs:inst_cellsC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs9mm_gcellsC5ARocqVerifyHarness?AgentSubmission1B8R_thread<thread_cellsC5ARocqVerifyHarness?AgentSubmission1B5R_m2s9m2s_cellsC5ARocqVerifyHarness?AgentSubmission1B8R_poison8ps_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_topC5ARocqVerifyHarness?AgentSubmission1B<R_qenqueue_N:qnew_cellsC5ARocqVerifyHarness?AgentSubmission1B8R_leaves;stack_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface=client_constsC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:icells_repK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell04K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell02K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03C47Corelib4Init5Logic5proj1C5ARocqVerifyHarness?AgentSubmission3Lib5Frame9stk_splitC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA2<fl_c8_of_stkC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6pchunkC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6schunkC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs<pshadow_idleK47Corelib4Init7Decimal4uint04K47Corelib4Init7Decimal4uint0;K47Corelib4Init7Decimal4uint03K47Corelib4Init7Decimal4uint0:K47Corelib4Init6Number4uint01C47Corelib4Init3Nat;of_num_uintC5ARocqVerifyHarness?AgentSubmission1B8RT_freeJ<fl_CB_of_stkC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs;cstat_allocC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit7rwc_appC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC5ARocqVerifyHarness?AgentSubmission1B<R_qenqueue_N:qnew_afterC5ARocqVerifyHarness?AgentSubmission1B:R_qenqueue9qenq_postC5ARocqVerifyHarness?AgentSubmission3Lib6MState2MSC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs:qcache_repC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideI46Stdlib;setoid_ring<Ring_polynom5PExpr00K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03C56Stdlib6ZArith6BinInt1Z4to_NK46Stdlib;setoid_ring<Ring_polynom5PExpr09K46Stdlib;setoid_ring<Ring_polynom5PExpr05I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C56Stdlib6ZArith6BinInt1Z7mod_mulC5ARocqVerifyHarness?AgentSubmission1B;R_quar_defs3r24K46Stdlib9micromega7EnvRing5PExpr04C5ARocqVerifyHarness?AgentSubmission1B<R_qenqueue_MFqenq_miss_B_empty_specC5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit;all_coveredC5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit>sub_fp_coveredC5ARocqVerifyHarness?AgentSubmission1B8RT_freeJ@qenq_post_weakenC5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_monoC46Stdlib5Lists4List9app_assocC5ARocqVerifyHarness?AgentSubmission1B=R_qenqueue_MFEqenq_miss_B_full_specC5ARocqVerifyHarness?AgentSubmission3Lib6MState6ret_pcC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC3W_EC5ARocqVerifyHarness?AgentSubmission3Lib5Frame6sub_fpC46Stdlib9micromega;ZifyClasses5mkrelC5ARocqVerifyHarness?AgentSubmission1B8RT_freeJ?firstn_snoc_mapK47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission1B8RT_iface7aclientC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit6rz_imgC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit8rz_grantC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit7rz_slotC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit;rz_shad_appC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit9rz_secmapC5ARocqVerifyHarness?AgentSubmission1B8RT_rfkit8rz_stackC46Stdlib5Lists4List=Forall_forallC5ARocqVerifyHarness?AgentSubmission1B8RT_state6s_ubegC5ARocqVerifyHarness?AgentSubmission1B8RT_state6p_ubegC46Stdlib5Lists4List<In_nth_errorC5ARocqVerifyHarness?AgentSubmission1B8RT_iface=client_staticC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7in_liveC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9in_fframeC5ARocqVerifyHarness?AgentSubmission1B8RT_iface@in_fframe_shadowC5ARocqVerifyHarness?AgentSubmission1B7RT_fkit9kv_clientC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC6se_imgC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC8se_grantC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC7se_slotC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC;se_shad_appC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC9se_secmapC5ARocqVerifyHarness?AgentSubmission1B8RT_freeC8se_stackC47Corelib4Init5Logic7f_equalK5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst02C5ARocqVerifyHarness?AgentSubmission1B8RT_freeF:enq_ret_stC5ARocqVerifyHarness?AgentSubmission3Lib5Frame<munch_weakenC5ARocqVerifyHarness?AgentSubmission1B8RT_freeW9new_ART_gC5ARocqVerifyHarness?AgentSubmission3Lib5Frame;wmono_transC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA2Dicpt_frame_transportC46Stdlib9micromega;ZifyClasses6eq_iffC5ARocqVerifyHarness?AgentSubmission3Lib6MState;ret_pc_evenC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC5ARocqVerifyHarness?AgentSubmission1B8RT_state4r_stC5ARocqVerifyHarness?AgentSubmission3Lib4Exec3evtK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C5ARocqVerifyHarness?AgentSubmission3Lib3Arr6u32arrC5ARocqVerifyHarness?AgentSubmission3Lib4Step8ro_cellsC47Corelib4Init5Logic5proj2K46Stdlib9micromega5Tauto8GFormula07K46Stdlib;setoid_ring<Ring_polynom5PExpr07C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substC5ARocqVerifyHarness?AgentSubmission3Lib6ImageA5bsegsI5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00I5ARocqVerifyHarness?AgentSubmission1B8RT_state5secst00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK46Stdlib9micromega=RingMicromega3Op201C5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_rwC5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_roC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs7i_q_maxC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs:i_spacebegC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs:i_q_cmutexC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterI47Corelib4Init5Logic5False00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init9Datatypes4bool02C5ARocqVerifyHarness?AgentSubmission1B8RT_iface:USTACK_TOPc5ARocqVerifyHarness?AgentSubmission1B8RT_freeX6mx_wfbc5ARocqVerifyHarness?AgentSubmission1B8RT_freeX8mx_pendbc5ARocqVerifyHarness?AgentSubmission1B8RT_freeX6mx_cabc5ARocqVerifyHarness?AgentSubmission1B8RT_freeX6mx_varC5ARocqVerifyHarness?AgentSubmission1B8RT_iface8SEGTOP_AC5ARocqVerifyHarness?AgentSubmission1B6Layout@K_HIGH_SHADOW_hiC5ARocqVerifyHarness?AgentSubmission1B8RT_state8kUserCapC5ARocqVerifyHarness?AgentSubmission1A6Shadow3SHBC5ARocqVerifyHarness?AgentSubmission1B8R_thread3tpAC5ARocqVerifyHarness?AgentSubmission1B<R_qenqueue_M?qenq_refill_retC5ARocqVerifyHarness?AgentSubmission1B6Layout?K_LOW_SHADOW_loC5ARocqVerifyHarness?AgentSubmission1B8RT_state6QMAX_LC5ARocqVerifyHarness?AgentSubmission1B8RT_state6QMAX_GC5ARocqVerifyHarness?AgentSubmission1B6Layout9g_MFHooksC5ARocqVerifyHarness?AgentSubmission1B6Layout<g_asan_flagsK47Corelib4Init7Decimal4uint01C5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs;i_premappedC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs:i_q_globalI46Stdlib;setoid_ring<Ring_polynom3Mon00C5ARocqVerifyHarness?AgentSubmission3Lib5Frame3ivlI46Stdlib5Lists4List6Exists00C5ARocqVerifyHarness?AgentSubmission1B8RT_iface=CLIENT_STATICC5ARocqVerifyHarness?AgentSubmission1B8RT_iface8LIVE_MAX".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section MissG.
Variables (Σ1 : rtsA) (M n : Z) (m : mem) (jB j0 : nat) (st0 : ckst) (usp : Z).
Hypothesis HW1 : rt_wf0 Σ1.
Hypothesis HP : pend_e Σ1 M n.
Hypothesis HCA0 : ca Σ1 24 = [].
Hypothesis HPR : pot_room Σ1.
Hypothesis Hsp : l_ACEIL (lay Σ1) + 0x10000 <= usp.
#[local] Notation L := (lay Σ1).
#[local] Notation T := (l_T (lay Σ1)).
#[local] Notation SB := (l_SB (lay Σ1)).
#[local] Notation b0 := (p_abeg (l_SB (lay Σ1)) 24 j0).
#[local] Notation bB := (p_abeg (l_SB (lay Σ1)) 24 jB).
#[local] Notation Σb := (refillΣ Σ1 24).
#[local] Notation Σ2 := (enq_new (refillΣ Σ1 24) [] jB M n).
#[local] Notation W := (W_E (l_T (lay Σ1)) (p_abeg (l_SB (lay Σ1)) 24 j0) (p_abeg (l_SB (lay Σ1)) 24 jB) usp).
Hypothesis HjB : refill_ca (pr Σ1 24) 24 = [Z.of_nat jB].
Hypothesis Hj0 : nth_error (r_st (pr Σb 24)) j0 = Some st0.
Hypothesis Hvar : (j0 = jB /\ st0 = CkIdle /\ ql Σ1 = [])
  \/ (st0 = CkBatch /\ exists pre ents0, ql Σ1 = pre ++ [(p_abeg (l_SB (lay Σ1)) 24 j0, ents0)] /\ length ents0 = 1021%nat).

Lemma mx_room : refill_room Σ1 24.
Proof using HW1 HP HCA0.
ltac2:(KReplay.run1 (kr_t_RT_freeX ()) ["MissG"] "p;6p-1p10000p4p710R0p8p1000Mp4p710R1p1000jp4p710R2p8P1p1001Fp4p710R3p8p1001dp4p70R4P2p8P4P1p8P4P3p8P4P0p8p1002Yp4p7210P3p8p1003Ep4p710P2p8p1003`p4p7210P3p8g004=j60Tp,3Σ1p,1Mp,1np,3HW1p,2HPp,4HCA0E0o"). Qed.

Lemma mx_wfb : rt_wf0 Σb.
Proof using HW1 HP HCA0 HPR.
ltac2:(KReplay.run1 (kr_t_RT_freeX ()) ["MissG"] "h07__arithh14__ffh28__varmaph35__witp;1p;2p;4p;7p;3g0058j10Tg005]j12Tg006Bj13Tg006`j17Tg007@j1ETg007`j1<Tg008>j1;Tg008\j18Tg009Gj21Tg009jj44Tg00:Uj79Tg00;9j2:Tg00;[j2DTg00<5j2CTg00<aj3BTg00=;j3=Tg00=Zj4>Tg00>Lj26Tg00>hj2?Tg00?Cj7@Tg00@@j7ATf1R0g00@dR1g00ACR2P2g00AcR3f0R4g00BCFAp=5p,3Σ1g00BcR5#0R6#2#2#2#3R7g00CHR8#7%E8g00D4R8#<%;8%88R9P1P2P2P3P8%35R5,18g00DRR21187R1C4,59P8P1P2%06#0#0#3R6,18C4,59F91:93P4f2R9g00E9R3g00EYR2'D1C49=B32dg00F9==80C>b1b2b316571676'?P4b0p,3HW1p,4HCA0g00FWp,3HPRF@o"). Qed.

Lemma mx_pendb : pend_e Σb M n.
Proof using HW1 HP.
ltac2:(KReplay.run1 (kr_t_RT_freeX ()) ["MissG"] "p;5g00GNj50Tp,3Σ1p,1Mp,1np,3HW1p,2HPD0o"). Qed.

Lemma mx_cab : ca Σb 24 = [] ++ [Z.of_nat jB].
Proof using HjB.
ltac2:(KReplay.run1 (kr_t_RT_freeX ()) ["MissG"] "h01bp;1p;2p;3p;6g007@j1?Tg0058j1>Tg005]j10Tg006Bj13Tg00HKj2=Tg00I=j28Tg00J;j21Tg006`j14Tg00Jmj15Tg00KMj36Tg0000j37Tg00<aj32Tg00Kmj29Tg00LJj1<Tg001Fj6:Tg00Llj2;Tg00E9R0g00EYg00D4R1#?R2P0P2f0p,3Σ1R3g00Bc#>#0#0#0#3R4'=/841134n0100000020000%41R5p,2jB#5=615571R132X00p,3HjB1944%<4E:1;34/14=221eo"). Qed.

Lemma mx_var : (j0 = jB /\ st0 = CkIdle) \/ (st0 = CkBatch /\ In (p_abeg (l_SB (lay Σb)) 24 j0) (map fst (ql Σb))).
Proof using Hvar.
ltac2:(KReplay.run1 (kr_t_RT_freeX ()) ["MissG"] "p'0h01Hh15ents0h22E1h32_Hh41lh53preh62E2h73HQLh81oi001xp;3p;1p;2p;4p;5p;6g00<aj32Tg007@j18Tg00Mij1ETg006`j1?Tg00>hR0j23Tg00N[j2GTg00O;j1CTg00Onj1DTg0058j1MTg005]j1:Tg006Bj1JTg00Pbj3BTg00QXj47Tg00KMj39Tg0000j34Tg00R8j2;Tg00RXj10Tg00S7R1j2ATg00SQR2j2@Tg00Llj2PTg00Skj2Oj3LTg00THj4>Tg00Tcj3=Tg00;[j2KTg00U=j3<Tg00UWj5ITg00V5j5NTg001Fj6FTg00VQj4HTg00Vmj3QTf0R3#0#0#0#0p=T%03#0#0#0#0#0#0#0p=S%03#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=R%03#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=1f2R4g00D4R5f1R6P3CHp=5AQ563p=6p,4Hvarg00WDR7p,2j0R8p,2jB32R9g00WcR:p,3st0R;g00XY32R<g001dR=#8R>p,3Σ1R?#ER@%?=32R='3RA'3RBg00YO92:;R;1G55R:#8RC,G5RD#8REP5PC%C?#Dg00Bc#M#:#:#:#JRF;B8RGP3C7%?DRH59DRI94D692>@1;:3g00ZE#0#T#S#R#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1RJ527RK'3X1C,ACRLX5ERM'ARN'3RO'@P2PBPO139<R21P?FR?#C#D?BF81O5CRF%E?55D'6R?,3;R8'@RPP3P0P9PAPPP3P0P<P=PPP3P9P<f5RQP6C>9=28X3=X6<P6P3O2n2001000000120000000X0AX29P6P3O2n2001000000120000000X0BP3O1P0P;PNPPP3P1PEPMPPP3P1PCA4D4I92>@/3KX1CPPP3f4R4=4DI92>@/3KP0P5PCPGP6C7=9DH94DQ92>@1;:6=27JPPP3f7P5PCPGf3C7=9DH54D92>@1;:4=27JP;P?f=P>f9RJP5PCPGPQC7RQ=9DHR754DR4A5DF3,6GX4>%85R>A5DFJR:A5DF7RP54516G3X4>P5P:PPPG16G:16GPAL5CQ=25GA5DFH,6G1K5G3=3<DIA5DF4PDP5PFPJP7DNEFP@P6EFP?eC>9<28W3W7P6P3O2n2011000000121000000W0X1CP6P3O2n2011000000121100000X0LX5EP6P3O2n2011000000121100000X0NX2;P6P3O2n2011000000121000000X0OP3O1n201100000021100011000b8o"). Qed.

Lemma miss_enq_g : forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m5 m6 : mem) (lo : Z) (jf : list byte) (ra0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  bv_unsigned sp = usp -> l_ACEIL L <= lo -> lo + 0x10000 <= usp -> usp + 16 <= USTACK_TOP ->
  wmono bsegs m m5 -> rt_pres (live Σ1) (frames Σ1) usp m m5 ->
  icpt_frame m5 usp ra s0 s1 s2 s3 s4 s5 ->
  qput_frame m5 (usp + -2208) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x58c1c) (Z_to_bv 64 usp)
    (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 ->
  rw_cells bsegs m5 (usp + -2208 + -64) [CB 8 jf; C8 (Z_to_bv 64 M); C8 (Z_to_bv 64 (T + 208)); C8 (Z_to_bv 64 (usp + -2128));
                                          C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (T + 80)); C8 (Z_to_bv 64 QUAR); C8 (Z_to_bv 64 0x3af5c)] ->
  ARTc Σb m6 -> mem_inv bsegs m6 -> wmono bsegs m5 m6 -> stk bsegs m6 lo (usp + -2208 + -64) ->
  munch (W_R T SB 24 (ClassSize 24 * Z.of_nat (length (r_st (pr Σ1 24)))) (usp + -2208 + -64)) m5 m6 ->
  evt bsegs (enq_post Σ2 (live Σ2) (frames Σ1) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra0 (Z_to_bv 64 (usp + -2208 + -64)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 (pc_addr T 24)) (Z_to_bv 64 (cacheT T))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 M) (Z_to_bv 64 (qcacheT T)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 n)
             (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 qenq_refill_ret) fc None m6 (seg_rom bsegs)).
Proof using HW1 HP HCA0 HPR Hsp HjB Hj0 Hvar.
  intros ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m5 m6 lo jf ra0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    Esp HLO HLO2 Husp WM5 RP5 ICF FR5 EF5 ART6 MI6 WM6 ST6 MU6.
  pose proof mx_wfb as HWb. pose proof mx_pendb as HPb. pose proof mx_cab as HCA. pose proof mx_var as Hvar'.
  pose proof (geo_of_wf0 Σb HWb) as HG. pose proof (geo_of_wf0 Σ1 HW1) as HG1.
  pose proof (ng_jB Σb [] jB HWb HCA) as HjB'.
  change (lay Σb) with (lay Σ1) in *.
  pose proof (se_geo Σb j0 jB st0 CkIdle HG Hj0 HjB') as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16).
  pose proof (se_disj Σb HG) as (T5 & T4 & ATP).
  pose proof (g_prb Σb HG) as (P1 & P2 & P3).
  change (lay Σb) with (lay Σ1) in *.
  assert (Hn1 : 1 <= n <= 2 ^ 27) by (pose proof HP as (QE & _); exact (pe_n Σ1 M n HW1 QE)).
  assert (RSP : 0 <= usp + -2208 < 2 ^ 64) by (clear - Hsp Husp K15; unfold USTACK_TOP, SHB in *; lia).

  assert (HWR : forall a k, usp + -2208 + -64 <= a -> a + k <= usp -> disjoint_from (W_R T SB 24 (ClassSize 24 * Z.of_nat (length (r_st (pr Σ1 24)))) (usp + -2208 + -64)) a k).
  { intros a k H1 H2. pose proof (rz_geo Σ1 24 HG1 ltac:(lia)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12).
    pose proof (rz_shad Σ1 24 HG1 ltac:(lia)) as (S1 & S2). pose proof (se_disj Σ1 HG1) as (Z5 & Z4 & ZTP).
    cbn [lay free_p] in *. unfold W_R. cbn [disjoint_from]. clear - H1 H2 Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10 Y11 Y12 S1 S2 Hsp K14 K15 K4 K6.
    unfold rb, kUserCap, rinfo, RIS_of, SHB in *. repeat split; try exact I; lia. }
  assert (EF6 : rw_cells bsegs m6 (usp + -2208 + -64) [CB 8 jf; C8 (Z_to_bv 64 M); C8 (Z_to_bv 64 (T + 208)); C8 (Z_to_bv 64 (usp + -2128));
                                          C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (T + 80)); C8 (Z_to_bv 64 QUAR); C8 (Z_to_bv 64 0x3af5c)]).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ EF5 MU6 WM6). apply HWR; cbn [cells_size csize Nat.add]; clear - Hsp; lia. }
  pose proof (g_grant Σb HG (l_T (lay Σ1)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & GT2 & GT3 & _).
  pose proof ART6 as (CR & PR & CA & CH & SR & QR & DR & FR & IR & SHR & VIS).

  destruct (new_wfx_e Σb [] jB M n HWb HPb HCA) as (WX & WC).
  pose proof (qwf_ql_x _ WX) as QWF. cbn [enq_new set_ql ql pop24 lay refillΣ free_p] in QWF.
  pose proof HWb as (_ & _ & _ & _ & (Q1 & _) & _). rewrite <- qbytes_eq in Q1. cbn [refillΣ ql free_p] in Q1.

  assert (Hinit : ca_init Σb = true) by reflexivity.
  pose proof (CA 24 ltac:(lia)) as PC. cbn [ca ca_init lay] in PC. rewrite Hinit in PC. rewrite HCA in PC.
  destruct PC as (PCC & chs & ARR & Hlen & Hpre).
  change (ClassSize 24) with 8192 in PCC.
  assert (Hw : nth_error chs (Z.to_nat (Z.of_nat (length ([] ++ [Z.of_nat jB])) - 1)) = Some (cpw 24 (Z.of_nat jB))).
  { pose proof (fl_hit_w (cpw 24) ([] ++ [Z.of_nat jB]) chs ltac:(discriminate) Hpre) as X. rewrite last_last in X.
    replace (Z.to_nat (Z.of_nat (length ([] ++ [Z.of_nat jB])) - 1)) with (length ([] ++ [Z.of_nat jB]) - 1)%nat by (clear; cbn [length app]; lia).
    exact X. }
  assert (HAB : chunk_addr SB 24 (cpw 24 (Z.of_nat jB)) = bB).
  { rewrite fl_hit_addr; [rewrite Nat2Z.id; reflexivity | lia | | reflexivity]. change (ClassSize 24) with 8192. clear - K9 K10. unfold p_abeg, rb, kUserCap in *.
    change (ClassSize 24) with 8192 in *. lia. }
  pose proof (MaxCount_range 24 ltac:(lia)) as (MC1 & _).

  assert (NC : exists stj jb, qnew_cells m6 T SB (Z.of_nat (length ([] ++ [Z.of_nat jB]))) (MaxCount 24) chs (cpw 24 (Z.of_nat jB)) stj jb).
  { destruct CR as (CI & _ & _ & _ & _ & _ & _ & ICR). pose proof ICR as STS. do 31 (apply proj2 in STS). apply proj1 in STS.
    cbn [lay] in STS. destruct (stk_split bsegs m6 (T + 2768) (T + 2784) (T + 3168) STS ltac:(lia)) as [_ STS1].
    destruct (stk_split bsegs m6 (T + 2784) (T + 2784 + 8) (T + 3168) STS1 ltac:(lia)) as [STS2 _].
    destruct (fl_c8_of_stk m6 (T + 2784) STS2) as (stj & HST).
    destruct CH as (P & _). pose proof (P 24 jB CkIdle ltac:(lia) HjB') as PB.
    cbn [pchunk lay] in PB. destruct PB as (PB & _). change (ClassSize 24) with 8192 in PB.
    destruct (fl_CB_of_stk m6 bB 8192 PB) as (jb & HJB).
    exists stj, jb. unfold qnew_cells. split; [exact PCC|]. split; [exact ARR|]. split; [exact HST|].
    split; [cbn [lay] in CI; destruct CI as (CI & _); exact (proj1 (proj1 (rwc_app bsegs m6 i_spacebeg [C8 (Z_to_bv 64 SB)] _) CI))|].
    rewrite HAB. exact HJB. }
  destruct NC as (stj & jb & NC).

  replace (usp + -2208 + -64) with (bv_unsigned (Z_to_bv 64 (usp + -2208)) + -64) by (rewrite (unsigned_lit (usp + -2208)) by exact RSP; reflexivity).
  eapply (evt_mono bsegs (qenq_post (Z_to_bv 64 0x3af5c) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) (Z_to_bv 64 QUAR) (Z_to_bv 64 (T + 80))
                            (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 M) (Z_to_bv 64 0x100000)
                            s7 s8 s9 s10 s11 F fc
                            [(qcacheT T, qcacheT T + 32); (pc_addr T 24, pc_addr T 24 + 4); (cstat_alloc T, cstat_alloc T + 8);
                             (b0, b0 + 8192); (bB, bB + 8192); (usp + -2208 - 64, usp + -2208)] (qcacheT T) (ql Σ1 ++ [(bB, [(M, n)])]) lo m6
                            (fun m' => qnew_after m' T SB (Z.of_nat (length ([] ++ [Z.of_nat jB]))) (MaxCount 24) chs))).
  { destruct Hvar as [(E1 & E2 & HQL)|(E1 & pre & ents0 & HQL & HL0)].
    - pose proof QR as (QT & _). cbn [ql lay refillΣ free_p] in QT. rewrite HQL in QT.
      eapply evt_mono.
      { apply (qenq_miss_B_empty_spec ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 64 0x3af5c) (Z_to_bv 64 QUAR) (Z_to_bv 64 (T + 80))
                 (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 M) F fc m6 T (usp + -2128) M n SB lo
                 (Z.of_nat (length ([] ++ [Z.of_nat jB]))) (MaxCount 24) chs (cpw 24 (Z.of_nat jB)) stj jb jf);
          try assumption; rewrite ?(unsigned_lit (usp + -2208)) by exact RSP; rewrite ?HAB.
        all: try (clear - Hn1; lia). all: try (clear - MC1; lia). all: try (clear; cbn; lia).
        all: try (clear - P3; unfold p_abeg; apply Z.mod_divide in P3; [|lia]; destruct P3 as [q Hq]; rewrite Hq;
                  replace (q * 2 ^ 16 + 24 * 2 ^ 32 + Z.of_nat jB * ClassSize 24) with ((q * 8 + 24 * 2 ^ 19 + Z.of_nat jB) * 8192)
                    by (change (ClassSize 24) with 8192; ring); apply Z.mod_mul; lia).
        all: try (clear - K9 K10; unfold r24, rb, kUserCap in *; lia).
        all: try (clear - ATP K5 K6 K11; unfold r24, rb, kUserCap in *; lia).
        all: try (clear - T5; unfold SEGTOP_A in *; lia).
        all: try (clear - K1 K5; lia). all: try (clear - HLO2; lia).
        all: try (clear - K14 HLO; lia). all: try (clear - K4 K6 HLO; unfold r24; lia).
        all: try exact ST6. all: try exact EF6.
        all: clear - Hsp Husp K16; unfold USTACK_TOP in *; lia. }
      intros ms P. rewrite (unsigned_lit (usp + -2208)) in P by exact RSP. rewrite HAB in P. rewrite HQL.
      eapply qenq_post_weaken; [|exact P]. clear; solve_sub_fp.
    - pose proof QR as (QT & _). cbn [ql lay refillΣ free_p] in QT. rewrite HQL in QT. rewrite HQL in QWF, Q1.
      rewrite <- app_assoc in QWF. cbn [app] in QWF.
      eapply evt_mono.
      { apply (qenq_miss_B_full_spec ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 64 0x3af5c) (Z_to_bv 64 QUAR) (Z_to_bv 64 (T + 80))
                 (Z_to_bv 64 n) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 M) F fc m6 T (usp + -2128) M n SB lo
                 (Z.of_nat (length ([] ++ [Z.of_nat jB]))) (MaxCount 24) chs (cpw 24 (Z.of_nat jB)) stj jb jf pre b0 ents0);
          try assumption; rewrite ?(unsigned_lit (usp + -2208)) by exact RSP; rewrite ?HAB.
        all: try (clear - Hn1; lia). all: try (clear - MC1; lia). all: try (clear; cbn; lia).
        all: try (clear - Q1 Hn1; unfold QMAX_L in *; lia).
        all: try (clear - ATP K5 K6 K11; unfold r24, rb, kUserCap in *; lia).
        all: try (clear - T5; unfold SEGTOP_A in *; lia).
        all: try (clear - K1 K5; lia). all: try (clear - HLO2; lia).
        all: try (clear - K14 HLO; lia). all: try (clear - K4 K6 HLO; unfold r24; lia).
        all: try exact ST6. all: try exact QWF. all: try exact EF6.
        all: clear - Hsp Husp K16; unfold USTACK_TOP in *; lia. }
      intros ms P. rewrite (unsigned_lit (usp + -2208)) in P by exact RSP. rewrite HAB in P. rewrite HQL, <- app_assoc. cbn [app].
      eapply qenq_post_weaken; [|exact P]. clear; solve_sub_fp. }
  intros ms7 P7. destruct P7 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & m7 & -> & MU7 & WM7 & MI7 & QR7 & NA7 & ST7).
  rewrite (ret_pc_even 0x3af5c) by (first [reflexivity | lia]).
  destruct NA7 as (NA1 & NA2 & _).
  assert (HSUB : sub_fp [(qcacheT T, qcacheT T + 32); (pc_addr T 24, pc_addr T 24 + 4); (cstat_alloc T, cstat_alloc T + 8);
                         (b0, b0 + 8192); (bB, bB + 8192); (usp + -2208 - 64, usp + -2208)] W).
  { clear - Hsp. unfold W_E, qcacheT, pc_addr, cstat_alloc. solve_sub_fp. }
  assert (PC7 : pclass_rep T 24 (ca_init Σb) [] m7).
  { rewrite Hinit. split.
    - replace (Z.of_nat (length ([] ++ [Z.of_nat jB])) - 1) with (Z.of_nat (length (@nil Z))) in NA1 by (clear; cbn [length app]; lia).
      change (ClassSize 24) with 8192. exact NA1.
    - exists chs. split; [exact NA2|]. split; [exact Hlen|]. exact (firstn_snoc_map (cpw 24) [] (Z.of_nat jB) chs Hpre). }

  assert (RP7 : rt_pres (live Σ2) (frames Σ1) usp m m7).
  { intros a Ha. rewrite (MU7 a).
    - rewrite (MU6 a); [exact (RP5 a Ha)|].
      assert (Hsp1 : l_ACEIL (lay Σ1) + 0x400 <= usp + -2208 + -64) by (cbn [lay free_p]; clear - Hsp; lia).
      refine (kv_client Σ1 (W_R T SB 24 (ClassSize 24 * Z.of_nat (length (r_st (pr Σ1 24)))) (usp + -2208 + -64)) [] [] []
               (usp + -2208 + -64) HG1 (rz_img Σ1 24 _ HG1 ltac:(lia) Hsp1) (rz_grant Σ1 24 _ HG1 ltac:(lia) Hsp1) (rz_slot Σ1 24 _ HG1 ltac:(lia) Hsp1)
               (rz_shad_app Σ1 24 _ HG1 ltac:(lia) Hsp1) (rz_secmap Σ1 24 _ HG1 ltac:(lia) Hsp1) (rz_stack Σ1 24 _ HG1 ltac:(lia) Hsp1)
               ltac:(apply Forall_forall; intros; exact I) (live Σ1) _ _ _).
      + intros p' n' Hin. pose proof HW1 as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
        destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(s & Hs & Hq & Hsn & ->)].
        * left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity | intros []].
        * right. destruct (In_nth_error _ _ Hs) as (k & Hk'). exists k, s. split; [exact Hk'|]. split; [exact Hq|]. split; [exact Hsn|].
          split; [reflexivity | intros []].
      + destruct Ha as [X|X]; [left; clear - X Hsp; lia | right; exact X].
    - apply HSUB.
      apply (kv_client Σb _ [(24, j0); (24, jB)] [] [] usp HG
               (se_img Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp) (se_grant Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp)
               (se_slot Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp) (se_shad_app Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp)
               (se_secmap Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp) (se_stack Σb j0 jB st0 CkIdle usp HG Hj0 HjB' Hsp)
               ltac:(apply Forall_forall; intros; exact I) (live Σb)); [|exact Ha].
      intros p' n' Hin. pose proof HWb as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
      destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(s & Hs & Hq & Hsn & ->)].
      + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity|].
        intros [E|[E|[]]]; injection E as <- <-; [rewrite Hj0 in Hn'; injection Hn' as Est; destruct Hvar' as [(_ & X)|(X & _)]; rewrite X in Est; discriminate Est
                                                 | rewrite HjB' in Hn'; discriminate Hn'].
      + right. destruct (In_nth_error _ _ Hs) as (k & Hk'). exists k, s. split; [exact Hk'|]. split; [exact Hq|]. split; [exact Hsn|].
        split; [reflexivity | intros []]. }
  unfold enq_post. exists (Z_to_bv 64 0x3af5c), x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, (Z_to_bv 64 n), (Z_to_bv 64 (usp + -2128)),
    (Z_to_bv 64 (T + 208)), (Z_to_bv 64 M), x11, x12, x13, x14, (Z_to_bv 64 usp), (Z_to_bv 64 (M + 16)), (Z_to_bv 64 0x58bac), (Z_to_bv 64 1),
    (Z_to_bv 64 (usp + -2128)), (Z_to_bv 64 (usp + -81)), m7.
  split; [unfold enq_ret_st; rewrite Esp; reflexivity|].
  split; [exact (new_ART_g Σb M n [] jB j0 st0 usp HWb HCA Hj0 Hvar' Hsp m6 m7 ART6 (munch_weaken _ _ _ _ HSUB MU7) WM7 QR7 PC7)|].
  split; [exact WX|]. split; [exact WC|]. split; [exact MI7|]. split; [exact (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ WM5 WM6) WM7)|].
  split; [rewrite Esp; rewrite (unsigned_lit (usp + -2208)) in ST7 by exact RSP; exact ST7|].
  split; [rewrite Esp; exact RP7|].
  split.
  { rewrite Esp. apply (icpt_frame_transport _ m6 m7 usp ra s0 s1 s2 s3 s4 s5 (icpt_frame_transport _ m5 m6 usp ra s0 s1 s2 s3 s4 s5 ICF MU6 WM6
      ltac:(apply HWR; clear - Hsp; lia)) MU7 WM7). unfold qcacheT, pc_addr, cstat_alloc. cbn [disjoint_from].
    clear - K4 K5 K6 K7 K8 K9 K10 K11 K12 K14 Hsp. unfold rb, kUserCap in *. repeat split; try exact I; lia. }
  rewrite Esp. unfold qput_frame in FR5 |- *. apply (rw_cells_transport bsegs _ m6 m7 _ _ (rw_cells_transport bsegs _ m5 m6 _ _ FR5 MU6 WM6
    ltac:(apply HWR; cbn [cells_size csize Nat.add]; clear - Hsp; lia)) MU7 WM7).
  unfold qcacheT, pc_addr, cstat_alloc. cbn [disjoint_from cells_size csize Nat.add]. clear - K4 K5 K6 K7 K8 K9 K10 K11 K12 K14 Hsp. unfold rb, kUserCap in *. repeat split; try exact I; lia.
Qed.

End MissG.
