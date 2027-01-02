(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/RT_malloc.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (v14-asan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta                                  *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_asan_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_allocate1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_asan_malloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_intalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_malpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_maltail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_malcore_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_placeP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_malcore_stmtP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sites.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sitesW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Ltac2 kr_t_RT_malloc () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3l_TK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame5wmonoC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6ART_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5rt_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift4W_fnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame7outsideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame<munch_weakenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:ART_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_malpre8mp_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3powK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell03K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_leaves;stack_cellsI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame;consts_rngsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame7in_rngsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit8agree_onC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_TgrantC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state8grant_okC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7l_ACEILC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift8fn_aceilC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem2waC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegI47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift7fn_byteC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame@consts_rep_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep8ART_primC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans9reg_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans<pclass_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift6fn_regC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transAreg_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep8prim_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7ca_initC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state2caC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9ART_cacheC47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transDpclass_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9cache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9ART_chunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4r_stC46Stdlib5Lists4List9nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3secC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6schunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans@pchunk_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_schunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans@schunk_transportK47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7ART_secC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift6fn_secC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transAsec_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep8ART_quarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift7fn_quarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transBquar_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7quar_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_SSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state8rt_countC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7dep_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7ART_depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift6fn_depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transAdep_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6ART_fsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift5fn_fsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans@fs_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6ia_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6ART_iaK47Corelib4Init9Datatypes4prod01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr04K47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans4dsjlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans@ia_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:ART_shadowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_shadowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_transDshadow_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7ART_visC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep=vis_rep_wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9ART_introK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame=disjoint_fromK46Stdlib9micromega5Tauto8GFormula03I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees4ZL2W8RtImageA9rta_psegsI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutBg_GOT_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_tlsgetaddr>g_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout=g_asan_initedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutJg_malloc_context_size_cellC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutDg_rss_limit_exceededC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow3SHBI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_cache_defs;img_hull_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_cache_defs;img_hull_hiK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4ckst00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5secst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:R_intalloc9g_ia_wordC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:R_intalloc3IAPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans7ia_litsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6framesK47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7rt_presC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface=client_staticC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7in_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9in_fframeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface@in_fframe_shadowC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init5Logic2or01K46Stdlib9micromega5Tauto8GFormula05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface:USTACK_TOPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A?RT_malcore_stmt9core_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface;malloc_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface6ret_stI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7rtA_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface5mcostC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_facts0;rta_sp0_winC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7rt_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib6MState2MSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep5ART_Ac:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_malloc8bk_agreeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc<u64arr_rw_maC47Corelib4Init3Nat3mulC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Arr4u64sK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells:cells_sizeC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injK46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_mallocBma_rw_cells_u64arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc8ma_dec64C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Arr6u64arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc=malloc_B_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc?ma_dec64_lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc=malloc_B_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep8W_clientC47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface3ARTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep@art_avoid_clientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans=ART_transportC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7aclientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freelift9fn_clientK47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame;wr_at_wmonoC56Stdlib6ZArith6BinInt1ZBdiv_le_upper_boundC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_trans=acc_transportK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib6MState;ret_pc_evenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface4ARTMC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS3ASTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_freeliftBfl_ASTA_mat_stableC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS7ast_evtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface3rtsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface6rt_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9rt_creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state8rtA_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state:rtA_framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state:rtA_creditC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS3cpsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow3accC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface4ASTAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8rt_afterC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkappC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit>rw_cells_agreeK46Stdlib9micromega5Tauto8GFormula07C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep3RTAI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4rtsA00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread3tpAK46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega8ZifyInst7Inj_Z_ZC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep4CS_WC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame3ivlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep7live_ivC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep8frame_ivC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep8fshad_ivI47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9STACK_WINI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6D_defs8asegs_wxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6D_defs;asegs_belowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS:mat_stableC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7call_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9unwind_chC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_malpre9mp_layoutC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_PABC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_DTVC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_FSBC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state>startup_grantsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_sep9geo_grantC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_sites?site_trace_mainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_unwind_defs;chain_cellsI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses9and_morphC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc=malloc_A_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc=malloc_A_postC56Stdlib6ZArith6BinInt1Z3oppC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_allocate1;alloc_frameC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS5macctC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS2HZc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_malloc9front_ARTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8rt_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A?RT_malcore_stmt:core_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_maltail9trc_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_maltail8af_cellsC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_unwind_defs8wr_traceC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_unwind_defs?wr_trace_lengthc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A9RT_malloc8back_cpsC46Stdlib6ZArith:ZArith_dec;Z_le_gt_decC56Stdlib6ZArith6BinInt1Z2gtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface?malloc_contractC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8entry_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_unwind_defs<unwind_traceC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A;R_sizeclass<from_primaryC56Stdlib6ZArith6BinInt1Z3b2zC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_asan_defs7needed2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS7AST_exIC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5RzCPS3HIDC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees2AS8AsanAcct8restrictC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8e_mallocC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8RT_STACKC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A=R_asan_malloc9malloc_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6T_MAINC56Stdlib6ZArith4Znat5Nat2Z6inj_leC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A?RT_malcore_stmt>core_stmt_primC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A?RT_malcore_stmt=core_stmt_secC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8LIVE_MAXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9PC_MALLOCC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7PC_FREEC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9PC_CALLOCC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_cache_defs4INSTK46Stdlib9micromega=RingMicromega3Op206".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section Front.
Variables (Σ : rtsA) (m : mem) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0xF000 <= usp.
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation W := (W_fn (l_T (lay Σ)) usp).

Theorem front_ART : forall m', munch [(T + 3168, T + 3169); (usp - 2288, usp)] m m' -> wmono asegs m m' ->
  rw_cells asegs m' (T + 3168) [C1 (Z_to_bv 8 0)] -> ART_A Σ m'.
Proof using HA Hsp.
  (*              re-derived by tactic from                                                          l.28-58 (statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros m' MU0 WM TB. pose proof (ART_wf Σ m HA) as Hwf.
  assert (MU : munch W m m').
  { eapply (munch_weaken _ _ m m'); [|exact MU0]. intros x Hx. unfold W_fn in Hx. cbn [outside] in Hx |- *.
    destruct Hx as (X1 & _ & _ & X4 & _). split; [exact X1|]. split; [exact X4 | exact I]. }
  apply ART_intro; [exact Hwf | | | | | | | | | | |].
  - apply (consts_rep_frame (lay Σ) m m' (ART_consts Σ m HA)); [|exact WM].
    pose proof (mp_cells Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & UB).
    pose proof (fn_Tgrant Σ m HA) as (G1 & G2 & G3 & G4 & G5). pose proof (fn_aceil Σ m HA) as (_ & X).
    intros a Ha. destruct (Z.eq_dec (bv_unsigned a) (T + 3168)) as [E|NE].
    + assert (Ea : a = wa (T + 3168)) by (rewrite <- E; unfold wa; symmetry; apply Z_to_bv_bv_unsigned). subst a.
      assert (Hx : T + 3168 + 1 <= img_hull_lo \/ img_hull_hi <= T + 3168) by (unfold img_hull_lo, img_hull_hi, SEGTOP_A in *; lia).
      rewrite (fn_byte m' _ _ TB Hx ltac:(lia)), (fn_byte m _ _ UB Hx ltac:(lia)). reflexivity.
    + apply MU. exact (fn_consts Σ m usp HA Hsp _ Ha NE).
  - intros c Hc. exact (reg_rep_transport W _ c _ m m' (ART_prim Σ m HA c Hc) MU WM (proj1 (fn_reg Σ m usp HA Hsp c Hc))).
  - intros c Hc. exact (pclass_rep_transport W _ c _ _ m m' (ART_cache Σ m HA c Hc) MU WM (proj2 (fn_reg Σ m usp HA Hsp c Hc))).
  - destruct (ART_chunk Σ m HA) as [P S]. split.
    + intros c i st Hc Hn. exact (pchunk_transport W _ c i st m m' (P c i st Hc Hn) MU WM (fn_pchunk Σ m usp HA Hsp c i st Hc Hn)).
    + intros k s Hk. exact (schunk_transport W k s m m' (S k s Hk) MU WM (fn_schunk Σ m usp HA Hsp k s Hk)).
  - exact (sec_rep_transport W Σ m m' (ART_sec Σ m HA) MU WM (fn_sec Σ m usp HA Hsp)).
  - exact (quar_rep_transport W Σ m m' (ART_quar Σ m HA) MU WM (fn_quar Σ m usp HA Hsp)).
  - destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & Hdok & _).
    exact (dep_rep_transport W _ _ m m' (ART_dep Σ m HA) Hdok MU WM (fn_dep Σ m usp HA Hsp)).
  - exact (fs_rep_transport W Σ m m' (ART_fs Σ m HA) MU WM (fn_fs Σ m usp HA Hsp)).
  -
    pose proof (fn_Tgrant Σ m HA) as (G1 & G2 & G3 & G4 & G5). pose proof (fn_aceil Σ m HA) as (X0 & X). unfold SHB in X0.
    apply (ia_rep_transport _ Σ m m' (ART_ia Σ m HA) MU0 WM). unfold dsjl, ia_lits.
    repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; unfold g_ia_word, IAP, SEGTOP_A in *;
                                split; [destruct G5; lia|]; split; [lia | exact I]|]). apply Forall_nil.
  - exact (shadow_rep_transport W _ m m' (ART_shadow Σ m HA) MU WM (fn_shadow Σ m usp HA Hsp)).
  - exact (vis_rep_wmono _ m m' (ART_vis Σ m HA) WM).
Qed.

End Front.

(*                        , MALLOC (B): the V contract the J twin consumes (RTA only): the allocation class,
   and malloc's post with core_post's F2 tail kept *)
Definition malloc_postV (Σ : rtsA) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rtsA) (p : Z),
    ASTA RTA Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RTA Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n
         /\ (exists W, munch W m m' /\ fsb_miss (lay Σ) W)) c
    /\ rt_live RTA Σ' = (p, n) :: rt_live RTA Σ /\ rt_frames RTA Σ' = rt_frames RTA Σ /\ rt_sp0 RTA Σ' = rt_sp0 RTA Σ /\ rt_vsh RTA Σ' = rt_vsh RTA Σ
    /\ rt_credit RTA Σ' = rt_credit RTA Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
    /\ (n <= 64512 \/ exists P, p = P + 6144 /\ grant_ok (lay Σ) P (smsz n)
          /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps Σ)
          /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps Σ'))
    /\ lay Σ' = lay Σ.

Definition malloc_contractV : Prop :=
  forall (Σ : rtsA) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (rt_live RTA Σ)) < LIVE_MAX -> mcost n <= rt_credit RTA Σ ->
  ART RTA Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTA Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_postV Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

(* ASan 1.4 wild path (              ): the V contract with the wide unwind premise *)
Definition malloc_contractV_w : Prop :=
  forall (Σ : rtsA) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (rt_live RTA Σ)) < LIVE_MAX -> mcost n <= rt_credit RTA Σ ->
  ART RTA Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_chw m (stack_top_of (rt_sp0 RTA Σ)) ra s0 sp ->
  cps asegs (ASTA RTA Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_postV Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

(* malloc's post with the runtime-map facts of core_postP (primary: unchanged; secondary: place_at, and every
   map after the call is the new chunk or a map from before it), and the V contracts over it *)
Definition malloc_postVP (Σ : rtsA) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rtsA) (p : Z),
    ASTA RTA Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RTA Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n
         /\ (exists W, munch W m m' /\ fsb_miss (lay Σ) W)) c
    /\ rt_live RTA Σ' = (p, n) :: rt_live RTA Σ /\ rt_frames RTA Σ' = rt_frames RTA Σ /\ rt_sp0 RTA Σ' = rt_sp0 RTA Σ /\ rt_vsh RTA Σ' = rt_vsh RTA Σ
    /\ rt_credit RTA Σ' = rt_credit RTA Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
    /\ ((n <= 64512 /\ rt_maps Σ' = rt_maps Σ) \/ exists P, 64512 < n /\ p = P + 6144 /\ grant_ok (lay Σ) P (smsz n)
          /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps Σ)
          /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps Σ')
          /\ place_at PMc Σ P (smsz n)
          /\ incl (rt_maps Σ') ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: rt_maps Σ))
    /\ lay Σ' = lay Σ.

Definition malloc_contractVP : Prop :=
  forall (Σ : rtsA) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (rt_live RTA Σ)) < LIVE_MAX -> mcost n <= rt_credit RTA Σ ->
  ART RTA Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTA Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_postVP Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

Definition malloc_contractVP_w : Prop :=
  forall (Σ : rtsA) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (rt_live RTA Σ)) < LIVE_MAX -> mcost n <= rt_credit RTA Σ ->
  ART RTA Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_chw m (stack_top_of (rt_sp0 RTA Σ)) ra s0 sp ->
  cps asegs (ASTA RTA Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_postVP Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).

Section Back.
Variables (Σ : rtsA) (PMc : Model -> Prop) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m m1 : mem) (n lo : Z)
          (tb : list word) (w : word) (jp : list byte).
Hypothesis MST : mat_stable PMc.
Hypothesis Hn1 : 1 <= n.
Hypothesis HA : ART_A Σ m.
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0xF000 <= bv_unsigned sp.
Hypothesis SPT : bv_unsigned sp + 16 <= USTACK_TOP.
Hypothesis SPA : bv_unsigned sp mod 16 = 0.
Hypothesis MU1 : munch [(l_T (lay Σ) + 3168, l_T (lay Σ) + 3169); (bv_unsigned sp - 2288, bv_unsigned sp)] m m1.
Hypothesis WM1 : wmono asegs m m1.
Hypothesis IC1 : rw_cells asegs m1 (bv_unsigned sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Hypothesis IC2 : rw_cells asegs m1 (bv_unsigned sp + -64) [CB 8 jp].
Hypothesis IC3 : rw_cells asegs m1 (bv_unsigned sp + -72) [C8 (Z_to_bv 64 (bv_unsigned sp))].
Hypothesis TB1 : u64arr asegs m1 (bv_unsigned sp + -2112) tb.
Hypothesis HTB : length tb = 255%nat.
Hypothesis IC4 : rw_cells asegs m1 (bv_unsigned sp + -2128) [C8 (Z_to_bv 64 (bv_unsigned sp + -2112)); C8 w].
Hypothesis IC5 : rw_cells asegs m1 (bv_unsigned sp + -2144) [C8 (Z_to_bv 64 (bv_unsigned sp)); C8 (Z_to_bv 64 0x579bc)].
#[local] Notation usp := (bv_unsigned sp).

Lemma bk_agree : forall (m' : mem) a k, rt_pres (live Σ) (frames Σ) (usp + -2144) m1 m' -> usp + -2144 <= a -> a + k <= USTACK_TOP ->
  agree_on (fun x => a <= x < a + k) m1 m'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_malloc ()) ["Back"] "h01xh14__x1h24__x2h34__x3h44__x4h54__x5h62H1h72H2h84HTB0h92Hxh:1Ph;7__arithh<4__ffh=7__sat12h>8__varmaph?5__with@1ahA4cstrhB1khC2m'hD1yp;1p;2p;5p;3p;<p;4p;7p;8g001Vj12Tg002;j1LTg002Yj1HTg003<j1TTg03Dlj1qTg03FGj1aTg00bHj2>Tg0072j13Tg03Gdj1WTg007Wj24Tg03HBj5STg00`Jj21Tg015Dj2<Tg00V9j28Tg03I`j1nTg03KDj2fTg03Lbj2`Tg03NBj2_Tg00oaj2BTg03Oij2]Tg010]j10Tg00^Rj39j1FTg03PIR0j1CTg0084j1GTg03Pij2VTg03QLj3UTg00mJj2@Tg03Qil<RTg03RNj4QTg03S5j1NTg00hkj2OTg00^2j2PTg011<j27Tg011ej3=Tg012Nj2ETg008oj1pTg009Oj3MTg00i\j1oTg00j<j2KTg013:j1mTg013Xj4;Tg00jZj1eTg00k8j1cTg00kcj2:Tg02[Dj3ITg014Yj4DTg00lFj1bTg02KQj2^Tg00lhj2dTg00mdj2\Tg00nPj3gTg00noj4hTg03SZj3[Tg00YTj3iTg02[gj7jTg03T4j7kTg02\oj8lTf0R1#0#0p=Z%01#0#0#0#0#0#0#0p=Y%01#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=X%01#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=5g02`PR2f1R3g02fZP1CDp=?P3g02e;R4g02eZR5P5g02f:R6P1g02gAFjp=6f2R7P4P5P5P6P3P1Fkp=Jf3R8P4P5P5P6P7P3P1Glp=Ag02gaR4#2R9#2R:#2R;#2R<#2#2#LR=#HR>%L;#H#T[p,2ΣR?#qR@%a?R?p,2sp,>=RA%3<#3#2#2#2#2#2#WRB'4RCp,2m1RDP7DS11C71487g03TXRE'1f5RF1>=1RG'1f4RH,4FRI,<G'8PHP31>=3RG,1C1<GE'8%nG1f@G1`?G1_?G'B'B'Bg03=6RGp,2tb,]>R?g03;DR@#0RC#0RJ#0RK#0RL#0#Z#Y#X#5#5#5#5#5#5#5RM39%C?RN%34RO#3#3#3#3#3#3#GRP592RQPGP2%FGP0%F2%C3%C1592A9G311V313UXDGX0GP?PN1@2NPMPP1@2PM<Rp,3HTBCQPQ%N?g02d]R?/1N%G<R<,OA11?A11?<1PA<,1?[[g036LR<172K172J172@R@5=25=2g03;cRJ'E172L172C==2@5=2/EJ%p<5M<3M%o<P2P2P21K2HPF%m2R<C;P7P<C;P3P2P21K2FPFP<C;P8P<C;C;%e2%c2R<1:2;R;1:29R9'?,6<P2P9g03<ORJ%3:,:29I2;R:CD,6<5J<%b5R5P<1:2ORO,?:,6<P5P<1:241^2B5I2R4/?;,6<P51?49,6<P2P9PJPOCD,6<5J<CACACA1d<6P1P7g0378R<g037XR6'@1\17=9<6dAg2?3Chb<b>b?X12X22X32X42X521183148H,<3'814HF/18147B/1F148B/1H1<HF'8[[[^12^22^32^42^52P1f9f:PE1>=FPAPHf6f7O8b;b=bAb83[O2W9X0>11F11<1I'8X02?iDFeW7W6W:XB2X@2WCo"). Qed.

Theorem back_cps : cps asegs (core_post Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                                         (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1)
                             (malloc_post RTA Σ PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).
Proof using MST Hn1 HA LOW LOR SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 HTB IC4 IC5.
  intros TT c2 Hc2 Hk. destruct Hc2 as (Σ' & p & HAST & HL & HF & HS & HLY & HCR & Hp0 & Hp16 & HpU).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= usp) by (unfold RT_STACK in LOR; lia).
  assert (LO8 : 0x7fff7f800000 <= lo) by (pose proof (rta_sp0_win Σ m HA); unfold l_ACEIL, rtA_sp0, STACK_WIN in *; lia).
  assert (W2 : forall ms, (exists m', ret_st (Z_to_bv 64 0x35e64) (Z_to_bv 64 (usp + -2128 + -16)) gp (Z_to_bv 64 tpA) (Z_to_bv 64 usp)
                                      (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81))
                                      s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
                            /\ ART_A Σ' m' /\ mem_inv asegs m' /\ wmono asegs m1 m' /\ stk asegs m' lo (usp + -2128 + -16)
                            /\ rt_pres (live Σ) (frames Σ) (usp + -2128 + -16) m1 m' /\ wr_at asegs m' p n /\ acc asegs m' p n
                            /\ (exists W, munch W m1 m' /\ fsb_miss (lay Σ) W)) ->
             evt asegs (fun ms => exists m'', ret_st ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m'' ms
                  /\ rt_after RTA Σ' usp lo m m'' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) usp m m''
                  /\ wr_at asegs m'' p n /\ acc asegs m'' p n) ms).
  { intros ms (m' & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & ->) & ART' & MI' & WM' & ST' & PR' & WR' & AC' & FPc).
    replace (usp + -2128 + -16) with (usp + -2144) in * by lia.
    rewrite (ret_pc_even 0x35e64) by (lia || reflexivity).
    assert (AG : forall a k, usp + -2144 <= a -> a + k <= USTACK_TOP -> agree_on (fun x => a <= x < a + k) m1 m')
      by (intros a k H1 H2; exact (bk_agree m' a k PR' H1 H2)).
    assert (TB' : u64arr asegs m' (usp + -2112) (ma_dec64 255 (u64s tb))).
    { pose proof (u64arr_rw_ma m1 _ _ TB1) as X. rewrite HTB in X.
      apply ma_rw_cells_u64arr. apply (rw_cells_agree asegs m1 m' _ _ X); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM']. }
    eapply evt_mono.
    { apply (malloc_B_spec ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0x57950)
               (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               (Z_to_bv 64 0x35e64) s0 s1 s2 s3 s4 s5 F' fc m' p lo (ma_dec64 255 (u64s tb)) w jp).
      - unfold USTACK_TOP in HpU. lia.
      - exact ST'.
      - unfold RT_STACK in LOR. lia.
      - lia.
      - apply (rw_cells_agree asegs m1 m' _ _ IC1); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC2); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC3); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact TB'.
      - apply ma_dec64_length.
      - apply (rw_cells_agree asegs m1 m' _ _ IC4); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC5); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact MI'. }
    intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' & -> & MU'' & WM'' & MI'' & ST'').
    exists m''. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
    assert (MUC : munch (W_client Σ' (usp + -2144)) m' m'').
    { eapply (munch_weaken _ _ m' m''); [|exact MU'']. intros x Hx. unfold W_client in Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (X1 & _). split; [lia | exact I]. }
    assert (Hsp' : rtA_sp0 Σ' - STACK_WIN <= usp + -2144) by (rewrite HS; unfold l_ACEIL, rtA_sp0 in *; lia).
    split.
    { split; [exact (ART_transport _ Σ' m' m'' ART' MUC WM'' (art_avoid_client Σ' m' (usp + -2144) ART' Hsp'))|].
      split; [exact MI''|]. split; [exact (wmono_trans asegs _ _ _ WM1 (wmono_trans asegs _ _ _ WM' WM''))|]. exact ST''. }
    split.
    { intros a Ha. cbn [rt_live rt_frames RTA] in Ha. unfold rtA_live, rtA_frames in Ha.
      pose proof (fn_client Σ m usp HA Hsp0 (bv_unsigned a) Ha) as Ho. unfold W_fn in Ho. cbn [outside] in Ho.
      destruct Ho as (O1 & _ & _ & O4 & _).
      rewrite (MU'' a ltac:(cbn [outside]; split; [lia | exact I])).
      rewrite (PR' a ltac:(destruct Ha as [Ha|Ha]; [left; lia | right; exact Ha])).
      exact (MU1 a ltac:(cbn [outside]; split; [exact O1|]; split; [exact O4 | exact I])). }
    split; [exact (wr_at_wmono m' m'' _ _ WR' WM'')|].
    apply (acc_transport _ m' m'' _ _ AC' MU''); [lia|].
    assert (Hsh : shad (p + n - 1) + 1 <= 2 ^ 44 + SHB + 1) by (unfold shad; assert ((p + n - 1) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; unfold USTACK_TOP in HpU; lia); lia).
    cbn [disjoint_from]. unfold SHB in *. split; [left; unfold RT_STACK in LOR; lia | exact I]. }
  apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _ _ (fl_ASTA_mat_stable Σ' PMc MST) W2) HAST).
  intros c3 Hc3. apply Hk. exists Σ', p. split; [exact Hc3|].
  cbn [rt_live rt_frames rt_sp0 rt_vsh rt_credit RTA]. unfold rtA_live, rtA_frames, rtA_sp0, rtA_credit.
  split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [rewrite HLY; reflexivity|]. split; [exact HCR|]. split; [exact Hp0|]. split; [exact Hp16 | exact (proj1 HpU)].
Qed.

Theorem back_cpsV : cps asegs (core_post Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                                         (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1)
                             (malloc_postV Σ PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).
Proof using MST Hn1 HA LOW LOR SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 HTB IC4 IC5.
  intros TT c2 Hc2 Hk. destruct Hc2 as (Σ' & p & HAST & HL & HF & HS & HLY & HCR & Hp0 & Hp16 & HpU).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= usp) by (unfold RT_STACK in LOR; lia).
  assert (LO8 : 0x7fff7f800000 <= lo) by (pose proof (rta_sp0_win Σ m HA); unfold l_ACEIL, rtA_sp0, STACK_WIN in *; lia).
  assert (W2 : forall ms, (exists m', ret_st (Z_to_bv 64 0x35e64) (Z_to_bv 64 (usp + -2128 + -16)) gp (Z_to_bv 64 tpA) (Z_to_bv 64 usp)
                                      (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81))
                                      s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
                            /\ ART_A Σ' m' /\ mem_inv asegs m' /\ wmono asegs m1 m' /\ stk asegs m' lo (usp + -2128 + -16)
                            /\ rt_pres (live Σ) (frames Σ) (usp + -2128 + -16) m1 m' /\ wr_at asegs m' p n /\ acc asegs m' p n
                            /\ (exists W, munch W m1 m' /\ fsb_miss (lay Σ) W)) ->
             evt asegs (fun ms => exists m'', ret_st ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m'' ms
                  /\ rt_after RTA Σ' usp lo m m'' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) usp m m''
                  /\ wr_at asegs m'' p n /\ acc asegs m'' p n
                  /\ (exists W, munch W m m'' /\ fsb_miss (lay Σ) W)) ms).
  { intros ms (m' & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & ->) & ART' & MI' & WM' & ST' & PR' & WR' & AC' & FPc).
    replace (usp + -2128 + -16) with (usp + -2144) in * by lia.
    rewrite (ret_pc_even 0x35e64) by (lia || reflexivity).
    assert (AG : forall a k, usp + -2144 <= a -> a + k <= USTACK_TOP -> agree_on (fun x => a <= x < a + k) m1 m')
      by (intros a k H1 H2; exact (bk_agree m' a k PR' H1 H2)).
    assert (TB' : u64arr asegs m' (usp + -2112) (ma_dec64 255 (u64s tb))).
    { pose proof (u64arr_rw_ma m1 _ _ TB1) as X. rewrite HTB in X.
      apply ma_rw_cells_u64arr. apply (rw_cells_agree asegs m1 m' _ _ X); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM']. }
    eapply evt_mono.
    { apply (malloc_B_spec ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0x57950)
               (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               (Z_to_bv 64 0x35e64) s0 s1 s2 s3 s4 s5 F' fc m' p lo (ma_dec64 255 (u64s tb)) w jp).
      - unfold USTACK_TOP in HpU. lia.
      - exact ST'.
      - unfold RT_STACK in LOR. lia.
      - lia.
      - apply (rw_cells_agree asegs m1 m' _ _ IC1); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC2); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC3); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact TB'.
      - apply ma_dec64_length.
      - apply (rw_cells_agree asegs m1 m' _ _ IC4); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC5); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact MI'. }
    intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' & -> & MU'' & WM'' & MI'' & ST'').
    exists m''. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
    assert (MUC : munch (W_client Σ' (usp + -2144)) m' m'').
    { eapply (munch_weaken _ _ m' m''); [|exact MU'']. intros x Hx. unfold W_client in Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (X1 & _). split; [lia | exact I]. }
    assert (Hsp' : rtA_sp0 Σ' - STACK_WIN <= usp + -2144) by (rewrite HS; unfold l_ACEIL, rtA_sp0 in *; lia).
    split.
    { split; [exact (ART_transport _ Σ' m' m'' ART' MUC WM'' (art_avoid_client Σ' m' (usp + -2144) ART' Hsp'))|].
      split; [exact MI''|]. split; [exact (wmono_trans asegs _ _ _ WM1 (wmono_trans asegs _ _ _ WM' WM''))|]. exact ST''. }
    split.
    { intros a Ha. cbn [rt_live rt_frames RTA] in Ha. unfold rtA_live, rtA_frames in Ha.
      pose proof (fn_client Σ m usp HA Hsp0 (bv_unsigned a) Ha) as Ho. unfold W_fn in Ho. cbn [outside] in Ho.
      destruct Ho as (O1 & _ & _ & O4 & _).
      rewrite (MU'' a ltac:(cbn [outside]; split; [lia | exact I])).
      rewrite (PR' a ltac:(destruct Ha as [Ha|Ha]; [left; lia | right; exact Ha])).
      exact (MU1 a ltac:(cbn [outside]; split; [exact O1|]; split; [exact O4 | exact I])). }
    split; [exact (wr_at_wmono m' m'' _ _ WR' WM'')|].
    split.
    { apply (acc_transport _ m' m'' _ _ AC' MU''); [lia|].
      assert (Hsh : shad (p + n - 1) + 1 <= 2 ^ 44 + SHB + 1) by (unfold shad; assert ((p + n - 1) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; unfold USTACK_TOP in HpU; lia); lia).
      cbn [disjoint_from]. unfold SHB in *. split; [left; unfold RT_STACK in LOR; lia | exact I]. }
    (*                        , the RTB lifts: malloc's whole footprint: the front's frame, the core, the back's frame *)
    destruct FPc as (Wc & MUc & FMc).
    pose proof (ART_wf Σ m HA) as HWF. apply rt_wf_split in HWF as [(HLO0 & _) _].
    eexists. split; [exact (munch_app_trans _ _ _ _ _ (munch_app_trans _ _ _ _ _ MU1 MUc) MU'')|].
    apply fsb_miss_app; [apply fsb_miss_app; [|exact FMc]|].
    - apply fsb_miss_of_pair. apply (fsb_T (lay Σ) HLO0); [lia| lia|]. apply (fsb_stack (lay Σ) HLO0); [lia|].
      apply fsb_miss_pair_nil.
    - apply fsb_miss_of_pair. apply (fsb_stack (lay Σ) HLO0); [lia|]. apply fsb_miss_pair_nil. }
  apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _ _ (fl_ASTA_mat_stable Σ' PMc MST) W2) HAST).
  intros c3 Hc3. apply Hk. exists Σ', p. split; [exact Hc3|].
  cbn [rt_live rt_frames rt_sp0 rt_vsh rt_credit RTA]. unfold rtA_live, rtA_frames, rtA_sp0, rtA_credit.
  split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [rewrite HLY; reflexivity|]. split; [exact HCR|]. split; [exact Hp0|]. split; [exact Hp16|].
  split; [exact (proj1 HpU)|]. split; [exact (proj2 HpU) | exact HLY].
Qed.

(* back_cpsV's proof over core_postP / malloc_postVP *)
Theorem back_cpsVP : cps asegs (core_postP Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                                         (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1)
                             (malloc_postVP Σ PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).
Proof using MST Hn1 HA LOW LOR SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 HTB IC4 IC5.
  intros TT c2 Hc2 Hk. destruct Hc2 as (Σ' & p & HAST & HL & HF & HS & HLY & HCR & Hp0 & Hp16 & HpU).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= usp) by (unfold RT_STACK in LOR; lia).
  assert (LO8 : 0x7fff7f800000 <= lo) by (pose proof (rta_sp0_win Σ m HA); unfold l_ACEIL, rtA_sp0, STACK_WIN in *; lia).
  assert (W2 : forall ms, (exists m', ret_st (Z_to_bv 64 0x35e64) (Z_to_bv 64 (usp + -2128 + -16)) gp (Z_to_bv 64 tpA) (Z_to_bv 64 usp)
                                      (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81))
                                      s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
                            /\ ART_A Σ' m' /\ mem_inv asegs m' /\ wmono asegs m1 m' /\ stk asegs m' lo (usp + -2128 + -16)
                            /\ rt_pres (live Σ) (frames Σ) (usp + -2128 + -16) m1 m' /\ wr_at asegs m' p n /\ acc asegs m' p n
                            /\ (exists W, munch W m1 m' /\ fsb_miss (lay Σ) W)) ->
             evt asegs (fun ms => exists m'', ret_st ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m'' ms
                  /\ rt_after RTA Σ' usp lo m m'' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) usp m m''
                  /\ wr_at asegs m'' p n /\ acc asegs m'' p n
                  /\ (exists W, munch W m m'' /\ fsb_miss (lay Σ) W)) ms).
  { intros ms (m' & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & ->) & ART' & MI' & WM' & ST' & PR' & WR' & AC' & FPc).
    replace (usp + -2128 + -16) with (usp + -2144) in * by lia.
    rewrite (ret_pc_even 0x35e64) by (lia || reflexivity).
    assert (AG : forall a k, usp + -2144 <= a -> a + k <= USTACK_TOP -> agree_on (fun x => a <= x < a + k) m1 m')
      by (intros a k H1 H2; exact (bk_agree m' a k PR' H1 H2)).
    assert (TB' : u64arr asegs m' (usp + -2112) (ma_dec64 255 (u64s tb))).
    { pose proof (u64arr_rw_ma m1 _ _ TB1) as X. rewrite HTB in X.
      apply ma_rw_cells_u64arr. apply (rw_cells_agree asegs m1 m' _ _ X); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM']. }
    eapply evt_mono.
    { apply (malloc_B_spec ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0x57950)
               (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               (Z_to_bv 64 0x35e64) s0 s1 s2 s3 s4 s5 F' fc m' p lo (ma_dec64 255 (u64s tb)) w jp).
      - unfold USTACK_TOP in HpU. lia.
      - exact ST'.
      - unfold RT_STACK in LOR. lia.
      - lia.
      - apply (rw_cells_agree asegs m1 m' _ _ IC1); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC2); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC3); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact TB'.
      - apply ma_dec64_length.
      - apply (rw_cells_agree asegs m1 m' _ _ IC4); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - apply (rw_cells_agree asegs m1 m' _ _ IC5); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM'].
      - exact MI'. }
    intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' & -> & MU'' & WM'' & MI'' & ST'').
    exists m''. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
    assert (MUC : munch (W_client Σ' (usp + -2144)) m' m'').
    { eapply (munch_weaken _ _ m' m''); [|exact MU'']. intros x Hx. unfold W_client in Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (X1 & _). split; [lia | exact I]. }
    assert (Hsp' : rtA_sp0 Σ' - STACK_WIN <= usp + -2144) by (rewrite HS; unfold l_ACEIL, rtA_sp0 in *; lia).
    split.
    { split; [exact (ART_transport _ Σ' m' m'' ART' MUC WM'' (art_avoid_client Σ' m' (usp + -2144) ART' Hsp'))|].
      split; [exact MI''|]. split; [exact (wmono_trans asegs _ _ _ WM1 (wmono_trans asegs _ _ _ WM' WM''))|]. exact ST''. }
    split.
    { intros a Ha. cbn [rt_live rt_frames RTA] in Ha. unfold rtA_live, rtA_frames in Ha.
      pose proof (fn_client Σ m usp HA Hsp0 (bv_unsigned a) Ha) as Ho. unfold W_fn in Ho. cbn [outside] in Ho.
      destruct Ho as (O1 & _ & _ & O4 & _).
      rewrite (MU'' a ltac:(cbn [outside]; split; [lia | exact I])).
      rewrite (PR' a ltac:(destruct Ha as [Ha|Ha]; [left; lia | right; exact Ha])).
      exact (MU1 a ltac:(cbn [outside]; split; [exact O1|]; split; [exact O4 | exact I])). }
    split; [exact (wr_at_wmono m' m'' _ _ WR' WM'')|].
    split.
    { apply (acc_transport _ m' m'' _ _ AC' MU''); [lia|].
      assert (Hsh : shad (p + n - 1) + 1 <= 2 ^ 44 + SHB + 1) by (unfold shad; assert ((p + n - 1) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; unfold USTACK_TOP in HpU; lia); lia).
      cbn [disjoint_from]. unfold SHB in *. split; [left; unfold RT_STACK in LOR; lia | exact I]. }
    destruct FPc as (Wc & MUc & FMc).
    pose proof (ART_wf Σ m HA) as HWF. apply rt_wf_split in HWF as [(HLO0 & _) _].
    eexists. split; [exact (munch_app_trans _ _ _ _ _ (munch_app_trans _ _ _ _ _ MU1 MUc) MU'')|].
    apply fsb_miss_app; [apply fsb_miss_app; [|exact FMc]|].
    - apply fsb_miss_of_pair. apply (fsb_T (lay Σ) HLO0); [lia| lia|]. apply (fsb_stack (lay Σ) HLO0); [lia|].
      apply fsb_miss_pair_nil.
    - apply fsb_miss_of_pair. apply (fsb_stack (lay Σ) HLO0); [lia|]. apply fsb_miss_pair_nil. }
  apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _ _ (fl_ASTA_mat_stable Σ' PMc MST) W2) HAST).
  intros c3 Hc3. apply Hk. exists Σ', p. split; [exact Hc3|].
  cbn [rt_live rt_frames rt_sp0 rt_vsh rt_credit RTA]. unfold rtA_live, rtA_frames, rtA_sp0, rtA_credit.
  split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [rewrite HLY; reflexivity|]. split; [exact HCR|]. split; [exact Hp0|]. split; [exact Hp16|].
  split; [exact (proj1 HpU)|]. split; [exact (proj2 HpU) | exact HLY].
Qed.

End Back.

Theorem rta_malloc_w : core_stmt_prim -> core_stmt_sec -> malloc_contract_w RTA.
Proof.
  intros CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    FDO MST Hn Ha0 Htp Hlen Hcr ART0 MI0 CALL UWOK. subst a0 tp.
  intros TT cf Hc Hk. cbn [ART rt_live rt_frames rt_sp0 rt_credit RTA] in Hlen, Hcr, ART0.
  unfold rtA_live, rtA_credit in Hlen, Hcr.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (mp_cells Σ m ART0) as (G60 & GCF & MX & RZ & AI & MCS & RSS & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout Σ m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  pose proof (geo_grant Σ m ART0 (l_T (lay Σ)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & _).
  assert (LOW' : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; lia).
  (* ASan 1.4 wild path (              ): the wide unwind premise unwind_chw (the finite chain, or the wild form
     read up to the stack top of the unwinder); RT_sitesW.site_trace_main_w gives a T_MAIN_P trace of 1 to 30 words.
     Its two side conditions: l_top is the page of l_sp0 - 0xa0 (layout_ok), so it is stack_top_of l_sp0. *)
  assert (Hrt : l_top (lay Σ) - 16 <= stack_top_of (rt_sp0 RTA Σ) /\ stack_top_of (rt_sp0 RTA Σ) <= 2 ^ 63).
  { pose proof (RT_rep.ART_wf Σ m ART0) as HWF. destruct HWF as (HLay & _).
    destruct HLay as (HS1 & HS2 & HT1 & HT2 & _).
    cbn [rt_sp0 RTA]. unfold rtA_sp0, stack_top_of.
    clear - HT1 HT2 LOW LOR SPT. unfold STACK_WIN, RT_STACK, USTACK_TOP in *. lia. }
  destruct (site_trace_main_w m (l_top (lay Σ) - 0x800000) (l_top (lay Σ)) ra s0 sp (stack_top_of (rt_sp0 RTA Σ))
              UWOK (proj1 Hrt) (proj2 Hrt))
    as (ch & tr & CHC & HTR & Htr & Htrl).
  assert (W1 : evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6 F fc e_malloc m)).
  { unfold entry_st, e_malloc.
    exact (malloc_A_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n
             (l_TCX (lay Σ)) (l_T (lay Σ)) (l_top (lay Σ)) (l_top (lay Σ) - 0x800000) lo ch tr
             ltac:(pose proof MALLOC_NMAX_val; lia) ST ltac:(unfold RT_STACK in LOR; lia) HLOH ltac:(unfold USTACK_TOP in SPT; lia) ltac:(lia) ltac:(lia) CHC HTR
             G60 GCF MX RZ AI MCS RSS PSC FUM TC HTCX HTCXl GT1 HT HTl HTT SC UB MI0). }
  assert (W1' : forall ms, eq (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                   s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m) ms ->
                  evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m) ms)
    by (intros ms <-; exact W1).
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. unfold malloc_A_post in Hc1.
  apply AST_exI in Hc1 as (t0' & Hc1). apply AST_exI in Hc1 as (t1' & Hc1). apply AST_exI in Hc1 as (t2' & Hc1).
  apply AST_exI in Hc1 as (a4' & Hc1). apply AST_exI in Hc1 as (a5' & Hc1). apply AST_exI in Hc1 as (a6' & Hc1).
  apply AST_exI in Hc1 as (a7' & Hc1). apply AST_exI in Hc1 as (t3' & Hc1). apply AST_exI in Hc1 as (t4' & Hc1).
  apply AST_exI in Hc1 as (t5' & Hc1). apply AST_exI in Hc1 as (t6' & Hc1). apply AST_exI in Hc1 as (tb & Hc1).
  apply AST_exI in Hc1 as (jp & Hc1). apply AST_exI in Hc1 as (j0 & Hc1). apply AST_exI in Hc1 as (m1 & Hc1).
  destruct Hc1 as (HM & HPm & HPM & HZ).
  destruct HPm as (Hms & MU1 & WM1 & MI1 & IC1 & IC2 & IC3 & TB1 & HTB & IC4 & IC5 & AFr & J0 & UB1 & ST1).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= bv_unsigned sp) by (unfold RT_STACK in LOR; lia).
  pose proof (front_ART Σ m (bv_unsigned sp) ART0 Hsp0 m1 MU1 WM1 UB1) as ART1.
  set (usp := bv_unsigned sp) in *.
  assert (Hc2 : ASTA RTA Σ PMc (eq (core_entry Σ (usp + -2128) gp t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n m1)) c1).
  { split; [exact HM|]. split; [|split; [exact HPM | exact HZ]]. rewrite Hms. unfold core_entry.
    replace (usp + -2128 + -144) with (usp + -2272) by lia. reflexivity. }
  assert (ST1' : stk asegs m1 lo (usp + -2128 + -144)) by (replace (usp + -2128 + -144) with (usp + -2272) by lia; exact ST1).
  assert (TRC : trc_cells (usp + -2128) tr m1 tb).
  { split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact IC4|]. split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact TB1 | exact HTB]. }
  assert (AFC : af_cells (usp + -2128) (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
                  (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 m1 j0).
  { split; replace (usp + -2128 + -144) with (usp + -2272) by lia; [exact AFr | exact J0]. }
  assert (LOR' : lo + 0x1000 <= usp + -2128 + -144) by (unfold RT_STACK in LOR; lia).
  assert (SPT' : usp + -2128 + 2144 <= USTACK_TOP) by lia.
  assert (SPA' : (usp + -2128) mod 16 = 0).
  { pose proof SPA as SPA0. apply Z.mod_divide in SPA0; [|lia]. destruct SPA0 as [q Hq]. apply Z.mod_divide; [lia|]. exists (q - 133). lia. }
  assert (K : forall c2, core_post Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                           (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1 c2 -> realizes asegs c2 TT).
  { intros c2 Hc2'. exact (back_cps Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m m1 n lo (wr_trace tr tb) (Z_to_bv 64 (Z.of_nat (length tr))) jp
                             MST ltac:(lia) ART0 LOW' ltac:(unfold RT_STACK in LOR; lia) SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 ltac:(rewrite wr_trace_length by lia; exact HTB) IC4 IC5 TT c2 Hc2' Hk). }
  destruct (Z_le_gt_dec n 64512) as [Hp|Hs].
  - exact (CP Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             (fdfs_vmgrow _ FDO) MST Hp ltac:(unfold MALLOC_NMAX; lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
  - exact (CS Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             (fdfs_vmgrow _ FDO) MST ltac:(cbv beta; lia) ltac:(unfold MALLOC_NMAX; lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
Qed.

(* ASan 1.4 wild path (              ): the finite contract follows (RT_iface.malloc_contract_of_w) *)
Theorem rta_malloc : core_stmt_prim -> core_stmt_sec -> malloc_contract RTA.
Proof. intros CP CS. exact (malloc_contract_of_w RTA (rta_malloc_w CP CS)). Qed.

Theorem rta_mallocV_w : core_stmt_prim -> core_stmt_sec -> malloc_contractV_w.
Proof.
  intros CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    FDO MST Hn Ha0 Htp Hlen Hcr ART0 MI0 CALL UWOK. subst a0 tp.
  intros TT cf Hc Hk. cbn [ART rt_live rt_frames rt_sp0 rt_credit RTA] in Hlen, Hcr, ART0.
  unfold rtA_live, rtA_credit in Hlen, Hcr.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (mp_cells Σ m ART0) as (G60 & GCF & MX & RZ & AI & MCS & RSS & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout Σ m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  pose proof (geo_grant Σ m ART0 (l_T (lay Σ)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & _).
  assert (LOW' : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; lia).
  (* ASan 1.4 wild path (              ): the wide unwind premise unwind_chw (the finite chain, or the wild form
     read up to the stack top of the unwinder); RT_sitesW.site_trace_main_w gives a T_MAIN_P trace of 1 to 30 words.
     Its two side conditions: l_top is the page of l_sp0 - 0xa0 (layout_ok), so it is stack_top_of l_sp0. *)
  assert (Hrt : l_top (lay Σ) - 16 <= stack_top_of (rt_sp0 RTA Σ) /\ stack_top_of (rt_sp0 RTA Σ) <= 2 ^ 63).
  { pose proof (RT_rep.ART_wf Σ m ART0) as HWF. destruct HWF as (HLay & _).
    destruct HLay as (HS1 & HS2 & HT1 & HT2 & _).
    cbn [rt_sp0 RTA]. unfold rtA_sp0, stack_top_of.
    clear - HT1 HT2 LOW LOR SPT. unfold STACK_WIN, RT_STACK, USTACK_TOP in *. lia. }
  destruct (site_trace_main_w m (l_top (lay Σ) - 0x800000) (l_top (lay Σ)) ra s0 sp (stack_top_of (rt_sp0 RTA Σ))
              UWOK (proj1 Hrt) (proj2 Hrt))
    as (ch & tr & CHC & HTR & Htr & Htrl).
  assert (W1 : evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6 F fc e_malloc m)).
  { unfold entry_st, e_malloc.
    exact (malloc_A_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n
             (l_TCX (lay Σ)) (l_T (lay Σ)) (l_top (lay Σ)) (l_top (lay Σ) - 0x800000) lo ch tr
             ltac:(pose proof MALLOC_NMAX_val; lia) ST ltac:(unfold RT_STACK in LOR; lia) HLOH ltac:(unfold USTACK_TOP in SPT; lia) ltac:(lia) ltac:(lia) CHC HTR
             G60 GCF MX RZ AI MCS RSS PSC FUM TC HTCX HTCXl GT1 HT HTl HTT SC UB MI0). }
  assert (W1' : forall ms, eq (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                   s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m) ms ->
                  evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m) ms)
    by (intros ms <-; exact W1).
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. unfold malloc_A_post in Hc1.
  apply AST_exI in Hc1 as (t0' & Hc1). apply AST_exI in Hc1 as (t1' & Hc1). apply AST_exI in Hc1 as (t2' & Hc1).
  apply AST_exI in Hc1 as (a4' & Hc1). apply AST_exI in Hc1 as (a5' & Hc1). apply AST_exI in Hc1 as (a6' & Hc1).
  apply AST_exI in Hc1 as (a7' & Hc1). apply AST_exI in Hc1 as (t3' & Hc1). apply AST_exI in Hc1 as (t4' & Hc1).
  apply AST_exI in Hc1 as (t5' & Hc1). apply AST_exI in Hc1 as (t6' & Hc1). apply AST_exI in Hc1 as (tb & Hc1).
  apply AST_exI in Hc1 as (jp & Hc1). apply AST_exI in Hc1 as (j0 & Hc1). apply AST_exI in Hc1 as (m1 & Hc1).
  destruct Hc1 as (HM & HPm & HPM & HZ).
  destruct HPm as (Hms & MU1 & WM1 & MI1 & IC1 & IC2 & IC3 & TB1 & HTB & IC4 & IC5 & AFr & J0 & UB1 & ST1).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= bv_unsigned sp) by (unfold RT_STACK in LOR; lia).
  pose proof (front_ART Σ m (bv_unsigned sp) ART0 Hsp0 m1 MU1 WM1 UB1) as ART1.
  set (usp := bv_unsigned sp) in *.
  assert (Hc2 : ASTA RTA Σ PMc (eq (core_entry Σ (usp + -2128) gp t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n m1)) c1).
  { split; [exact HM|]. split; [|split; [exact HPM | exact HZ]]. rewrite Hms. unfold core_entry.
    replace (usp + -2128 + -144) with (usp + -2272) by lia. reflexivity. }
  assert (ST1' : stk asegs m1 lo (usp + -2128 + -144)) by (replace (usp + -2128 + -144) with (usp + -2272) by lia; exact ST1).
  assert (TRC : trc_cells (usp + -2128) tr m1 tb).
  { split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact IC4|]. split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact TB1 | exact HTB]. }
  assert (AFC : af_cells (usp + -2128) (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
                  (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 m1 j0).
  { split; replace (usp + -2128 + -144) with (usp + -2272) by lia; [exact AFr | exact J0]. }
  assert (LOR' : lo + 0x1000 <= usp + -2128 + -144) by (unfold RT_STACK in LOR; lia).
  assert (SPT' : usp + -2128 + 2144 <= USTACK_TOP) by lia.
  assert (SPA' : (usp + -2128) mod 16 = 0).
  { pose proof SPA as SPA0. apply Z.mod_divide in SPA0; [|lia]. destruct SPA0 as [q Hq]. apply Z.mod_divide; [lia|]. exists (q - 133). lia. }
  assert (K : forall c2, core_post Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                           (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1 c2 -> realizes asegs c2 TT).
  { intros c2 Hc2'. exact (back_cpsV Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m m1 n lo (wr_trace tr tb) (Z_to_bv 64 (Z.of_nat (length tr))) jp
                             MST ltac:(lia) ART0 LOW' ltac:(unfold RT_STACK in LOR; lia) SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 ltac:(rewrite wr_trace_length by lia; exact HTB) IC4 IC5 TT c2 Hc2' Hk). }
  destruct (Z_le_gt_dec n 64512) as [Hp|Hs].
  - exact (CP Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             FDO MST Hp ltac:(lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
  - exact (CS Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             FDO MST ltac:(cbv beta; lia) ltac:(lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
Qed.

(* ASan 1.4 wild path (              ): the finite V contract follows by unwind_ch_w *)
Theorem rta_mallocV : core_stmt_prim -> core_stmt_sec -> malloc_contractV.
Proof.
  intros CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  exact (rta_mallocV_w CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 (unwind_ch_w m _ ra s0 sp H11)).
Qed.

(* the V contracts over malloc_postVP, from the P core statements; both cases by back_cpsVP *)
Theorem rta_mallocVP_w : core_stmt_primP -> core_stmt_secP -> malloc_contractVP_w.
Proof.
  intros CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    FDO MST Hn Ha0 Htp Hlen Hcr ART0 MI0 CALL UWOK. subst a0 tp.
  intros TT cf Hc Hk. cbn [ART rt_live rt_frames rt_sp0 rt_credit RTA] in Hlen, Hcr, ART0.
  unfold rtA_live, rtA_credit in Hlen, Hcr.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (mp_cells Σ m ART0) as (G60 & GCF & MX & RZ & AI & MCS & RSS & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout Σ m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  pose proof (geo_grant Σ m ART0 (l_T (lay Σ)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & _).
  assert (LOW' : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; lia).
  assert (Hrt : l_top (lay Σ) - 16 <= stack_top_of (rt_sp0 RTA Σ) /\ stack_top_of (rt_sp0 RTA Σ) <= 2 ^ 63).
  { pose proof (RT_rep.ART_wf Σ m ART0) as HWF. destruct HWF as (HLay & _).
    destruct HLay as (HS1 & HS2 & HT1 & HT2 & _).
    cbn [rt_sp0 RTA]. unfold rtA_sp0, stack_top_of.
    clear - HT1 HT2 LOW LOR SPT. unfold STACK_WIN, RT_STACK, USTACK_TOP in *. lia. }
  destruct (site_trace_main_w m (l_top (lay Σ) - 0x800000) (l_top (lay Σ)) ra s0 sp (stack_top_of (rt_sp0 RTA Σ))
              UWOK (proj1 Hrt) (proj2 Hrt))
    as (ch & tr & CHC & HTR & Htr & Htrl).
  assert (W1 : evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6 F fc e_malloc m)).
  { unfold entry_st, e_malloc.
    exact (malloc_A_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n
             (l_TCX (lay Σ)) (l_T (lay Σ)) (l_top (lay Σ)) (l_top (lay Σ) - 0x800000) lo ch tr
             ltac:(pose proof MALLOC_NMAX_val; lia) ST ltac:(unfold RT_STACK in LOR; lia) HLOH ltac:(unfold USTACK_TOP in SPT; lia) ltac:(lia) ltac:(lia) CHC HTR
             G60 GCF MX RZ AI MCS RSS PSC FUM TC HTCX HTCXl GT1 HT HTl HTT SC UB MI0). }
  assert (W1' : forall ms, eq (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                   s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m) ms ->
                  evt asegs (malloc_A_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (l_T (lay Σ)) lo tr m) ms)
    by (intros ms <-; exact W1).
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. unfold malloc_A_post in Hc1.
  apply AST_exI in Hc1 as (t0' & Hc1). apply AST_exI in Hc1 as (t1' & Hc1). apply AST_exI in Hc1 as (t2' & Hc1).
  apply AST_exI in Hc1 as (a4' & Hc1). apply AST_exI in Hc1 as (a5' & Hc1). apply AST_exI in Hc1 as (a6' & Hc1).
  apply AST_exI in Hc1 as (a7' & Hc1). apply AST_exI in Hc1 as (t3' & Hc1). apply AST_exI in Hc1 as (t4' & Hc1).
  apply AST_exI in Hc1 as (t5' & Hc1). apply AST_exI in Hc1 as (t6' & Hc1). apply AST_exI in Hc1 as (tb & Hc1).
  apply AST_exI in Hc1 as (jp & Hc1). apply AST_exI in Hc1 as (j0 & Hc1). apply AST_exI in Hc1 as (m1 & Hc1).
  destruct Hc1 as (HM & HPm & HPM & HZ).
  destruct HPm as (Hms & MU1 & WM1 & MI1 & IC1 & IC2 & IC3 & TB1 & HTB & IC4 & IC5 & AFr & J0 & UB1 & ST1).
  assert (Hsp0 : l_ACEIL (lay Σ) + 0xF000 <= bv_unsigned sp) by (unfold RT_STACK in LOR; lia).
  pose proof (front_ART Σ m (bv_unsigned sp) ART0 Hsp0 m1 MU1 WM1 UB1) as ART1.
  set (usp := bv_unsigned sp) in *.
  assert (Hc2 : ASTA RTA Σ PMc (eq (core_entry Σ (usp + -2128) gp t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n m1)) c1).
  { split; [exact HM|]. split; [|split; [exact HPM | exact HZ]]. rewrite Hms. unfold core_entry.
    replace (usp + -2128 + -144) with (usp + -2272) by lia. reflexivity. }
  assert (ST1' : stk asegs m1 lo (usp + -2128 + -144)) by (replace (usp + -2128 + -144) with (usp + -2272) by lia; exact ST1).
  assert (TRC : trc_cells (usp + -2128) tr m1 tb).
  { split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact IC4|]. split; [replace (usp + -2128 + 16) with (usp + -2112) by lia; exact TB1 | exact HTB]. }
  assert (AFC : af_cells (usp + -2128) (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
                  (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 m1 j0).
  { split; replace (usp + -2128 + -144) with (usp + -2272) by lia; [exact AFr | exact J0]. }
  assert (LOR' : lo + 0x1000 <= usp + -2128 + -144) by (unfold RT_STACK in LOR; lia).
  assert (SPT' : usp + -2128 + 2144 <= USTACK_TOP) by lia.
  assert (SPA' : (usp + -2128) mod 16 = 0).
  { pose proof SPA as SPA0. apply Z.mod_divide in SPA0; [|lia]. destruct SPA0 as [q Hq]. apply Z.mod_divide; [lia|]. exists (q - 133). lia. }
  assert (K : forall c2, core_postP Σ PMc (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1)
                           (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 fc n lo m1 c2 -> realizes asegs c2 TT).
  { intros c2 Hc2'. exact (back_cpsVP Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m m1 n lo (wr_trace tr tb) (Z_to_bv 64 (Z.of_nat (length tr))) jp
                             MST ltac:(lia) ART0 LOW' ltac:(unfold RT_STACK in LOR; lia) SPT SPA MU1 WM1 IC1 IC2 IC3 TB1 ltac:(rewrite wr_trace_length by lia; exact HTB) IC4 IC5 TT c2 Hc2' Hk). }
  destruct (Z_le_gt_dec n 64512) as [Hp|Hs].
  - exact (CP Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             FDO MST Hp ltac:(lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
  - exact (CS Σ PMc m1 (usp + -2128) gp (Z_to_bv 64 usp) (Z_to_bv 64 n) (Z_to_bv 64 0x57950) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
             (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' F fc n lo tr tb j0
             FDO MST ltac:(cbv beta; lia) ltac:(lia) Hlen Hcr ART1 MI1 ST1' LOW' LOR' SPT' SPA' Htr Htrl TRC AFC TT c1 Hc2 K).
Qed.

Theorem rta_mallocVP : core_stmt_primP -> core_stmt_secP -> malloc_contractVP.
Proof.
  intros CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  exact (rta_mallocVP_w CP CS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 (unwind_ch_w m _ ra s0 sp H11)).
Qed.
