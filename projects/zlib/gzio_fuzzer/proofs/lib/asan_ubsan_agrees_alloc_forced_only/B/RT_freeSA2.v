(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_freeSA2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 8 of its 235 lines of code are new or changed and 269 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_freeSA2.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lkit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_unwind_defs R_asan_defs R_deallocate R_qput R_asan_free R_prim_kit R_depot_unwind RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_facts RT_malpre RT_malstate RT_freelift RT_fkit RT_freestate RT_freeA RT_freeA2 RT_geo0 RT_freeS RT_drain_kit RT_freeSA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeSA2 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC5ARocqVerifyHarness?AgentSubmission1B9RT_freeSA6ss_geoC5ARocqVerifyHarness?AgentSubmission1B8RT_state3layC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_PRBC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1B8RT_state7l_ACEILC5ARocqVerifyHarness?AgentSubmission1B8RT_state4l_SBK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC5ARocqVerifyHarness?AgentSubmission1B8RT_state4s_mbC5ARocqVerifyHarness?AgentSubmission1B8RT_state3s_nC5ARocqVerifyHarness?AgentSubmission1B8RT_state4smszC5ARocqVerifyHarness?AgentSubmission1B8RT_state3l_TC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_DNBC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_SSBC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs3ru8C56Stdlib6ZArith6BinInt1Z3divC5ARocqVerifyHarness?AgentSubmission1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_TCXC5ARocqVerifyHarness?AgentSubmission1B7RT_geo0:geo_of_ARTC5ARocqVerifyHarness?AgentSubmission1B7RT_geo06geo_okC5ARocqVerifyHarness?AgentSubmission1B<RT_drain_kit6dk_mapI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1B8RT_state>startup_grantsC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission1B8RT_state3secC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes3nat02K47Corelib4Init5Logic2eq01C5ARocqVerifyHarness?AgentSubmission1B8RT_state9layout_okC5ARocqVerifyHarness?AgentSubmission1B8RT_state7regs_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state6sec_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state5fs_wfC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC5ARocqVerifyHarness?AgentSubmission1B8RT_state8sec_nresI47Corelib4Init5Logic2or00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C5ARocqVerifyHarness?AgentSubmission1B8RT_state8grant_okC5ARocqVerifyHarness?AgentSubmission1B8RT_state5apartC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_FSBC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndI47Corelib5Lists7ListDef6Forall00C5ARocqVerifyHarness?AgentSubmission1B8RT_state5pg_dnC5ARocqVerifyHarness?AgentSubmission1B8RT_state5pg_upC5ARocqVerifyHarness?AgentSubmission1B8RT_state2awC46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List<nth_error_InC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegI46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init5Logic3and01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula06K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C5ARocqVerifyHarness?AgentSubmission1B8RT_iface8SEGTOP_AC5ARocqVerifyHarness?AgentSubmission1B6Layout@K_HIGH_SHADOW_hiK47Corelib7Numbers7BinNums8positive03C5ARocqVerifyHarness?AgentSubmission1B6Layout?K_LOW_SHADOW_loC5ARocqVerifyHarness?AgentSubmission1A6Shadow3SHBC5ARocqVerifyHarness?AgentSubmission1B5R_m2s>kHighShadowEndI47Corelib4Init9Datatypes3nat00I5ARocqVerifyHarness?AgentSubmission1B8RT_state5secst00K47Corelib4Init9Datatypes3nat01C5ARocqVerifyHarness?AgentSubmission1B8RT_state7SEC_MAXI47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega:ZMicromega;ZArithProof01I45stdpp9bitvector;definitions2bv00c5ARocqVerifyHarness?AgentSubmission1B:RT_freeSA2=sA_run_post_sK47Corelib7Numbers7BinNums1Z03C45stdpp9bitvector;definitions7Z_to_bvC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3mkRC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC5ARocqVerifyHarness?AgentSubmission1B8RT_freeA7sa_disjC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA26sr_tcxC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA25sr_trI47Corelib4Init5Peano2le00C5ARocqVerifyHarness?AgentSubmission1B6RT_rep9ART_chunkC5ARocqVerifyHarness?AgentSubmission1B8RT_state2prC5ARocqVerifyHarness?AgentSubmission1B8RT_state4r_stC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6pchunkC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6schunkC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass6neededC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass7rz_sizeC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs4shdrC5ARocqVerifyHarness?AgentSubmission3Lib3Mem5wr_atC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs3lchC5ARocqVerifyHarness?AgentSubmission1B8RT_state6s_quarC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs5qhdr3C5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs4ahdrC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs5farunC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs5fdrunC5ARocqVerifyHarness?AgentSubmission1A6Shadow7ushadowC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic6eq_indC45stdpp9bitvector;definitions;bv_unsignedK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell04K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell02I47Corelib4Init5Logic2ex00K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01C5ARocqVerifyHarness?AgentSubmission1B6RT_rep:ART_constsC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:consts_repC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs:inst_cellsC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs9mm_gcellsC5ARocqVerifyHarness?AgentSubmission1B8R_thread<thread_cellsC5ARocqVerifyHarness?AgentSubmission1B5R_m2s9m2s_cellsC5ARocqVerifyHarness?AgentSubmission1B8R_poison8ps_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_topC5ARocqVerifyHarness?AgentSubmission1B8R_leaves;stack_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface=client_constsC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:icells_repC5ARocqVerifyHarness?AgentSubmission1B6RT_rep6ART_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state5rt_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state7live_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state7quar_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state9budget_wfC5ARocqVerifyHarness?AgentSubmission1B8RT_state3depC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs8depot_okC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs3d_nC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs5d_totC5ARocqVerifyHarness?AgentSubmission1B8RT_state7dep_invC5ARocqVerifyHarness?AgentSubmission1B8RT_state8rt_countC5ARocqVerifyHarness?AgentSubmission1B6RT_rep7ART_depC5ARocqVerifyHarness?AgentSubmission1B6RT_rep7dep_repC46Stdlib9micromega;ZifyClasses;rew_iff_revC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA2;fl_CB_of_wrK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05C5ARocqVerifyHarness?AgentSubmission3Lib5Frame9stk_splitC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA29fl_two_c8C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC5ARocqVerifyHarness?AgentSubmission1B<R_deallocate?dealloc_p1_postC5ARocqVerifyHarness?AgentSubmission3Lib6MState2MSC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC5ARocqVerifyHarness?AgentSubmission1B<R_deallocate?dealloc_p1_specC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchC5ARocqVerifyHarness?AgentSubmission1B8RT_freeA4W_A1C5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit;all_coveredC5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit>sub_fp_coveredC5ARocqVerifyHarness?AgentSubmission3Lib5Frame6sub_fpC5ARocqVerifyHarness?AgentSubmission3Lib5Frame<munch_weakenC5ARocqVerifyHarness?AgentSubmission1B9RT_freeSA9ss_constsC46Stdlib9micromega;ZifyClasses8or_morphC5ARocqVerifyHarness?AgentSubmission3Lib5Frame=disjoint_fromC5ARocqVerifyHarness?AgentSubmission1B=R_unwind_defs8wr_traceC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr05C5ARocqVerifyHarness?AgentSubmission1B=R_unwind_defs?wr_trace_lengthC5ARocqVerifyHarness?AgentSubmission3Lib3Arr@u64arr_transportC5ARocqVerifyHarness?AgentSubmission1B8RT_trans4dsjlK47Corelib4Init5Logic2or01K47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C5ARocqVerifyHarness?AgentSubmission1B8RT_transAdep_rep_transportC47Corelib5Lists7ListDef3mapC47Corelib5Lists7ListDef5skipnC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission1B>R_depot_unwind>wr_trace_splitC46Stdlib5Lists4List:length_mapC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs4d_hsC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs7hash_ofC5ARocqVerifyHarness?AgentSubmission1B8RT_state6DEP_BKC5ARocqVerifyHarness?AgentSubmission1B<R_deallocate;qchunk_postC5ARocqVerifyHarness?AgentSubmission1B<RT_freestate=depot_ok_monoC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs:depot_hashC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs3bktC46Stdlib5Lists4List:in_map_iffK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C5ARocqVerifyHarness?AgentSubmission1B>R_depot_unwindAmap_unsigned_litsC5ARocqVerifyHarness?AgentSubmission1B<R_deallocate;qchunk_specC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs9depot_putC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs9depot_repC5ARocqVerifyHarness?AgentSubmission3Lib5Frame;munch_transC5ARocqVerifyHarness?AgentSubmission3Lib5Frame;wmono_transC5ARocqVerifyHarness?AgentSubmission1B:R_prim_kit7rwc_appC46Stdlib9micromega;ZifyClasses6eq_iffC5ARocqVerifyHarness?AgentSubmission1B;RT_freelift>fl_ushadow_lenC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA2>fl_CB_of_bytesC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03C5ARocqVerifyHarness?AgentSubmission1B6R_qput4ru8'C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib5Arith8PeanoNat3Nat7add_0_rC5ARocqVerifyHarness?AgentSubmission1B6R_qput;qput_A_postC5ARocqVerifyHarness?AgentSubmission1B6R_qput;qput_A_specC47Corelib5Lists7ListDef6repeatC5ARocqVerifyHarness?AgentSubmission1B6R_qput:qput_frameC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission1B<R_deallocateBqc_depot_ok_put_okC5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs?depot_rep_frameC5ARocqVerifyHarness?AgentSubmission1B<RT_freestate;dep_inv_putC5ARocqVerifyHarness?AgentSubmission1B9RT_freeA28dp_hash1C5ARocqVerifyHarness?AgentSubmission1B9RT_freeSA:segA_ART_sC5ARocqVerifyHarness?AgentSubmission1B8RT_freeS6free_sC5ARocqVerifyHarness?AgentSubmission1B<RT_freestate4ARTcC5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_monoC5ARocqVerifyHarness?AgentSubmission3Lib4Exec7evt_cutC5ARocqVerifyHarness?AgentSubmission3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses5mkrelC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC5ARocqVerifyHarness?AgentSubmission3Lib4Step8ro_cellsC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr04C5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC5ARocqVerifyHarness?AgentSubmission3Lib5FrameBrw_cells_transportC5ARocqVerifyHarness?AgentSubmission3Lib3Arr6u64arrC5ARocqVerifyHarness?AgentSubmission3Lib6ImageA5bsegsC56Stdlib6ZArith4Znat5Nat2Z6inj_leI5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00C5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs7i_q_maxC5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_rwC5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_roC46Stdlib9micromega8ZifyInst7Inj_Z_ZI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01I5ARocqVerifyHarness?AgentSubmission1B<R_depot_defs5depot00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC5ARocqVerifyHarness?AgentSubmission1B8R_thread3tpAC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs4INSTC5ARocqVerifyHarness?AgentSubmission1B;R_asan_defs@deallocate_entryC5ARocqVerifyHarness?AgentSubmission1B8RT_state6T_MAINC5ARocqVerifyHarness?AgentSubmission1B>R_depot_unwind5rng64c5ARocqVerifyHarness?AgentSubmission1B:RT_freeSA29srs_factsI5ARocqVerifyHarness?AgentSubmission1B8RT_state4ckst00K47Corelib4Init9Datatypes4bool02C5ARocqVerifyHarness?AgentSubmission1B6Layout9g_MFHooksC5ARocqVerifyHarness?AgentSubmission1B6Layout<g_asan_flagsI47Corelib7Numbers7BinNums1N00C5ARocqVerifyHarness?AgentSubmission1B<R_deallocate=qchunk_entry'C46Stdlib5Lists4List8map_consC5ARocqVerifyHarness?AgentSubmission1B<R_deallocate;qput_entry'C5ARocqVerifyHarness?AgentSubmission1B5R_m2s;kHighMemEndC5ARocqVerifyHarness?AgentSubmission1B6R_qput:qenq_entryI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition sA_run_post_s (Σ : rtsA) (k : nat) (s : secst) (usp lo : Z) (tr : list Z) (gp s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms = MS (mkR (Z_to_bv 64 0x3af5c) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 QUAR)
                 (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (l_T (lay Σ) + 208))
                 (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (s_mb s + 6128)) (Z_to_bv 64 (s_n s)) a5' a6' a7'
                 (Z_to_bv 64 (s_n s)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (l_T (lay Σ) + 208))
                 (Z_to_bv 64 (s_mb s + 6128)) (Z_to_bv 64 0x100000)
                 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 qenq_entry) fc None m' (seg_rom bsegs)
    /\ ARTc (free_s Σ k s (fst (depot_put (dep Σ) tr))) m'
    /\ mem_inv bsegs m' /\ wmono bsegs m m'
    /\ munch (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp) m m'
    /\ stk bsegs m' lo (usp + -2208)
    /\ qput_frame m' (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x58c1c) (Z_to_bv 64 usp)
         (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
         (Z_to_bv 64 (usp + -81)) s6.

Section SegRunS.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp lo : Z) (tr : list Z) (tb : list word).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis Hhi : K_HIGH_SHADOW_hi <= s_mb s.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
Hypothesis Husp : usp + 16 <= USTACK_TOP.
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x10000 <= usp.
Hypothesis ST : stk bsegs m lo (usp + -2128).
Hypothesis MI : mem_inv bsegs m.
Hypothesis BC : rw_cells bsegs m (usp + -2128) [C8 (Z_to_bv 64 (usp + -2112)); C8 (Z_to_bv 64 (Z.of_nat (length tr)))].
Hypothesis TB : u64arr bsegs m (usp + -2112) (wr_trace tr tb).
Hypothesis HTB : length tb = 255%nat.
Hypothesis Htr : In tr T_MAIN /\ (1 <= length tr <= 5)%nat.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).

Lemma srs_facts : kHighShadowEnd < M /\ M mod 16 = 0 /\ M + 24 <= lo /\ 1 <= n < 2 ^ 32 /\ M + 16 + ru8 n <= MB + MSZ
  /\ (M + 24 <= T + 2824 \/ T + 2840 <= M) /\ (M + 24 <= TCX + 152 \/ TCX + 160 <= M)
  /\ (M + 24 <= DNB \/ DNB + 2 ^ 20 <= M) /\ (M + 24 <= SSB \/ SSB + 2 ^ 23 <= M) /\ MB + MSZ <= l_ACEIL L /\ 1 <= n <= 2 ^ 28
  /\ MB <= M /\ 0 <= ru8 n / 8.
Proof using HA Hk Hhi HLO.
ltac2:(KReplay.run1 (kr_t_RT_freeSA2 ()) ["SegRunS"] "p'0h01Hh14__x1h24__x2h32Hah47__arithh54__ffh67__sat35h77__sat36h87__sat37h97__sat38h:7__sat39h;7__sat40h<7__sat41h=7__sat42h>7__sat43h?7__sat44h@7__sat45hA7__sat46hB8__varmaphC5__withD4__x3hE4__x4hF4__x5hG4__x6hH2_HhI3_H0hJ3_H1hK3_H2hL7__sat47hM7__sat48hN1ghO1shP2HGhQ2HShR3HSFhS3Hn1hT3Hn2hU2K1hV3K10hW3K11hX3K12hY3K13hZ3K14h[3K15h\3K16h]3K17h^3K18h_3K19h`2K2ha3K20hb3K21hc3K22hd3K23he3K24hf3K25hg3K26hh3K27hi3K28hj3K29hk2K3hl3K30hm3K31hn3K32ho3K33hp3K34hq2K4hr2K5hs2K6ht2K7hu2K8hv2K9hw2Q7hx2QXhy3_H3hz3_H4h{3_H5h|1bh}2gnh~1ji002k'i012k1i022k2i032s'i042s1i052s2i061xp%0p%1p%2p&0p;6p;1p;2p;3p;5p;4p;7p;8p10000p4p7210p1000\p4p710p8g001:k60YTg0021k10XTg002dk10FTg003Yj21Tg0045j12Tg004Zj23Tg0057k101Tg005nj1|Tg006bj16Tg007@j15Tg007ej2KTg008Bj1UTg0096j1WTg009ij1VTg00:]k10ITg00;Pk10ETg00<Ek10?Tg00=:k10<Tg00>0k206Tg00>Mj1ZTg00??k202Tg00?_R0j20Tg00@:j2RTg00@Vj1~Tg00AKj3}Tg00BDj1{Tg00C9j5zTg00D3j2yTg00DSj1xTg00E5k10WTg00F3j3gTg00FQj4wTg00G1j2oTg00GSj3BTg00Gmk10VTg00H`j1nTg00I9j1ETg00IXj2vTg00J2k10STg00Jkk10RTg00Kbk10QTg00LXk10PTg00MMk20OTg00Mmk10MTg00NMk10LTg00OEj2dTg00O_j1uTg00P?j1tTg00P_j3sTg00QWj4LTg00RLk10KTg00SAk30JTg00S^k30HTg00T;j3_Tg00T\k10GTg00UQk10DTg00VFk10CTg00W8j3rTg00WOk30BTg00X1k50ATg00XRk60@Tg00Xmj2HTg00YUj3JTg00Z9k20>Tg00Zjk20=Tg00[[k10;Tg00\9k10:Tg00\dj2qTg00]Gk105Tg00]ij4ITg00^Tk204Tg00_6k203Tg00_bk307Tg00`Ak408Tg00a3k109Tg00aQj2jTg00b4j2pTg00b]j2iTg00cIj3hTg00cij1cTg00dGj3eTg00djj4^Tg00eEk20NTg00ecj7\Tg00fGj3fTg00fjj8]Tg00gNj4mTg00glk30TTg00hUk70UTg00i9R1f0R2'Rp=9%22#2p=M%22#2#2#2p=;%52#2p=Y%22#2#2#6p=Cf2R3f1R4'3/12p=?1134/d2p=Tf4R5f3R6'11334/12'dp==%52#5p=X1112p=4g00iWR7?B21p=a%22#6p>00%52#5#5#5p=Q20N72p=N1j72p=8P3g00j5R8g00jTR9P9g00k4R:P7P4g00kTR;P2CIg00l;R<F\p=7Af742p=FP4P8P9P9P:P2P<F\p=kP6P8P9P9P:P3P4P2G]p=AP7P3P4P2Cmp=O1q72p=@f5R=P8P9P9P:P5P8P9P9P:P7P6P;P3CIP<F\P4P2G]p=>f6R>P8P9P9P:P=P5P6P8P9P9P:P3P4P2G]G]p=:1p72p=DB0T742p=<P7P7P5P6P3CmP4P2Cmp=PP7Af734P;P2CIp=`1j729f74p=lP5P8P9P9P:P6P8P9P9P:P3P<F\P4P2G]p=bP=P8P9P9P:P5P6P8P9P9P:P7Af734P;P2CIP<F\K0Up=G1142,d3p=[P>P=P5P6P3P4P2C^C^p=Sp,2ΣR<p,1mR;p,1kR8p,1sR?p,2HAR@p,2HkRAJ0Y&0X<RB$0FRC#9S00g00l[RD/1CS01g00mSRE/1CS02g00nQRF#2RG#2RH#2RI#2RJ#2S03#2#M#;RK#2RL#2RM#MRN#;RO#Y#M#Y#;#;#CRP,3CRQ&01BRR'1S04%|BRS,1CS05%6GRT%5HRH#2#5#6RU'KRV,3S%6KS06;?QS07%U?RK#9RS%W?RW#VRX,3KRY/1RRZ%6NS0811DK5TYRNg00o611EK5TYRE11QK9TYCRQ&0IBR[Q06,3[R\/1K5TYR]PY&0EBR^P^%6OS09PKD=S0:PY&0?BR_P_%2O#MRO#6S0;PKD=S0<%5FR`#5Ra#X#Y#;#;#5#6Rb/1WRc%2`S0=#2S0>#2Rd#2#;#CRe&0<WRf;?XS0?11WfS0@%6IRg/1fS0A206fgS0B#4Rhg0103Ri%ZKRj'1S0C%5GS0D#5Rk#5S0E#5Rl#X#Y#CRm,3KRn%6JRJ'3Ro#ZRp,1jS0FQ0B%ZYRj5?pS0G%MkRk#6Rp,KTRq/3iRi,1jS0H%9[S0I11\RS0J%9^S0K11D^S0LQ0D#MS0M#6R\,KTS0N,3^Rj/1RS0O%9_S0P11D_S0QQ0E#6RD,KTS0R,3_Rr/1RS0S11iRS0T%6lRl,KTRi,1RS0U202nJRs#aS0V'0S0W'0S0X'0S0Y'0S0Z'0S0['0S0\'0S0]'0S0^'0S0_'0S0`'0S0a'0S0b'0S0c'0S0d'0S0e'0S0f'0S0g'0S0h'0S0i'0S0j'0S0k'0S0l'0S0m'0S0n'0S0o'0S0p'0S0q'0S0r'0S0s'0S0t'0S0u'0S0v'0P0Q00Q0vg010d/RnQ0V%6dS0w,3nRdp,2loS0x'1S0y%6FS0z/1WS0{Q03#6S0|,KTS0},RWS0~'0S10A?ofYS11Pd%2kRk#2#5#MRo$00S12,3[P[%Xk#CS13PnD=S14Pd%~BS15%5H#CS16'3Q15Q0M#CS17PnD=S1811jn9Td^S1911rn9Td_S1:Q0{%2aS1;#2S1<#6S1=,KTS1>,1WS1?'0S1@11KnS1A/0hS1B'0S1C,0ZS1D'0S1E'0S1F'0S1G'0S1H'0S1I'0S1J'0S1K'0Rd'0RrP2Q00Q0vP0Q01Q0uPrP2Q01Q0uP0Q02Q0tPrP2Q02Q0tP0Q04Q0sPrP2Q04Q0sP0Q05Q0rPrP2Q05Q0rP0Q07Q0qPrP2Q07Q0qP0PSQ0pPrP2Q0pP0PZQ0oPrP2Q0oP0PNQ0nPrP2Q0nP0PEQ0mPrP2Q0mP0PQQ0lPrP2Q0lP0P]Q0kPrP2Q0kP0Q0:Q0jPrP2Q0:Q0jP0Q0<Q0iPrP2Q0<Q0iP0PcQ0hPrP2Q0hP0Q0?Q0gPrP2Q0?Q0gP0Q0@Q0fPrP2Q0@Q0fP0Q0AQ0ePrP2Q0AQ0eP0PhQ0dPrP2Q0dP0Q0CQ0cPrP2Q0CQ0cP0Q0FQ0bPrP2Q0FQ0bP0Q0GQ0aPrP2Q0GQ0aP0Q0HQ0`PrP2Q0HQ0`P0Q0IQ0_PrP2Q0IQ0_P0Q0JQ0^PrP2Q0JQ0^P0Q0KQ0]PrP2Q0KQ0]P0Q0LQ0\PrP2Q0LQ0\P0Q0OQ0[PrP2Q0OQ0[P0Q0PQ0ZPrP2Q0PQ0ZP0Q0QQ0YPrP2Q0QQ0YP0Q0SQ0XPrP2Q0SQ0XP0Q0TQ0WPrP2Q0TQ0WP0Q0UQ0VPrP2Q0UQ0VA}<;@%{<R@P<P2P8P?PADzg011_R;1y77Rj#xRk&0WBRt=gj3P7P7P4P2Cw,oj3BPYP3P3P4PKD=[^}7^|7]~S1L%9Xg012>Ru%xuRv&0V<Rw=gu41ou23BAB;38#nPY%U3RxPx%W3#VPKD=[[_03`00;'0S1M'0S1N,0]S1O,0QS1P,0ES1Q,0NS1R,0ZS1S,0SP0PSQ1SPrP2Q1SP0PZQ1RPrP2Q1RP0PNQ1QPrP2Q1QP0PEQ1PPrP2Q1PP0PQQ1OPrP2Q1OP0P]Q1NPrP2Q1NP0Q1LQ1MPrP2Q1LQ1MP4g0135S1T#ES1U#ES1V#ERxQ15Q08Agjtx,vkO4PYQ15Q15Q08PKD=fNP@P0&0SBS1W&0R<S1X&0Q<S1Y&0P<S1Z'0S1['0S1\PrP2Q1WQ1\P0Q1XQ1[PrP2Q1XQ1[P0Q1YQ1ZPrP2Q1YQ1ZP020Ouw$0Mg013T'1S1]&0L<R@#a%6M9B7@R@'dS1^%uu%tu7Bw#nP@[S1_%W2R@,1b%2O#CS1`,1@'0%U2RO%V@R@5sBPOP@PCPPCLPOP@&0KBRM%Yo#;#;#CRoCL%U4%W4#VB0J772RYB0H772RkCLXNj=_jt'0'0'0'0XOuRy=_uwS1aAguw61ou45BvRvAB;=5#n%U5%W5#V%U6%W6#VCL[\v[`05u`04u`02;`01;P7P7%ZO$0G13O@#Z$0DCw&0C<5rjXOu=_uw'0S1b'0S1c'0S1d'0S1ePrP4Q1]Q1eP0Q1^Q1dPrP2Q1^Q1dP0Q1_Q1cPrP2Q1_Q1cP0Q1aQ1bPrP2Q1aQ1bQ1aAru2wPyP4O1[`06uR<[Q1a\<B0BuywP4P?PuPwP8P?PAI0AJ0@PyP?O1P0Q1`,1WS1f,0cS1gAsBKXPKPXPCPPCLPKPXPMPoCLPKPXPYPkCLXNj=_jt'0'0'0S1hPrP2Q1gP0PcQ1fQ1hPr[P2Q1fQ1h%5L#X#Q#Q#QRL#2#5#X#Q#Q#Q#6R0/RnPd1HTURd%9TRt%4U%9V[[Rj%4TRkg014KRYAJTU4UW3RU%4V\Y^3kRV1HTlRo%4l%9i[\tRMAJTl4VYX3kRl%4i\Y^3kRi1HTpRP%4p%9q[\tRBAJTp4VYX3kRp%4q\Y^3kRq20>nJR?%4n%4JS1i%4s[[Rn20=fgRy%4f%4gPh[[RA1HTDR8%4DQ0R#9[\tRwAJTD4VYX3kRDQ0R#4\Y^3kRu1HT\R<%4\Q0N#9[\tR@AJT\4VYX3kR\Q0N#4\Y^3kROg014gR;#tRv%u;Rz%N4S1j&0;7R{&0:7R|%5L#;#;#;#CRL#8S1k1q7FRF57|S1l&059R9P7%80g015SS1m%8mS1n,FFR}CI,k|CA204|:R:P2P3g016:S1og016ZR~'vQ1o20323;B~dB07714H08R~b5bBbCX1711L2134mS1o,R0[^17P2PKp,3HhiS1pO2b4b6b7b8b9b:b;b<b=b>b?b@bAQ0VQ1KPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPz%N3S1K&097R07O4P{P|P|P|1j71R1%@GRGQ1n'FP9P|P|P1%8JS1nP9A7|1FS1qE>E>P9P|P7PFg017:P1CI,k|R1P9P|P|Q1kPGP9P1E>F:P:P~b5bBbCX17X27Q1o#4Q1i%43[[%a411L6%a6[[[^17^27P2PKPsP>p+01CQ1pO5b4b6b7b8b9b:b;b<b=b>b?b@bAQ0yQ1JPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\PO%ExRs#ER1#ES1J#ES0y#DS1i%D1S1r%DsS1s%DxQ1V#DQ1T,p7'<'<'<'<'<g017aS1T'i=h;vPz%N=S1V?O>0P3P0P4%N>S1tP>P0P6%N5S1uDPDPP{P|P|%8bS1v%@IRIP9P|P|%8gS1w%@HRHP9P|P|PIPHP9P|P|%8eRx%@aRa7`HP9P|P|%@`R`9`FaP9P|P|P`PGP9P|Q1lP9Q0w,l}S1x=7|GS1yCAE>DbDbE>E>E>P:P~b5bBbCX17X27XD7XE7XF7XG711b5Ra11g>S1zf7RH,1>S1{f8Rs=?e>S1|135HS1}/1>11H>11L>R113HmS1~Q0w'3S0w/1sS20[[[[[[[^17^27^D7^E7^F7^G7P2PfPWPXPRQ0xPKf?S0xp+02@S21p+02DS22p+02HS23p+02hS24p,3HLOQ1pO=b4b6b7b8b9b:b;b<b=b>b?b@bAQ10Q1IQ0{Q0~PdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1jP{P|P|Q1vPFP9Q0z#8=7|FE>P:P~b5bBbCX1711b2Q0z/14[^17P2PWp+02LO2b4b6b7b8b9b:b;b<b=b>b?b@bAS0zPdPjPUPVQ0|,HTQ0|#4Q0}#9[\tQ0|=JT4VYX3kQ0}#4\Y^3kPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1jP{P|Q1`#897|FS0|P9P7PFQ1m%8TRbQ03#c5e7CI,k|CAP:P~b5bBbCX17Q1`,12S1`Q0},R4[^17P2PWf@O2S0}b4b6b7b8b9b:b;b<b=b>b?b@bAbLbMC^Q11Q1HPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1K%N67O4S1KP{P|P|A`xG`P9Q1n,F}/FG1FF`57|DbP:P~b5bBbCX17X27XD7A?e43Q1o/3J13467?3[^17^27^D7P2PXPfPKQ23O4b4b6b7b8b9b:b;b<b=b>b?b@bAQ14Q1GPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POQ0y#E#DS0yQ1J#DQ1rQ1sQ1U#D'<'<S1r'<'<Q1T'i=h;vS1sPzQ1uQ1V7O>P3P0P4P0P6Q1tP>P0DPDPS1UP{P|Q1vQ0>#@S0>57|S1JP9P|Q1wQ0=#5#@RJ57|S0=P9P|Q0>=7|JS0>P9P|1FxJ=7|IS1GP9P|P|1FFI=7|GS14P|PGQ06#8PFEGP9P|Q1kQ0D#@57|S1kP9P|Q1lP9P|Q1xQ12,lG57|P|PGQ13#8P}EGCAF:F:F:P:P~b5bBbCX17X27XD7XE7XF7XG7Q1zQ1{Q1|Q1}/1=S1}Q06,3=;[511LHRLQ0wQ12,3sPsQ13Q1~D=\1[[[[[\a^17^27^D7^E7^F7^G7P2PfPWPXPCP[PKQ0xQ21Q22Q23p+02Xp+03<R[Q1pO=b4b6b7b8b9b:b;b<b=b>b?b@bAQ18Q1FPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POQ0yQ1iQ1r'<'<Q1T'i=h;vPzQ1u?O>0P3Q1t9O0>P4P0P6Q1VP>P0DPDPP{P|P|Q1vPJP9P|P|Q14P|PGQ08#8PFEGP9P|Q1wQ1;#@R057|P9P|P|PJP0P9P|P|A`x0IP9P|Q1kP9P|Q1lP9P|Q1xQ16,lG57|P|PGQ17#8P}EGF:DbE>F:E>P:P~b5bBbCX17X27XD7XE7XF7XG71345P3P3Q08P4D=11gH11Hsf9=?eHQ0wQ16,3sPsQ17Q1~D=\1\L[[[[\a^17^27^D7^E7^F7^G7P2PfPWPXPCQ15PKQ0xfcQ21Q22Q23P[Q1pO=b4b6b7b8b9b:b;b<b=b>b?b@bAQ19Q1EPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP<P@P\POP8PwPDPuQ1sPzQ1UP{P|Q1JP9P|Q0=P9P|Q0>P9P|Q1GP9P|P|Q14P|PGQ09#8PFEGP9P|Q1kP9P|Q1lP9P|Q1yP|PGQ0M#c9e7bP}EGCAF:F:F:P:P~b5bBbCX17X27XD7XE7XF7XG7Q1zQ1{Q1|Q1}Q09,3=;[5Q20Q0N,3sQ1~3[\1\L[[[[\a^17^27^D7^E7^F7^G7P2PfPWPXPCP^PKQ0xQ21Q22Q23p+02TP[Q1pO=b4b6b7b8b9b:b;b<b=b>b?b@bAQ1:Q1DPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POQ1sPzQ1UP{P|Q1JP9P|Q0=P9P|Q0>P9P|Q1GP9P|P|Q14P|PGQ0;#8PFEGP9P|Q1kP9P|Q1lP9P|Q1yP|PGQ0E#c9e7bP}EGCAF:F:F:P:P~b5bBbCX17X27XD7XE7XF7XG7Q1zQ1{Q1|Q1}Q0;,3=;[5Q20Q0R,3sQ1~3[\1\L[[[[\a^17^27^D7^E7^F7^G7P2PfPWPXPCP_PKQ0xQ21Q22Q23p+02PP[Q1pO=b4b6b7b8b9b:b;b<b=b>b?b@bAPZQ1CPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1KP{P|1FFG=7|`R`P9P`CAP:P~b5bBbCX17X27XD7A?243A?436[^17^27^D7P2PRPXPKQ24O4b4b6b7b8b9b:b;b<b=b>b?b@bAQ1@Q1BQ0{Q1?Q0zPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POQ1=,HTQ1=#4Q1>#9[\tQ1==JT4VYX3kQ1>#4\Y^3kPvPzQ1jP{P|Q0|P9Q1<#c9e7b97|FCAP:P~b5bBbCX17Q1`Q1>,14[^17Q0}b4b6b7b8b9b:b;b<b=b>b?b@bAbLbMC^Q1APhPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1jP{A7|F}P:P~b5bBbCX17132m,12^17P2PKO1b4b6b7b8b9b:b;b<b=b>b?b@bAPdPjPUPVPoPMPlPiPPPBPpPqP?PnPyPAP8PwPDPuP<P@P\POPvPzQ1jP{P|Q1qP9Q1qCAP:P~b5bBbCX17%42%44[^17P2Q0Bp+02<O2b4b6b7b8b9b:b;b<b=b>b?b@bAFSFSFSFSFSFSPreWHWTXScP4P2O2n2001000010121000000W0P4P2O2n2001000010121000000b0WKWRP4P2O2n2101000010121000000W0WJP4P2O2n2011000010121000000W0WIP4P2O2n2011000010121000000W0WHP4P2O2n2011000010121000000WJWQP4P2O2n2001000010121000000W0WIP4P2O2n2001000010121000000W0WHP4P2O2n2001000010121000000b0bxW{WwP4P2O2n2001000010121000000W0Xz]P4P2O2n2001000010121000000W0XyQP4P2O2n2001000010121000000W0XKEP4P2O2n2011000010121000000W0XJNP4P2O2n2011000010121000000W0XIZP4P2O2n2011000010121000000W0XHSP4P2O2n2011000010121000000b0bPWpWoP4P2O2n2001000010121000000W0WnP4P2O2n2001000010121000000W0WmP4P2O2n2001000010121000000W0WlP4P2O2n2001000010121000000W0WjP4P2O2n2001000010121000000W0WiP4P2O2n2001000010121000000W0WhP4P2O2n2001000010121000000W0WgP4P2O2n2001000010121000000W0WfP4P2O2n2001000010121000000W0WeP4P2O2n2001000010121000000W0WdP4P2O2n2001000010121000000W0WcP4P2O2n2011000010121000000W0WbP4P2O2n2011000010121000000W0WaP4P2O2n2011000010121000000W0X_hP4P2O2n2011000010121000000W0W^P4P2O2n2011000010121000000W0W]P4P2O2n2011000010121000000W0W\P4P2O2n2011000010121000000W0X[cP4P2O2n2011000010121000000W0WZP4P2O2n2011000010121000000W0WYP4P2O2n2011000010121000000W0XX]P4P2O2n2011000010121000000W0XWQP4P2O2n2011000010121000000W0XVEP4P2O2n2011000010121000000W0XvNP4P2O2n2011000010121000000W0XuZP4P2O2n2011000010121000000W0XtSP4P2O2n2011000010121000000W0WsP4P2O2n2011000010121000000W0WrP4P2O2n2011000010121000000W0WqP4P2O2n2011000010121000000W0WkP4P2O2n2011000010121000000W0W`P4P2O2n2011000010121000000W0WUP4P2O2n2011000010121000000b0o"). Qed.

Lemma segA_run_s : forall gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32),
  evt bsegs (sA_run_post_s Σ k s usp lo tr gp s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (Z_to_bv 64 0x58c1c) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16))
             (Z_to_bv 64 INST) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 1) a6 a7
             (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 deallocate_entry) fc None m (seg_rom bsegs)).
Proof using HA Hk Hq Hhi Hsp Husp HLO HLO2 ST MI BC TB HTB Htr.
  intros gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  pose proof (sa_disj Σ m HA) as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).
  pose proof (sr_tcx Σ m HA) as (XC1 & XC3 & XCP & XC4 & XC5 & XCT).
  pose proof (sr_tr tr Htr) as (TRM & TRL & TRR).
  pose proof srs_facts as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).

  destruct (ART_chunk Σ m HA) as [_ CS]. pose proof (CS k s Hk) as X. unfold schunk in X.
  replace (s_mb s + 4096 + 2032) with M in X by lia. replace (s_mb s + 4096 + 2048) with (M + 16) in X by lia.
  destruct X as (SX1 & WrS & LCH & HDR & STSH & SX6 & SHU & SX8). rewrite Hq in HDR, SHU.
  destruct HDR as (b1 & ctx & Hb1 & HD). clear CS.

  pose proof (ART_consts Σ m HA) as (IC & MMG & TC & M2S & PS & SC & CC & ICR).
  destruct ICR as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19 & I20
    & I21 & I22 & I23 & I24 & I25 & I26 & I27 & I28 & I29 & I30 & I31 & I32 & I33 & I34 & I35 & I36 & I37 & I38 & I39 & I40 & I41 & I42 & I43).
  assert (ISTK : stk bsegs m (T + 2768) (T + 3168)) by assumption.
  assert (IMFH : rw_cells bsegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]) by assumption.
  clear I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24 I25 I26 I27 I28 I29 I30
        I31 I32 I33 I34 I35 I36 I37 I38 I39 I40 I41 I42 I43.

  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & DOK & DN & DT & DINV & _).
  pose proof (ART_dep Σ m HA) as DREP. unfold dep_rep in DREP.

  destruct (fl_CB_of_wr m MB MSZ (M + 16) 8 WrS ltac:(lia) ltac:(cbn; lia)) as (uw & UW).
  destruct (fl_two_c8 m (T + 2824) ltac:(destruct (stk_split bsegs m (T + 2768) (T + 2824) (T + 3168) ISTK ltac:(lia)) as [_ X];
                                          destruct (stk_split bsegs m (T + 2824) (T + 2840) (T + 3168) X ltac:(lia)) as [X' _];
                                          replace (T + 2824 + 16) with (T + 2840) by lia; exact X')) as (fr & fd & STS).
  pose proof (bv_unsigned_in_range 8 b1) as Rb1. unfold bv_modulus in Rb1. change (2 ^ Z.of_N 8) with 256 in Rb1.
  assert (Eb : Z_to_bv 8 (bv_unsigned b1) = b1) by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; apply Z.mod_small; exact Rb1).
  rewrite <- Eb in HD. clear Eb.
  assert (RSP : 0 <= usp + -2128 < 2 ^ 64) by (unfold USTACK_TOP in *; lia).

  eapply evt_cut.
  { apply (dealloc_p1_spec (Z_to_bv 64 0x58c1c) (Z_to_bv 64 (usp + -2128)) gp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) a6 a7
             (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx fr fd uw).
    1: exact F1. 1: exact F2. 1: exact F3. 1: exact F4. 1: exact Rb1. 1: exact Hb1. 1: exact HD. 1: exact UW. 1: exact IMFH. 1: exact TC.
    1: exact XC1. 1: clear - XC3 HLO; lia. 1: exact K24. 1: clear - T5; unfold SEGTOP_A in *; lia. 1: clear - K25 HLO; lia. 1: exact STS.
    1: exact F6. 1: exact F7. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; exact ST. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - HLO2; lia.
    1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - Husp; unfold USTACK_TOP in *; lia. 1: exact MI. }
  intros ms2 P2.
  destruct P2 as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & fr' & fd' & m2 & -> & MU2 & WM2 & MI2 & HD2 & UW2 & STS2 & ST2).
  rewrite (unsigned_lit (usp + -2128)) in MU2, ST2 by exact RSP.
  assert (MW2 : munch W m m2).
  { lazymatch type of MU2 with munch ?W2 _ _ => apply (munch_weaken W2 _ m m2); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU2] end. }
  pose proof (ss_consts Σ m k s usp HA Hk Hsp m2 MW2 WM2) as CR2.
  destruct CR2 as (_ & _ & TC2 & _ & _ & _ & _ & ICR2).
  destruct ICR2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J31 & _ & J33 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  lazymatch type of MU2 with munch ?W2 _ _ =>
    apply (rw_cells_transport bsegs W2 m m2 _ _) in BC; [| exact MU2 | exact WM2 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; clear - F3 K25 HLO HLO2 Hsp; repeat split; try exact I; lia];
    apply (u64arr_transport bsegs W2 m m2 _ _) in TB; [| exact MU2 | exact WM2 |];
    [| rewrite wr_trace_length by (rewrite HTB; clear - TRL; lia); rewrite HTB; cbn [disjoint_from]; clear - F3 K25 HLO HLO2 Hsp;
       repeat split; try exact I; lia] end.
  assert (HMS : SEGTOP_A <= M) by (clear - Hhi; unfold K_HIGH_SHADOW_hi, SEGTOP_A, SHB in *; lia).
  lazymatch type of MU2 with munch ?W2 _ _ => apply (dep_rep_transport W2 L (dep Σ) m m2) in DREP; [| exact DOK | exact MU2 | exact WM2 |] end.
  2:{ split; [|split].
      - unfold dsjl. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd disjoint_from]; repeat split; try exact I;
          first [ (left; clear - HMS; unfold SEGTOP_A in *; lia) | (clear - T5 K24; unfold SEGTOP_A in *; lia)
                | (left; clear - Hsp K32 HLO; unfold SEGTOP_A, SHB in *; lia) ].
      - cbn [disjoint_from]. repeat split; try exact I; [clear - F8; lia | clear - ATD; lia | clear - K28 Hsp; lia].
      - cbn [disjoint_from]. repeat split; try exact I; [clear - F9; lia | clear - ATS; lia | clear - K31 Hsp; lia]. }
  rewrite wr_trace_split in TB. replace (usp + -2112) with (usp + -2128 + 16) in BC, TB by lia.
  rewrite <- (length_map (Z_to_bv 64) tr) in BC.

  eapply evt_cut.
  { apply (qchunk_spec (Z_to_bv 64 0x58c1c) (Z_to_bv 64 (usp + -2128)) gp u0 u1 u2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) u3 u4 u5 u6
             (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 u7 u8 u9 u10 F fc m2
             M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx (Z_to_bv 64 18446744069414584320) (dep Σ)
             (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB (map (Z_to_bv 64) tr) (skipn (length tr) tb));
      try assumption; rewrite ?(unsigned_lit (usp + -2128)) by exact RSP.
    all: try exact ST2.
    all: try (clear - F3 K25 HLO; lia).
    all: try (clear - XC3 HLO; lia).
    all: try (clear - T5; unfold SEGTOP_A in *; lia).
    all: try (clear - HLO2; lia). all: try (clear - Husp; unfold USTACK_TOP in *; lia).
    all: try (rewrite length_map; clear - TRL; lia).
    all: try (rewrite <- wr_trace_split, wr_trace_length by (rewrite HTB; clear - TRL; lia); exact HTB).
    all: try (exact (depot_ok_mono _ _ _ _ _ DOK HLO)).
    all: try (rewrite length_map; clear - DT TRL; lia).
    all: try (rewrite map_unsigned_lits by exact TRR; unfold DEP_BK; right; apply in_map_iff; exists tr; split; [reflexivity | exact TRM]). }
  intros ms3 P3.
  destruct P3 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & m3 & -> & MU3 & WM3 & MI3 & W16 & REP3 & TB3 & ST3).
  rewrite (unsigned_lit (usp + -2128)) in MU3, ST3 by exact RSP.
  assert (MW3 : munch W m m3).
  { apply (munch_trans _ m m2 m3 MW2).
    lazymatch type of MU3 with munch ?W3 _ _ => apply (munch_weaken W3 _ m2 m3); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU3] end. }
  pose proof (wmono_trans bsegs _ _ _ WM2 WM3) as WM23.
  pose proof (ss_consts Σ m k s usp HA Hk Hsp m3 MW3 WM23) as CR3.
  destruct CR3 as (_ & _ & _ & _ & PS3 & _ & _ & ICR3).
  destruct ICR3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & K23' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K35' & K36' & _ & _ & _ & _ & _ & _ & _).
  apply (rwc_app bsegs _ _ [C8 (Z_to_bv 64 268435456)]) in K35'. destruct K35' as [QM K35']. cbn [cells_size csize Nat.add] in K35'.
  apply (rwc_app bsegs _ _ [C8 (Z_to_bv 64 241591905)]) in K35'. destruct K35' as [_ QC]. cbn [cells_size csize Nat.add] in QC.
  change (i_q_max + Z.of_nat 8 + Z.of_nat 8) with 846400 in QC. change i_q_max with 846384 in QM.

  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (rw_cells_transport bsegs W3 m2 m3 _ _) in HD2; [| exact MU3 | exact WM3 |];
    [| cbn [disjoint_from cells_size csize Nat.add];
       repeat split; try exact I;
       first [ (left; clear; lia) | (right; clear - HMS; unfold SEGTOP_A in *; lia) | (clear - F8; lia) | (clear - F9; lia)
             | (left; clear - F3 HLO HLO2 Hsp; lia) ] ] end.

  assert (SHC : rw_cells bsegs m (shad (M + 16)) [CB (length (ushadow n)) (ushadow n)]).
  { apply (fl_CB_of_bytes m _ _ _ _ SHU STSH K21). rewrite fl_ushadow_len by lia. exact K22. }
  replace (length (ushadow n)) with (Z.to_nat (ru8' n / 8)) in SHC by (unfold ru8'; pose proof (fl_ushadow_len n ltac:(lia)) as U; unfold ru8 in U; lia).
  lazymatch type of MU2 with munch ?W2 _ _ =>
    apply (rw_cells_transport bsegs W2 m m2 _ _) in SHC; [| exact MU2 | exact WM2 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (unfold ru8'; apply Z.div_pos; lia);
       change (ru8' n) with (ru8 n); repeat split; try exact I;
       first [ (left; clear - Hhi K21 K22 K23 K19; unfold K_HIGH_SHADOW_hi, SHB in *; lia)
             | (clear - T4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (left; clear - K22 K23 K32 HLO Hsp; unfold SHB in *; lia) ] ] end.
  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (rw_cells_transport bsegs W3 m2 m3 _ _) in SHC; [| exact MU3 | exact WM3 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (unfold ru8'; apply Z.div_pos; lia);
       change (ru8' n) with (ru8 n); repeat split; try exact I;
       first [ (left; clear - Hhi K21 K22 K23 K19; unfold K_HIGH_SHADOW_hi, SHB in *; lia) | (right; clear - K20 K21; unfold SHB in *; lia)
             | (clear - D4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (clear - S4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (left; clear - K22 K23 K32 HLO Hsp; unfold SHB in *; lia) ] ] end.

  eapply evt_mono.
  { apply (qput_A_spec (Z_to_bv 64 0x58c1c) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) v0 v1 v2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) v3 v4
             (Z_to_bv 64 0x58bac) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 v5 v6 v7 v8 F fc m3
             (T + 80) (T + 208) (usp + -2128) M n (bv_unsigned b1) lo ctx (ushadow n)); try assumption; rewrite ?(unsigned_lit (usp + -2128)) by exact RSP.
    all: try exact ST3.
    all: try (change (ru8' n) with (ru8 n); clear - F5 F10 K33; unfold kHighMemEnd; lia).
    all: try (change (ru8' n) with (ru8 n); clear - F5 F10 HLO; lia).
    all: try (clear - HLO2; lia).
    all: try (clear - HLO K32; unfold kHighShadowEnd, SHB in *; lia).
    all: try (clear - F1 F3; lia). }
  intros ms4 P4.
  destruct P4 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & m4 & -> & MU4 & WM4 & MI4 & SH4 & FR4 & ST4).
  rewrite (unsigned_lit (usp + -2128)) in MU4, ST4, FR4 by exact RSP.
  assert (MW4 : munch W m m4).
  { apply (munch_trans _ m m3 m4 MW3).
    lazymatch type of MU4 with munch ?W4 _ _ => apply (munch_weaken W4 _ m3 m4); [unfold W_A1; clear - Hsp; change (ru8' n) with (ru8 n); solve_sub_fp | exact MU4] end. }
  pose proof (wmono_trans bsegs _ _ _ WM23 WM4) as WM24.

  assert (HQ : qhdr3 m4 M n).
  { lazymatch type of MU4 with munch ?W4 _ _ =>
      apply (rw_cells_transport bsegs W4 m3 m4 _ _) in HD2; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; change (ru8' n) with (ru8 n); repeat split; try exact I;
         first [ (right; clear - Hhi K21 K22 K23 K19; unfold K_HIGH_SHADOW_hi, SHB in *; lia) | (left; clear - F3 HLO HLO2 Hsp; lia) ] ];
      apply (rw_cells_transport bsegs W4 m3 m4 _ _) in W16; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; change (ru8' n) with (ru8 n); repeat split; try exact I;
         first [ (right; clear - Hhi K21 K22 K23 K19; unfold K_HIGH_SHADOW_hi, SHB in *; lia) | (left; clear - F3 HLO HLO2 Hsp; lia) ] ] end.
    exists (Z_to_bv 8 (bv_unsigned b1)), ctx, (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr))))).
    split; [rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; rewrite (Z.mod_small (bv_unsigned b1) 256) by exact Rb1; exact Hb1|].
    change [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 (bv_unsigned b1)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx;
            C8 (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr)))))]
      with ([C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 (bv_unsigned b1)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ++
            [C8 (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr)))))]).
    apply rwc_app. split; [exact HD2|]. cbn [cells_size csize Nat.add]. exact W16. }

  rewrite map_unsigned_lits in REP3 by exact TRR.
  lazymatch type of MU4 with munch ?W4 _ _ =>
    apply (depot_rep_frame _ _ _ _ lo W4 m3 m4) in REP3; [| | exact MU4 | exact WM4 | | | | | |] end.
  2:{ apply (qc_depot_ok_put_ok _ _ _ _ _ (depot_ok_mono _ _ _ _ _ DOK HLO) DN). clear - DT TRL; lia. }
  all: try (cbn [disjoint_from]; change (ru8' n) with (ru8 n); repeat split; try exact I;
            first [ (right; clear - K20 K21; unfold SHB in *; lia) | (left; clear - K27 K32 HLO Hsp; unfold SEGTOP_A, SHB in *; lia)
                  | (clear - D4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
                  | (clear - S4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
                  | (left; clear - K28 Hsp; lia) | (left; clear - K31 Hsp; lia) ]).
  pose proof (segA_ART_s Σ m k s usp HA Hk Hq Hsp m4 (fst (depot_put (dep Σ) tr)) MW4 WM24 HQ SH4 REP3
                (qc_depot_ok_put_ok (dep Σ) tr DNB SSB (l_ACEIL L) DOK DN ltac:(clear - DT TRL; lia)) (dep_inv_put (dep Σ) tr DINV TRM ltac:(clear - TRL; lia))
                (dp_hash1 _ _ DINV)) as ART4.
  unfold sA_run_post_s. do 10 eexists. exists m4. split.
  { rewrite (unsigned_lit (usp + -2128)) by exact RSP. replace (usp + -2128 + -80) with (usp + -2208) by lia. reflexivity. }
  split; [exact ART4|]. split; [exact MI4|]. split; [exact WM24|]. split; [exact MW4|].
  split; [replace (usp + -2208) with (usp + -2128 - 80) by lia; exact ST4|].
  replace (usp + -2208) with (usp + -2128 - 80) by lia. exact FR4.
Qed.

End SegRunS.
