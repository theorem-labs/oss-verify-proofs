(*                   (B 1.4): the GOT word slots         ->         and         ->         moved in its replayed proofs (kr_rowswap one-cell rows;        's map) *)
(*                              B twin:                    md5         ;               's pipeline + kr_rowswap        :5:2:        on B. *)
(* w5b-carry (          ): A/RT_freeSA3.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/RT_freeSA3.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* reloc-w5rta                                  *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import StrFun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_leaves.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_tlsgetaddr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_intalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_deallocate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qput.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_free.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_unwind.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malpre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sites.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_freeSA3 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeSA6ss_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4s_mbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3s_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4smszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs3ru8C56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo0:geo_of_ARTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo06geo_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit6dk_mapI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>startup_grantsC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3secC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes3nat02K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_wfC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8sec_nresI47Corelib4Init5Logic2or00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndI47Corelib5Lists7ListDef6Forall00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_dnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_upC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awC46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List<nth_error_InC47Corelib4Init5Logic5proj1K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init5Logic3and01K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiK47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s:kLowMemEndI47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5secst00K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7SEC_MAXI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op201I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSA2=sA_run_post_sK47Corelib7Numbers7BinNums1Z03C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7sa_disjC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA26sr_tcxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA25sr_trI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9ART_chunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6schunkC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs4shdrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem5wr_atC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs3lchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_quarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5qhdr3C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs4ahdrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5fdrunC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow7ushadowC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic6eq_indC45stdpp9bitvector;definitions;bv_unsignedK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell03K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02I47Corelib4Init5Logic2ex00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:ART_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_leaves;stack_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:icells_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ART_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5rt_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7quar_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_countC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7ART_depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7dep_repC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2;fl_CB_of_wrK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_splitC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA29fl_two_c8C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_deallocate?dealloc_p1_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSL1Adealloc_p1_spec_LC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA4W_A1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit;all_coveredC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit>sub_fp_coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeSA9ss_constsC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_unwind_defs8wr_traceC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_unwind_defs?wr_trace_lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr@u64arr_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans4dsjlK47Corelib4Init5Logic2or01K47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_transAdep_rep_transportC47Corelib5Lists7ListDef3mapC47Corelib5Lists7ListDef5skipnC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>R_depot_unwind>wr_trace_splitC46Stdlib5Lists4List:length_mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs4d_hsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs7hash_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6DEP_BKC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_deallocate;qchunk_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate=depot_ok_monoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs:depot_hashC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3bktC46Stdlib5Lists4List:in_map_iffK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>R_depot_unwindAmap_unsigned_litsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSL3=qchunk_spec_LC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs9depot_putC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs9depot_repC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit7rwc_appC46Stdlib9micromega;ZifyClasses6eq_iffC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_freelift>fl_ushadow_lenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2>fl_CB_of_bytesC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6R_qput4ru8'C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib5Arith8PeanoNat3Nat7add_0_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6R_qput;qput_A_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSL2=qput_A_spec_LC47Corelib5Lists7ListDef6repeatC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6R_qput:qput_frameC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_deallocateBqc_depot_ok_put_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs?depot_rep_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate;dep_inv_putC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA28dp_hash1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeSA:segA_ART_sC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeS6free_sC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate4ARTcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8ro_cellsC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u64arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsC56Stdlib6ZArith4Znat5Nat2Z6inj_leI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs7i_q_maxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_rwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_roC46Stdlib9micromega8ZifyInst7Inj_Z_ZI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5depot00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_asan_defs@deallocate_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6T_MAINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>R_depot_unwind5rng64c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSA3;srs_facts_LI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00K47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout9g_MFHooksC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout<g_asan_flagsI47Corelib7Numbers7BinNums1N00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_deallocate=qchunk_entry'C46Stdlib5Lists4List8map_consC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_deallocate;qput_entry'C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s;kHighMemEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6R_qput:qenq_entryI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep5ART_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7call_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9unwind_chC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_malpre8mp_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSA3;segA_post_sC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_malpre9mp_layoutC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface6rt_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ART_iaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_intalloc8ia_stateC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_sites?site_trace_mainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_unwind_defs;chain_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_ubegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_asan_free=free_pre_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_asan_free=free_pre_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_freelift6fn_ARTc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSA3;segA_run_sLC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_freeSA2:segA_run_sC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2:icpt_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface;live_removeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7aclientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2Caclient_live_removeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_freelift9fn_clientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeSA9ss_clientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2Dicpt_frame_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8entry_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_unwind_defs<unwind_traceC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7rt_presC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutBg_GOT_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutDg_rss_limit_exceededC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout=g_asan_initedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutJg_malloc_context_size_cellC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface6e_freeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8RT_STACKC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:USTACK_TOPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_asan_free7free_pcI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4rtsA00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3RTAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_tlsgetaddr>g_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9STACK_WINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9PC_MALLOCC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7PC_FREEC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9PC_CALLOC".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section SegRunSL.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp lo : Z) (tr : list Z) (tb : list word).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis Hlow : s_mb s + smsz (s_n s) <= K_LOW_SHADOW_lo.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
Hypothesis Husp : usp + 16 <= USTACK_TOP.
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x10000 <= usp.
Hypothesis ST : stk asegs m lo (usp + -2128).
Hypothesis MI : mem_inv asegs m.
Hypothesis BC : rw_cells asegs m (usp + -2128) [C8 (Z_to_bv 64 (usp + -2112)); C8 (Z_to_bv 64 (Z.of_nat (length tr)))].
Hypothesis TB : u64arr asegs m (usp + -2112) (wr_trace tr tb).
Hypothesis HTB : length tb = 255%nat.
Hypothesis Htr : In tr T_MAIN /\ (1 <= length tr <= 5)%nat.
Hypothesis Hq28 : s_n s <= QMAX_G.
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

Lemma srs_facts_L0 : 0x5ff000 <= M /\ M mod 16 = 0 /\ M + 24 <= lo /\ 1 <= n < 2 ^ 32 /\ M + 16 + ru8 n <= MB + MSZ
  /\ (M + 24 <= T + 2824 \/ T + 2840 <= M) /\ (M + 24 <= TCX + 152 \/ TCX + 160 <= M)
  /\ (M + 24 <= DNB \/ DNB + 2 ^ 20 <= M) /\ (M + 24 <= SSB \/ SSB + 2 ^ 23 <= M) /\ MB + MSZ <= l_ACEIL L /\ 1 <= n <= 2 ^ 30
  /\ MB <= M /\ 0 <= ru8 n / 8 /\ M + 16 + ru8 n <= kLowMemEnd + 1.
Proof using HA Hk Hlow HLO.
  (*            re-derived by tactic from                                                           srs_facts_L l.52-61 (donor statement differs beyond numerals (2 hunk(s)); 0 body numeral place(s) mapped to this statement, donor names renamed bsegs->asegs); the stored proof no longer matched the relayed text. Statement unchanged. *)
  clear - HA Hk Hlow HLO.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  pose proof (geo_of_ART Σ m HA) as HG.
  pose proof (dk_map Σ HG k s Hk) as (_ & _ & _ & _ & _ & _ & Q7 & _). pose proof (Q7 3%nat TCX 0x10000 eq_refl) as QX.
  pose proof HG as (_ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hk)) as ((Hn1 & Hn2) & _).
  assert (HMB : SEGTOP_A <= MB) by (clear - K7 K9 K15 K16 K17; unfold SEGTOP_A in *; lia).
  unfold kLowMemEnd, K_LOW_SHADOW_lo, SEGTOP_A, SHB, SEC_NMAX in *. repeat split; lia.
Qed.

(**                         (the widening, free half): the ENQUEUE case of the low-shadow secondary free, as
    RT_freeSA2.srs_facts (Put enqueues only when n <= QMAX_G; a larger chunk takes the pass-through). *)
Lemma srs_facts_L : 0x5ff000 <= M /\ M mod 16 = 0 /\ M + 24 <= lo /\ 1 <= n < 2 ^ 32 /\ M + 16 + ru8 n <= MB + MSZ
  /\ (M + 24 <= T + 2824 \/ T + 2840 <= M) /\ (M + 24 <= TCX + 152 \/ TCX + 160 <= M)
  /\ (M + 24 <= DNB \/ DNB + 2 ^ 20 <= M) /\ (M + 24 <= SSB \/ SSB + 2 ^ 23 <= M) /\ MB + MSZ <= l_ACEIL L /\ 1 <= n <= 2 ^ 28
  /\ MB <= M /\ 0 <= ru8 n / 8 /\ M + 16 + ru8 n <= kLowMemEnd + 1.
Proof using HA Hk Hlow HLO Hq28.
  pose proof srs_facts_L0 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
  pose proof Hq28 as HQ. unfold QMAX_G in HQ.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10
           (conj _ (conj H12 (conj H13 H14))))))))))))).
  clear - H11 HQ. lia.
Qed.

Lemma segA_run_sL : forall gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32),
  evt asegs (sA_run_post_s Σ k s usp lo tr gp s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16))
             (Z_to_bv 64 INST) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 1) a6 a7
             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 deallocate_entry) fc None m (seg_rom asegs)).
Proof using HA Hk Hq Hlow Hsp Husp HLO HLO2 ST MI BC TB HTB Htr Hq28.
  (*            re-derived by tactic from                                                      segA_run_sL l.137-317 (donor statement up to relay-moved numerals (6 body place(s) mapped to this statement)); the stored proof no longer matched the relayed text. Statement unchanged. *)
  (*              re-derived by tactic from                                                           segA_run_sL l.73-249 (env94 statement up to relay-moved numerals (6 body place(s) mapped to this statement)); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  pose proof (sa_disj Σ m HA) as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).
  pose proof (sr_tcx Σ m HA) as (XC1 & XC3 & XCP & XC4 & XC5 & XCT).
  pose proof (sr_tr tr Htr) as (TRM & TRL & TRR).
  pose proof srs_facts_L as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).

  destruct (ART_chunk Σ m HA) as [_ CS]. pose proof (CS k s Hk) as X. unfold schunk in X.
  replace (s_mb s + 4096 + 2032) with M in X by lia. replace (s_mb s + 4096 + 2048) with (M + 16) in X by lia.
  destruct X as (SX1 & WrS & LCH & HDR & STSH & SX6 & SHU & SX8). rewrite Hq in HDR, SHU.
  destruct HDR as (b1 & ctx & Hb1 & HD). clear CS.

  pose proof (ART_consts Σ m HA) as (IC & MMG & TC & M2S & PS & SC & CC & ICR).
  destruct ICR as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19 & I20
    & I21 & I22 & I23 & I24 & I25 & I26 & I27 & I28 & I29 & I30 & I31 & I32 & I33 & I34 & I35 & I36 & I37 & I38).
  assert (ISTK : stk asegs m (T + 2768) (T + 3168)) by assumption.
  assert (IMFH : rw_cells asegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]) by assumption.
  clear I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24 I25 I26 I27 I28 I29 I30
        I31 I32 I33 I34 I35 I36 I37 I38.

  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & DOK & DN & DT & DINV & _).
  pose proof (ART_dep Σ m HA) as DREP. unfold dep_rep in DREP.

  destruct (fl_CB_of_wr m MB MSZ (M + 16) 8 WrS ltac:(lia) ltac:(cbn; lia)) as (uw & UW).
  destruct (fl_two_c8 m (T + 2824) ltac:(destruct (stk_split asegs m (T + 2768) (T + 2824) (T + 3168) ISTK ltac:(lia)) as [_ X];
                                          destruct (stk_split asegs m (T + 2824) (T + 2840) (T + 3168) X ltac:(lia)) as [X' _];
                                          replace (T + 2824 + 16) with (T + 2840) by lia; exact X')) as (fr & fd & STS).
  pose proof (bv_unsigned_in_range 8 b1) as Rb1. unfold bv_modulus in Rb1. change (2 ^ Z.of_N 8) with 256 in Rb1.
  assert (Eb : Z_to_bv 8 (bv_unsigned b1) = b1) by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; apply Z.mod_small; exact Rb1).
  rewrite <- Eb in HD. clear Eb.
  assert (RSP : 0 <= usp + -2128 < 2 ^ 64) by (unfold USTACK_TOP in *; lia).

  eapply evt_cut.
  { apply (dealloc_p1_spec_L (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) a6 a7
             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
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
    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J31 & _ & J33 & _ & _ & _ & _ & _).
  lazymatch type of MU2 with munch ?W2 _ _ =>
    apply (rw_cells_transport asegs W2 m m2 _ _) in BC; [| exact MU2 | exact WM2 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; clear - F3 K25 HLO HLO2 Hsp; repeat split; try exact I; lia];
    apply (u64arr_transport asegs W2 m m2 _ _) in TB; [| exact MU2 | exact WM2 |];
    [| rewrite wr_trace_length by (rewrite HTB; clear - TRL; lia); rewrite HTB; cbn [disjoint_from]; clear - F3 K25 HLO HLO2 Hsp;
       repeat split; try exact I; lia] end.
  assert (HMS : SEGTOP_A <= M) by (clear - F1; unfold SEGTOP_A in *; lia).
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
  { apply (qchunk_spec_L (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp u0 u1 u2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) u3 u4 u5 u6
             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 u7 u8 u9 u10 F fc m2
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
    (*              this tree's DEP_BK is the whole bucket range R_depot_bk.BK_ALL (env94's listed the trace buckets). *)
    all: try (rewrite map_unsigned_lits by exact TRR; unfold DEP_BK; exact (R_depot_bk.in_BK_ALL_bkt _)). }
  intros ms3 P3.
  destruct P3 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & m3 & -> & MU3 & WM3 & MI3 & W16 & REP3 & TB3 & ST3).
  rewrite (unsigned_lit (usp + -2128)) in MU3, ST3 by exact RSP.
  assert (MW3 : munch W m m3).
  { apply (munch_trans _ m m2 m3 MW2).
    lazymatch type of MU3 with munch ?W3 _ _ => apply (munch_weaken W3 _ m2 m3); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU3] end. }
  pose proof (wmono_trans asegs _ _ _ WM2 WM3) as WM23.
  pose proof (ss_consts Σ m k s usp HA Hk Hsp m3 MW3 WM23) as CR3.
  destruct CR3 as (_ & _ & _ & _ & PS3 & _ & _ & ICR3).
  destruct ICR3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & K23' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K35' & K36' & _ & _).
  apply (rwc_app asegs _ _ [C8 (Z_to_bv 64 268435456)]) in K35'. destruct K35' as [QM K35']. cbn [cells_size csize Nat.add] in K35'.
  apply (rwc_app asegs _ _ [C8 (Z_to_bv 64 241591905)]) in K35'. destruct K35' as [_ QC]. cbn [cells_size csize Nat.add] in QC.
  (*              i_q_max is a relay-moved image place in this tree: its value is computed here, not written. *)
  let v := eval vm_compute in (i_q_max + Z.of_nat 8 + Z.of_nat 8) in change (i_q_max + Z.of_nat 8 + Z.of_nat 8) with v in QC.
  let v := eval vm_compute in i_q_max in change i_q_max with v in QM.

  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (rw_cells_transport asegs W3 m2 m3 _ _) in HD2; [| exact MU3 | exact WM3 |];
    [| cbn [disjoint_from cells_size csize Nat.add];
       repeat split; try exact I;
       first [ (left; clear; lia) | (right; clear - HMS; unfold SEGTOP_A in *; lia) | (clear - F8; lia) | (clear - F9; lia)
             | (left; clear - F3 HLO HLO2 Hsp; lia) ] ] end.

  assert (SHC : rw_cells asegs m (shad (M + 16)) [CB (length (ushadow n)) (ushadow n)]).
  { apply (fl_CB_of_bytes m _ _ _ _ SHU STSH K21). rewrite fl_ushadow_len by lia. exact K22. }
  replace (length (ushadow n)) with (Z.to_nat (ru8' n / 8)) in SHC by (unfold ru8'; pose proof (fl_ushadow_len n ltac:(lia)) as U; unfold ru8 in U; lia).
  lazymatch type of MU2 with munch ?W2 _ _ =>
    apply (rw_cells_transport asegs W2 m m2 _ _) in SHC; [| exact MU2 | exact WM2 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (unfold ru8'; apply Z.div_pos; lia);
       change (ru8' n) with (ru8 n); repeat split; try exact I;
       first [ (right; clear - Hlow K16 K18 K20 K21; unfold K_LOW_SHADOW_lo, SHB in *; lia)
             | (clear - T4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (left; clear - K22 K23 K32 HLO Hsp; unfold SHB in *; lia) ] ] end.
  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (rw_cells_transport asegs W3 m2 m3 _ _) in SHC; [| exact MU3 | exact WM3 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (unfold ru8'; apply Z.div_pos; lia);
       change (ru8' n) with (ru8 n); repeat split; try exact I;
       first [ (right; clear - Hlow K16 K18 K20 K21; unfold K_LOW_SHADOW_lo, SHB in *; lia) | (right; clear - K20 K21; unfold SHB in *; lia)
             | (clear - D4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (clear - S4 K20 K21 K22 K23 K19; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia)
             | (left; clear - K22 K23 K32 HLO Hsp; unfold SHB in *; lia) ] ] end.

  eapply evt_mono.
  { apply (qput_A_spec_L (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) v0 v1 v2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) v3 v4
             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 v5 v6 v7 v8 F fc m3
             (T + 80) (T + 208) (usp + -2128) M n (bv_unsigned b1) lo ctx (ushadow n)); try assumption; rewrite ?(unsigned_lit (usp + -2128)) by exact RSP.
    all: try exact ST3.
    all: try (change (ru8' n) with (ru8 n); clear - F5 F10 K33; unfold kHighMemEnd; lia).
    all: try (change (ru8' n) with (ru8 n); clear - F5 F10 HLO; lia).
    all: try (clear - HLO2; lia).
    all: try (clear - HLO K32; unfold kHighShadowEnd, SHB in *; lia).
    all: try (clear - HLO K3 K4; unfold kHighShadowEnd, K_HIGH_SHADOW_hi in *; lia).
    all: try (split; [exact F1 | change (ru8' n) with (ru8 n); exact F14]). }
  intros ms4 P4.
  destruct P4 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & m4 & -> & MU4 & WM4 & MI4 & SH4 & FR4 & ST4).
  rewrite (unsigned_lit (usp + -2128)) in MU4, ST4, FR4 by exact RSP.
  assert (MW4 : munch W m m4).
  { apply (munch_trans _ m m3 m4 MW3).
    lazymatch type of MU4 with munch ?W4 _ _ => apply (munch_weaken W4 _ m3 m4); [unfold W_A1; clear - Hsp; change (ru8' n) with (ru8 n); solve_sub_fp | exact MU4] end. }
  pose proof (wmono_trans asegs _ _ _ WM23 WM4) as WM24.

  assert (HQ : qhdr3 m4 M n).
  { lazymatch type of MU4 with munch ?W4 _ _ =>
      apply (rw_cells_transport asegs W4 m3 m4 _ _) in HD2; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; change (ru8' n) with (ru8 n); repeat split; try exact I;
         first [ (left; clear - Hlow K16 K18 K20 K21; unfold K_LOW_SHADOW_lo, SHB in *; lia) | (left; clear - F3 HLO HLO2 Hsp; lia) ] ];
      apply (rw_cells_transport asegs W4 m3 m4 _ _) in W16; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; change (ru8' n) with (ru8 n); repeat split; try exact I;
         first [ (left; clear - Hlow K16 K18 K20 K21; unfold K_LOW_SHADOW_lo, SHB in *; lia) | (left; clear - F3 HLO HLO2 Hsp; lia) ] ] end.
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

End SegRunSL.

Definition segA_post_s (Σ : rtsA) (k : nat) (s : secst) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (tr : list Z) (t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms = MS (mkR (Z_to_bv 64 0x3a378) (Z_to_bv 64 (bv_unsigned sp + -2208)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 QUAR)
                 (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (l_T (lay Σ) + 208))
                 (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (s_mb s + 6128)) (Z_to_bv 64 (s_n s)) a5' a6' a7'
                 (Z_to_bv 64 (s_n s)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (l_T (lay Σ) + 208))
                 (Z_to_bv 64 (s_mb s + 6128)) (Z_to_bv 64 0x100000)
                 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 qenq_entry) fc None m' (seg_rom asegs)
    /\ ARTc (free_s Σ k s (fst (depot_put (dep Σ) tr))) m'
    /\ (In tr T_MAIN /\ (1 <= length tr <= 5)%nat)
    /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo (bv_unsigned sp + -2208)
    /\ rt_pres (live_remove (s_ubeg s) (live Σ)) (frames Σ) (bv_unsigned sp) m m'
    /\ icpt_frame m' (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5
    /\ qput_frame m' (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x57aa0)
         (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
         (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
    /\ fsb_keep (lay Σ) m m'.

Theorem segA_evt_s : forall (Σ : rtsA) (k : nat) (s : secst)
    (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) (lo : Z),
  ART_A Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_ch m ra s0 sp ->
  nth_error (sec Σ) k = Some s -> s_quar s = false -> s_n s <= QMAX_G ->
  evt asegs (segA_post_s Σ k s ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (entry_st ra sp gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 (Z_to_bv 64 (s_ubeg s)) a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).
Proof.
  (*            re-derived by tactic from                                                      segA_evt_s l.349-405 (donor statement up to relay-moved numerals (0 body place(s) mapped to this statement)); the stored proof no longer matched the relayed text. Statement unchanged. *)
  (*              re-derived by tactic from                                                           segA_evt_s l.280-331 (env94 statement differs beyond numerals (1 hunk(s)); 0 body numeral place(s) mapped to this statement); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros Σ k s ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    ART0 MI0 CALL UWOK Hk Hq Hq28.
  pose proof (mp_cells Σ m ART0) as (G60 & GCF & _ & _ & AI & MCS & _ & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout Σ m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  destruct CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (ss_geo Σ m k s ART0 Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  destruct (ART_ia Σ m ART0) as (b & IS).
  destruct (site_trace_main m free_pc (l_top (lay Σ) - 0x800000) (l_top (lay Σ)) ra s0 sp ltac:(right; left; reflexivity) UWOK ltac:(clear - Htop; lia))
    as (ch & tr & CHC & TR & Htr1 & Htr2).
  assert (Htr : In tr T_MAIN /\ (1 <= length tr <= 5)%nat) by (split; [exact Htr1 | exact Htr2]).
  clear Htr1 Htr2.
  eapply evt_cut.
  { apply (free_pre_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             (s_ubeg s) (l_TCX (lay Σ)) (l_T (lay Σ)) (l_top (lay Σ)) (l_top (lay Σ) - 0x800000) lo b ch tr);
      try assumption.
    all: try (unfold s_ubeg; clear - K7 K8 K15 K16 K17 K33; lia).
    all: try (clear - LOR; unfold RT_STACK in *; lia).
    all: try (clear - SPT; unfold USTACK_TOP in *; lia).
    all: try (clear - Hbt; lia). all: try (clear - Htop; lia). all: try (clear - HT; unfold img_hull_lo, img_hull_hi, SEGTOP_A in *; lia).
    all: try (pose proof (sr_tcx Σ m ART0) as (_ & _ & _ & _ & X5 & _); clear - X5; unfold SEGTOP_A in *; lia). }
  intros ms1 P1.
  destruct P1 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & tb & jp & m1 & -> & MU1 & WM1 & MI1 & IS1 & FRs & FRp & FRt & TB & HTB & FRb & TB1 & ST1).
  set (usp := bv_unsigned sp) in *.
  assert (Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp) by (clear - LOW LOR; unfold l_ACEIL, RT_STACK in *; lia).
  assert (Hsp' : l_ACEIL (lay Σ) + 0xF000 <= usp) by (clear - Hsp; lia).
  pose proof (fn_ART Σ m usp ART0 Hsp' m1 MU1 WM1 IS1 TB1) as ART1.
  replace (s_ubeg s) with (s_mb s + 6128 + 16) by (unfold s_ubeg; clear; lia).
  assert (Husp : usp + 16 <= USTACK_TOP) by (clear - SPT; unfold USTACK_TOP in *; lia).
  assert (HLO' : l_ACEIL (lay Σ) <= lo) by (clear - LOW; unfold l_ACEIL in *; lia).
  assert (HLO2 : lo + 0x10000 <= usp) by (clear - LOR; unfold RT_STACK in *; lia).
  eapply evt_mono.
  { destruct K10 as [HL|HH].
    - exact (segA_run_sL Σ m1 k s usp lo tr tb ART1 Hk Hq HL Hsp Husp HLO' HLO2 ST1 MI1 FRb TB HTB Htr Hq28
               gp x0 x1 x2 x3 x4 s6 s7 s8 s9 s10 s11 x5 x6 x7 x8 F fc).
    - exact (segA_run_s Σ m1 k s usp lo tr tb ART1 Hk Hq HH Hsp Husp HLO' HLO2 ST1 MI1 FRb TB HTB Htr Hq28
               gp x0 x1 x2 x3 x4 s6 s7 s8 s9 s10 s11 x5 x6 x7 x8 F fc). }
  intros ms P. destruct P as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & m' & -> & ART' & MI' & WM' & MW' & ST' & FR').
  unfold segA_post_s. exists tr, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, m'. split; [reflexivity|].
  split; [exact ART'|].
  split; [exact Htr|]. split; [exact MI'|]. split; [exact (wmono_trans asegs _ _ _ WM1 WM')|]. split; [exact ST'|]. split.
  { intros a Ha. rewrite (MW' a (ss_client Σ m1 k s usp ART1 Hk Hsp _ Ha)).
    exact (MU1 a (fn_client Σ m usp ART0 Hsp' _ (aclient_live_remove _ _ _ _ _ Ha))). }
  (*              this tree's segA_post_s also asks fsb_keep (lay Σ) m m' (env94's did not): the free_pre step and the
     run's W_A1 step each miss the fake-stack grant (RT_free_fsb twins fn_fsb / ss_fsb), as RT_freeA2's segA_evt. *)
  split; [|split; [exact FR'|exact (fsb_keep_trans (lay Σ) m m1 m'
    (RT_free_fsb.fsb_keep_of_pair (lay Σ) _ m m1 MU1 (RT_free_fsb.fn_fsb Σ m usp ART0 Hsp'))
    (RT_free_fsb.fsb_keep_of_pair (lay Σ) _ m1 m' MW' (RT_free_fsb.ss_fsb Σ m1 k s usp ART1 Hk Hsp)))]].
  apply (icpt_frame_transport (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp)
           m1 m' usp ra s0 s1 s2 s3 s4 s5); [| exact MW' | exact WM' |].
  - split; [exact FRs|]. split; [exists jp; exact FRp|]. split; [exact FRt|]. split; [exists (wr_trace tr tb); split; [exact TB|]|].
    + rewrite wr_trace_length; [exact HTB|]. rewrite HTB. destruct Htr as (_ & Htl5); lia.
    + exists (Z_to_bv 64 (Z.of_nat (length tr))). exact FRb.
  - unfold W_A1. cbn [disjoint_from].
    clear - K8 K15 K16 K17 K18 K21 K22 K23 K25 K28 K31 K32 Hsp. unfold SHB in *. repeat split; try exact I; lia.
Qed.
