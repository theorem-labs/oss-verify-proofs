(* reloc-zl14c 29ea34eff0e9c0be1c6ce17efe56caa6 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_hdr D_trdefs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_file3 () := "K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4list01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions;bv_unsignedC47Corelib5Lists7ListDef3mapI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file37s_shortC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon=msg_short_hdrc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file36s_overC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon?msg_cfg_overrunC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image:ro_bytes_bI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7S_SHORTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs6S_OVERI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image@ro_bytes_b_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem;ro_bytes_atK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3;s_short_lenc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3:s_short_roc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3:s_over_lenc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file39s_over_roC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file34FCTXK47Corelib4Init9Datatypes3nat02C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8so_linesI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4PMfdC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4EXITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs3CLXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs:main_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<af_sp0_rangeC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface>PMfd_fdfs_onlyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs?PMfd_mat_stableC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7call_okK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic6or_indC47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9unwind_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9free_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_presC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_after_fC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx;CLX_pres_nwK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4ZPREK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit=agree_of_presC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kitArw_cells_agree_nwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr=main_ret_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8asta_evtK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx:CLX_io_sspC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cpsEI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkK47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon3evwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface;live_removeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPK46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9ALLOC_RASI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7ERRNO_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout<g_read_stageC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7TR_INITI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface6e_exitI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initK47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4fds0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6e_freeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8RT_STACKK47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7MAIN_RAC46Stdlib9micromega8ZifyInst7Inj_Z_ZI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rng_classC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;st_pristineC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx6CLX_ioC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8drv_cellC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxCclient_static_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxIoutside_of_not_in_ranges'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_rlkitCagree_stack_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr>diag_free_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit9agree_subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_rlkit@main_frame_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3=ret_tail_cpsEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:t_emit_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8e_fwriteC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface;STDERR_FILEI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition s_short : list byte := map (Z_to_bv 8) msg_short_hdr.
Definition s_over : list byte := map (Z_to_bv 8) msg_cfg_overrun.

Lemma s_short_len : Z.of_nat (length s_short) = 31.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;1p;2g0000j10Tg000Uj12Tg0013j21Tg001Mg001k#0#0#0#0#2'1o"). Qed.
Lemma s_over_len : Z.of_nat (length s_over) = 31.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;1p;2g0000j10Tg000Uj12Tg0013j21Tg001Mg001k#0#0#0#0#2'1o"). Qed.
Lemma s_short_msg : map bv_unsigned s_short = msg_short_hdr.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;1p;2p;4p;3p1002Pp4p710R0p1002mp4p710R1p8p1003Kp4p70R2p10049p4p710R3p8P2P0p8P2p1004Up4p710p8p10052p4p7210R2P3p8P2P1p8g005^j1?Tg0000j11Tg006>j10Tg000Uj13Tg006cj1<Tg0013j2;Tg007Cj18Tg007aj19Tg008Dj1:Tg008nj4>Tg009Jj3=Tg009dj32Tf0R1#0#3p=4g001MR2f1R3#3;21p=6f2R0A2231522p=7f4f3A22319220522522p=5%?2R0g001kR3#1R1#0R4#0R5#0R6#1#1%14R4#1R7#0#0%04#0R4#1#3R8%11#0R1#1#0R9#3%03R3#0#0R:#0#4R;P8%17R7#4R8%01R1#0#4%19%49R9%11R1#1%44R4%17#3%41R1P9%15#0R5#1#3R7P1P;P9P4%06#1#3R6P8P;P4P7P6%45%13#0%<2'69771D5D5D5D5'677;'637D5'6'6';%8:R:#9P2%::g00:DC>g00;e5=0do"). Qed.
Lemma s_over_msg : map bv_unsigned s_over = msg_cfg_overrun.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;1p;2p;4p;3g005^j1@Tg0000j11Tg006>j10Tg000Uj16Tg006cj1<Tg0013j2;Tg007Cj1:Tg007aj19Tg008Dj1?Tg008nj4>Tg009Jj3=Tg009dj33Tf0R0#1#6p=2%00#6p=4g001MR1f1R2#6;30p=7f2R3A3120531p=8f4f3A31209313531531p=5%@1R3g001kR2#1R0#0R4#0R5#0#1#2R6%14R4#1R7#0#4R8%04#0#2R4%10#0R0#1R9#0R:#6%02R2#0#0R;#0#4R<P6%17R7#2R6%47R7%15R5#1R=#0%2=%12R2#1#1#1#1P8%05#2R5P7P<P6%19#4P5%00R0#1R5#4R9P9%2:R9P7%25P<P4P7%00#4%4:%02%<1'7589D5D5D5D5'7584'7D5D5';%:;R;#9P1%?;g00=MC>g00>m5=3do"). Qed.

Lemma s_short_ro : ro_bytes_b bsegs S_SHORT s_short = true.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;2p;3g0013j22Tg00@Wj31Tg009Jj30Tg00B;R0g00B[R1'2g00C;g00D[g00:D31=001do"). Qed.
Lemma s_over_ro : ro_bytes_b bsegs S_OVER s_over = true.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "p;2p;3g0013j22Tg00@Wj31Tg009Jj30Tg00B;R0g00B[R1'2g00C;g00F;g00=M31=001do"). Qed.

Lemma s_short_at : forall m, mem_inv bsegs m -> bytes_at bsegs m S_SHORT s_short.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "h02Hah17__arithh24__ffh36__sat1h48__varmaph55__with62MIh76__sat0h81mh91zp;1p;2p;4p;3p;6p;8p;7g006>j10Tg007Cj1<Tg007aj18Tg00GZj1?Tg00H<j2TTg006cj1STg005^j1LTg00I[j1CTg00J9j1ATg00JWj1@Tg00KBj23Tg0000j14Tg000Uj15Tg00Kej4;Tg00LPj2RTg0013j2:Tg00M2j2QTg009Jj3KTg00M^j3FTg00N=j4DTg00Noj21Tg00OKj26Tg00Ohj2BTg00PEj2ETg00Pmj29Tg00QIj3GTg00Qmj2HTg00RNj3ITg00S1j3JTg00STj2>Tg00T4j1MTg002mj6NTg00TTj4=Tg00V>j8OTg00Waj7PTf0R0#4#4p=2f1R1g00XEg00XdR2P2g00YDR2P0g00YdFPp=7g001kR3#0R4#0#0R5#0#0#0R6#<R7#8%<5#8R5#?[g00C;R8/T0P8P1g00D[R9g00:DR:P0g00ZDR;#SR<%L;R;g001MR=#CR>%A=R?%@=R@P=g00[0RA,3=g00[NRB%23#2R3#4#0#0#4#2#2#0#2#0Tg006>g0000g0000g0000g0000g006>g0000g0000g0000g006>g006>g0000g0000g0000g0000g0000g001kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#5RC,3=RDC;'71R@2R2P0f2REg00B;RFg00B[RG':1Q0E=KFGdAF=A1CDRGb2b4b511ACP0b111A9eP=%53R31690%54R4%56R6'BRF'1X9=1E4619A4RE11A619AF[RH[11A4RIg00\5RJAG461UW011AF\J^0IP1g00\Q1HA4':PEeO1PHP<P;P>P?P=13=39I=DPB13=4=J=7C;,7@P2PGb2b4b516C3/1FP0b1b3b7b31693/1Fe1>5:#Mg00]7ENP8P:P9g00^\C=GOW6W8o"). Qed.
Lemma s_over_at : forall m, mem_inv bsegs m -> bytes_at bsegs m S_OVER s_over.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file3 ()) [] "h02Hah17__arithh24__ffh36__sat1h48__varmaph55__with62MIh76__sat0h81mh91zp;1p;2p;4p;3p;6p;8p;7g006>j10Tg007Cj16Tg007aj18Tg00GZj1>Tg00H<j2STg006cj1QTg005^j1FTg00I[j1BTg00J9j1@Tg00JWj1?Tg00KBj23Tg0000j11Tg000Uj14Tg00Kej4;Tg00LPj2RTg0013j29Tg00M2j2PTg009Jj3NTg00M^j3ETg00N=j4CTg00Noj22Tg00OKj25Tg00Ohj2ATg00PEj2DTg00Pmj27Tg00QIj3GTg00Qmj2HTg00RNj3ITg00S1j3JTg00STj2KTg00T4j1=Tg002mj6LTg00TTj4MTg00V>j8<Tg00Waj7OTf1R0g00XEg00XdR1P1g00YDR1f0R2g00YdFOp=:g001kR3#0R4#0#0R5#0#0#0R6#6R7#8%65#8R5#>[g00C;R8/S2P8P0g00F;R9g00=MR:P2g00ZDR;#QR<%F;R;g001MR=#BR>%@=R?%?=R@P=g00[0RA,3=g00[NRB%14#0#1#1#0#0#0#1#1#1#0#0#0#1#1Tg0000g0000g006>g0000g0000g0000g006>g0000g006>g006>g006>g0000g0000g006>g0000g006>g001kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg0000g0000g006>g006>g0000g006>g0000g0000g006>g006>g006>g0000g0000g006>g0000g006>g001kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#4RC,3=RDC;':1R@1R1P2f2REg00B;RFg00B[RG'91P2E=NFGdAE=A0CCRGb2b4b512ACP2b112A9eP=%13#1#1#1#4R31592%44R4%46R6'ARF'2X9=1D4617A4RE12A617AF[RH[12A4RIg00\5RJAG460UW012AF\J^0IP0g00\Q1HA4'9PEeO1PHP<P;P>P?P=13=39I=DPB13=4=J=7C;,:@P1PGb2b4b515C3/2FP2b1b3b7b31593/2Fe1K5:#=g00`@ELP8P:P9g00adCMG<W6W8o"). Qed.

Section File3.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

Definition FCTX (Σ : rts RT) (so : stdout_st) (usp buf cap : Z) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ CLX OUT_rep ERR_rep XENV LIB so m /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7
  /\ stk bsegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ In (buf, cap) (rt_live RT Σ) /\ rt_frames RT Σ = [] /\ usp + 16 <= USTACK_TOP.

Theorem ret_tail_cpsE : forall (Σ : rts RT) (so : stdout_st) (code usp buf cap : Z)
    (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  FCTX Σ so usp buf cap c0 c1 c2 c3 c4 c5 c6 c7 m -> 0 <= code < 256 ->
  (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) ->
  cpsE bsegs (ASTA RT Σ (PMfd fds0 fs)
               (eq (entry_st (Z_to_bv 64 0x84a5c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
                     (Z_to_bv 64 buf) (Z_to_bv 64 buf) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)))
    (evw 1 (so_buf so)) (EXIT fs code).
Proof using AF AF_DRV FRE EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ so code usp buf cap gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7
    F fc m HF Hcode Hso T c HA Hk.
  destruct HF as (ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & UT0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  apply (FRE Σ (PMfd fds0 fs) (Z_to_bv 64 0x84a5c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
           (Z_to_bv 64 buf) (Z_to_bv 64 buf) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf cap lo);
    try reflexivity; try assumption.
  - apply PMfd_fdfs_only.
  - apply PMfd_mat_stable.
  - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
  - unfold unwind_ok. rewrite EU, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul.
  - intros cf1 (Σ1 & v & Hc1 & LV1 & FRS1 & SP1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS1 & (ART1 & MI1 & ST1) & PRES1) & Hc1').
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even 0x84a5c) in Hc1' by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB so m1)
      by exact (CLX_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _ _ _ CLX0 PRES1).
    pose proof CLX1 as (OUT1 & ERR1 & XE1 & _).
    destruct FR0 as (junk & FR0).
    assert (FR1 : rw_cells bsegs m1 (usp - 80) [CB 8 junk; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 (Z_to_bv 64 MAIN_RA)]).
    { apply (rw_cells_agree_nw bsegs m m1 _ _ FR0). apply (agree_of_pres _ _ _ _ _ _ PRES1).
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. ul. }
    pose proof (main_ret_walk usp gp (Z_to_bv 64 code) (Z_to_bv 64 buf) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v u0 u1 u2 b1 b2 b3 b4 b5 b6
                  b7 u3 u4 u5 u6 F1 fc1 m1 lo c0 c1 c2 c3 c4 c5 c6 c7 junk ST1 ltac:(ul) ltac:(ul) B16 ltac:(ul) FR1 MI1) as W1.
    lazymatch type of W1 with evt bsegs _ ?X =>
      assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
    clear W1.
    apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ1 _ fs _ _ W1') Hc1').
    intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (-> & ST2) & Hc2').
    apply (EXC Σ1 fds0 fs (Z_to_bv 64 0xad8a8) (Z_to_bv 64 usp) gp (Z_to_bv 64 TP_A) u0 u1 u2 c0 c1 (Z_to_bv 64 code) b1 b2 b3
             b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 so code lo); try reflexivity; try assumption.
    + unfold call_ok. rewrite unsigned_lit by ul. rewrite SP1. split; [exact ST2|]. ul.
    + io_ssp_tac AF_DRV.
Qed.

Theorem diag_tail_cpsE : forall (Σ : rts RT) (usp buf cap sa : Z) (s : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  FCTX Σ stdout_init usp buf cap c0 c1 c2 c3 c4 c5 c6 c7 m ->
  bytes_at bsegs m sa s -> acc bsegs m sa (Z.of_nat (length s)) -> 0x10000 <= sa -> sa + Z.of_nat (length s) <= SEGTOP_A ->
  0 < Z.of_nat (length s) <= 64 -> (sa = 0x1f9de \/ sa = 0x158d3) ->
  cpsE bsegs (ASTA RT Σ (PMfd fds0 fs)
               (eq (entry_st (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
                     (Z_to_bv 64 buf) (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length s))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE)
                     a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m)))
    (evw 2 (map bv_unsigned s)) (EXIT fs 2).
Proof using AF AF_DRV FRE FWR EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp buf cap sa s gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m
    HF HB HAC H1 H2 H3 HSA.
  pose proof HF as (ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & UT0).
  pose proof CLX0 as (_ & ERR0 & _).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  intros T c HA Hk.
  replace (evw 2 (map bv_unsigned s)) with (evw 2 (map bv_unsigned s) ++ evw 1 (so_buf stdout_init))
    by (cbn [so_buf stdout_init evw map]; rewrite app_nil_r; reflexivity).
  eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
  apply (FWR Σ fds0 fs (Z_to_bv 64 0x84a54) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
           (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length s))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sa s STDERR_FILE lo); try reflexivity; try assumption.
  - split; [intros _; split; [exact HAC| right; right; right; ul]| left; ul].
  - io_ssp_tac AF_DRV.
  - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
  - intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (v & m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & ERR1 & OUTP1) & Hc1').
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even 0x84a54) in Hc1' by lia.
    pose proof CLX0 as (OUT0 & _).
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
      by exact (CLX_io OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ _ m m1 _ _ _ CLX0 PRES1 WM1 (OUTP1 _ OUT0) ERR1 (fun H => H)).
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; apply outside_of_not_in_ranges'; intros Hin;
                  pose proof (client_static_range _ (proj1 (IO_img _ Hin))); ul)) as AG1.
    pose proof (diag_free_walk usp gp u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 2) (Z_to_bv 64 buf) s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 MI1) as W1.
    lazymatch type of W1 with evt bsegs _ ?X =>
      assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
    clear W1.
    apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ _ fs _ _ W1') Hc1').
    intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & <- & Hc2').
    apply (ret_tail_cpsE Σ stdout_init 2 usp buf cap gp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
             c0 c1 c2 c3 c4 c5 c6 c7 F1 fc1 m1); [| lia| left; reflexivity| exact Hc2'| exact Hk].
    split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
    split; [apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul| exact WM1]|].
    split; [exact ST1|]. tauto.
Qed.

End File3.
