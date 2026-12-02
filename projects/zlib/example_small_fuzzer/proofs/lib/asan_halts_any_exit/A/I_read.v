(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the reservation the system-call return clears). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_read.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 9 of its 260 lines of code are new or changed and 284 lines of the source are left out. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_m2s R_thread I_consts RT_iface
  D_iface D_defs D_kit D_clx D_rlkit X_open I_readw I_readw2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KRzA1.
Ltac2 kr_t_I_read () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions6bv_addK47Corelib4Init9Datatypes4list01C4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_unmapsC4ELinuxProcessSemantics?LinuxProcessSem3Run;apply_zerosC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSK47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow3accC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow4shadK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow5sh_okI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3divK47Corelib4Init9Datatypes3nat02C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit9agree_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit>bytes_at_agreeK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow3SHBK47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C46Stdlib6ZArith:ZArith_dec8Z_lt_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6I_read7acc_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow7acc_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts=acc_word_zeroK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le8C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem<bytes_at_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem:length_le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts6RS_PADC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout<g_read_stageI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00I47Corelib4Init5Logic4True00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_clxCclient_static_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface6rt_sp0K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface=af_live_rangeC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7fs_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface?af_frames_rangeC56Stdlib6ZArith6BinInt1Z=shiftl_nonnegC56Stdlib6ZArith6BinInt1Z6shiftlC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface:af_sp0_winK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8SEGTOP_AC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface;checked_dstC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02C4ELinuxProcessSemantics?LinuxProcessSem2Fs9fs_lookupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7call_okC4ELinuxProcessSemantics?LinuxProcessSem2Fs9file_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface4PMfdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface4ASTAC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface6ret_stC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5RzCPS3cpsC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_symK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s9m2s_cellsC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7D_rlkit<stage_staticC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface=af_acc_staticc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6I_read;stage_wordsK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7I_readw:read_walkAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState5MSsvcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defs8asta_evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defs;ASTA_unpackK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame?wr_at_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8rt_allowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface4ARTMC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Uaccess@delivered_writesK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5RzCPS5nretAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defsBASTA_PM_mat_stableC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4aregC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface;af_with_fdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5RzCPS3ASTC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC46Stdlib5Lists4List=length_firstnC4ELinuxProcessSemantics?LinuxProcessSem2FsCfile_read_unguardedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7SysStepCapply_mem_deliveredC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7SysStep:mkR_set_a0c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6I_read=nretA_MSsvc_wC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3MemCbytes_at_write_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;munch_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_writeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem>wr_at_store_okC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem=mem_inv_storeC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6X_open;munch_mergeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_clx=stage_static'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8af_framec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6I_read=aclient_splitK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit>agree_of_munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defs;ASTA_conseqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame9stk_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit>ro_cells_agreeC56Stdlib6ZArith6BinInt1Z6eq_decC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7I_readw>read_walkB_eofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5RzCPS<cps_realizesC46Stdlib6ZArith:ZArith_dec;Z_le_gt_decC56Stdlib6ZArith6BinInt1Z2gtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_readw2=read_walkB_qcc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6I_read<acc_agree_shC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_readw2>read_walkB_ripC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6NodesA=ast_read_fileC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_ifaceCread_icontract_fileC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8entry_stI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface9rng_classC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit>rw_cells_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface6e_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface8RT_STACKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout=g_asan_initedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts;g_REAL_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts8LIT_BLK1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts8LIT_BLK2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts=g_REAL_fwriteI47Corelib7Numbers7BinNums1N00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts;e_musl_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8I_consts=e_musl_fwriteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defs8asegs_wxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6D_defs;asegs_belowI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6X_open8pc_93368I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s;kHighMemEndK46Stdlib9micromega=RingMicromega3Op206C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface:errno_cellK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes6efferrC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6X_open;nretA_MSsvcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7I_readw>read_walkB_errC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6NodesA<ast_read_dirC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_ifaceBread_icontract_dirK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry06C4ELinuxProcessSemantics?LinuxProcessSem5State6EISDIR".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma nretA_MSsvc_w : forall R F pc x8 fc rv m ro r ws,
  nretA (MSsvc R F pc x8 fc rv m ro) (mkEffect r ws []) = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4)%bv fc None
    (apply_writes (apply_zeros (apply_unmaps m []) []) ws) ro.
Proof. reflexivity. Qed.

Lemma acc_agree_sh : forall m m' a n, acc asegs m a n -> 0 <= a -> a + n <= USTACK_TOP ->
  agree_on (fun x => SHB <= x < 0x10007fff8000) m m' -> acc asegs m' a n.
Proof.
ltac2:(KRzA1.kr_run_zp [(constr:(2148224000%Z), constr:(2148224288%Z)); (constr:(2148224008%Z), constr:(2148224296%Z)); (constr:(2148224016%Z), constr:(2148224304%Z)); (constr:(6184960%Z), constr:(6187264%Z)); (constr:(6184976%Z), constr:(6187280%Z)); (constr:(782960%Z), constr:(785232%Z))] (kr_t_I_read ()) [] "p'0h01bh11xi001xh24__p1h34__p2h44__x1h54__x2h64__x3h74__x4h82H0h93Hx0h:7__arithh;4__ffh<4__p3h=8__varmaph>5__with?4__x5h@4__x6hA1mhB1nhC2AGhD1HhE2H1hF2H2hG2H3hH2H4hI2HahJ2HbhK2HihL2HnhM3HokhN2HxhO6__sat0hP1ahQ1ehR1ihS2m'hT1qhU1rhV1yp&0p;1p;4p;2p;3p;6p;7p;<p;Bp;8g003Qj11Tg004[j1`Tg0059j1^Tg005\k10>Tg00A9j4eTg00BKR0j20Tg00Bhj24Tg007>j1GTg00CDk30<Tg00DZj1=Tg00::j1dTg00Emj3<Tg00FMj27Tg00GaR1j22Tg00H<R2j2VTg00HVj2xTg00I6R3j1UTg0046j1:Tg00IVR4j23Tg00J2j2MTg00JOj1HTg00Jnj1WTg00KLj4iTg00Koj6[Tg00LXj4ZTg00M?j2gTg00N0j2BTg00NYj2YTg006>k10=Tg00OEj2RTg00Ock10;Tg00PAk10:Tg00P_k108Tg00QJj2CTg00Qmj2DTg00RPj3NTg00S3k106Tg00SUk205Tg00>Wj2cTg00T7k204Tg00Tcj3ETg00U=k300Tg00U\j4~Tg00VNj2|Tg00Voj1{Tg00WHj2aTg00Wej2ITg00XEj2zTg00Xlj2yTg00YSj2wTg00Z9j2vTg00Z_j2uTg00[Hj3_Tg00\1j1sTg00\Oj2tTg00]0j3rTg00]Yj4PTg00^Dj6pTg00^hj3oTg00_Kj4bTg00_fj6}Tg00a=j7nTg00bYk401Tg00c3k402Tg00dIl<mTg00dnlBlTg00eTm<03Tg00f9j3kTg00fbk407Tg00g@j7fTg00gdj8XTg00hHj6jTg00hlk709Tf0R5#1#1p=Og00iPR6/45p=5%15#1#1#1p=S%:5#:#:#:p=>%15#1#1#1#1#1#1#1p=@f2R7f1R8/35'2p=;g00inR9P7P8P5H02p=6%:5#:p=qg00kDR:/c5p=?g00kbR;P:P:P:P3P3f5R3f4R<f3R=P7P8P5M<mp=hP:P:P:P:P:P:P0P5P8P7P0P=P<P3f6R0f7R>f8R?f9R@MBlp=]P:P:P4P>P4P0P3P<P=P7P8P5N<03p=\Ak:85p=8P:P7P8P5H07p=FP7g00lAR4g00l`RAPAg00m@RBP:P8g00m`P5CPg00nGRCFfp=9P0P4PAPAPBP3P<P=P4PAPAPBP7P8P5GXGXp=LP8P4PAPAPBP5Ejp=JP7P4PAPAPBP8P5K09p=KP:P8g00ngP5CPp=QP8P4PAPAPBP5PCFfp=AP=P4PAPAPBP7P8P5GXp=Tg00?1RC#1RD#1RE#1RF#1#ORG#`#^%`F#^RH$0>[RIP9P=P8P5Ce%5710=7g00oN'4g010iRJ/45%1G#O#SRG#>#>#>#>#1#O#S#@#GRK7;5X1:RL@0<03%55?;53P3P8P5O2f:RM10?7RN#=%dHRO9<H5RP36175N'2X0H,VHP2PHf;R210@=RN#=;6P175N'2X0H10M<RN#==62P175N'2X0H,VHP5f=RN1023RQ#=;6P175Q'2P1f>R1f<RQ/00RR#=A<H8O36178Rf?RR101?RS#=RT;6P175S'2X0H,VHP5f@RSA<H=O76T10R@,7<PHfBRTfARU/02RV#=RW;6P175V'2X0HP310SMRV#=RPA<H3ORX56U173VP9PTPUPPPXP8PL14W5A<H0O,xH#U,0W7;5RWX1:PTPUP2%:CRO#q#>#>#>#1#O#S#@#GRL/48138KRX10TQRQ%GFRF'M/0LRP/48RVg012;RY#HRZ#UR[,0PR\,38R]'2%GCR^,0P9;V8R_PVP]PVP5X1:R]P^O1R`,0PRa,38%WVP]1385#WXV:X1:RVP8P8%?8P\PaP]P]P]P:P:g012Z1085Ci#?XA:XB:RaPPPP%?PP[P`P]P]%U5#?X1;PZP^%?^EhR;M:]G\E[P5CZP_fC/0NRN/gF%5N%5FR_fERP/0RR\/MFRb#5[[p-0Rcg013>Rd%HZRe#HRf#HRg,B:Rh1B:fRf1B:YRY'8'8g013jRi'Y1B:eRe1B:ZRZ'8,8h/Yi%ddRj5<d3<&0=dRk1R:=&0;:Rl7F71R:<Rm?F<l7F8&0::Rn&08:RoPo1C:6Rp1D:DRq1D:ERE5N:Rr59o&06ARsPo1C:FRt99opPs%:D,D:RD99opFLPsPo1C:LRu9N:DRv1D:CRw59o1Jo05KoPsPoA9opE1Jo>5KoPsPoA9opqPsA9ouwFLFL205oBRuP5P7g014VRxg0156Ry'c20457=ExydB00:68C~Ryb;b=b>X4:X5:X6:X7:X2cW31087#5%53\_[10<LR_/48/23%5<Rx/2>14L<\x[[[^4:^5:^6:^7:^2c^3cP5fDRx,3R10bL/0^,3<PbPRPPP<P8P7P1PTO:b:bOb91|QFAE:F6RQ#{1MNF,aF1INF'09E:N[1zNF136FRN10x1R1/IFRR#5?;RF[1y1F13F61I\FR1,3F1416'2[1w\FfF/0SRS/MF=E:6\Q1vSFfGRS/0URU/IF=E:U\Q1MUFP:fH/0T/IFP:108LRT/4?RU10T[R6,3?R\'210T^9;U?R1PUP\PU10T`R\,3?%WUP]PVP?P?%??P6P\P]P]P]PaPTPT%?TP[P`P;M:]G\E[P>CZP11u:FR1%Hg,B:5_:%sC,t:=r:fA_:1Y,8Z,8e'8,8h'8/Yi=<djPk1R:09Fm71R:3?F=l7F8PnPo1Jo?1C:^9N:v,Qw,Ao5KoPsPoPo1Qpt,AoPs%1O,D:Rv99op1Jo@5KoCTPsPoPoPoP4PAPAPBP:Ptg015VRBPpCP,AoEpPsP:PrPBAo:tD=N:vCP,AoCTPsPo1JoM1D:ORO,QE,Ao5KoPsPoAN:qO%OG#@#@#@#@#GRG,C:59oPs1C:K,Qw,AoCTFLFLPuPyb;b=b>X4:X5:X6:X7:X?:X@:X2cX3cX<c10_^9;05%5>/2@\Ng016=\Q10<01aF>/0?5E:[A;2031030/4G133K[[[[[^4:^5:^6:^7:^?:^@:^2c^3c^<cP5%5P137F10=L/4MP7P=PPfJfKPMP8P>P?PxPSO>b:b9bUbTbHbGbFbEb8Cb14J8/2XeXNWX1:E}FnP5CbH01WMWJP8P5O2n2001000000121000000W8X0HP8P5O2n2001000000121100000bQWKXR:P9P0P3P<CeeWCWLWIWDXB:XP:XSIWAo"). Qed.

Lemma acc_app : forall m a n k, acc asegs m a n -> acc asegs m (a + n) k -> 0 <= n -> acc asegs m a (n + k).
Proof.
ltac2:(KRzA1.kr_run_zp [(constr:(2148224000%Z), constr:(2148224288%Z)); (constr:(2148224008%Z), constr:(2148224296%Z)); (constr:(2148224016%Z), constr:(2148224304%Z)); (constr:(6184960%Z), constr:(6187264%Z)); (constr:(6184976%Z), constr:(6187280%Z)); (constr:(782960%Z), constr:(785232%Z))] (kr_t_I_read ()) [] "p'0h04__x1h14__x2h24__p1h34__x3h47__arithh54__ffh68__varmaph75__with81Lh91bh:1Hh;2H1h<2H2h=2Hih>2Hnh?1ah@1ihA1khB1mhC1ni001nhD1si011shE1zi021lp;1p;4p;2p;3p;6p;7p;8g003Qj13Tg004[j1HTg0059j1BTg005\j1NTg00A9j4?Tg00BKj20Tg00IVj21Tg00Gaj22Tg016Zj2RTg00Voj1<Tg017>R0j2LTg00DZj1ATg00::j1JTg00Emj3`Tg00c3j4ETg00FMj2GTg00H<j2FTg006>j1XTg00OEj2DTg00Ocj1WTg00fbj4CTg00PAj1VTg00P_j1UTg00Qmj2=Tg00S3j1TTg00QJj2QTg00]Yj47Tg00SUj2MTg00>Wj2OTg00T7j2PTg00Tcj3;Tg00U=j3KTg00U\j4STg00RPj39Tg0046j1aTg017^j3ITg018Aj2:Tg00^Dj6_Tg001[j6^Tg00Bhj2]Tg00g@j7ZTg00hHj6[Tg00hlj7\Tg00gdj8YTg00iPR1f0R2']p=4g00kDR3f1R4g00ngP2C7p=>P4g00lAR5g00l`R6P6g00m@R7P2g00nGFZp=5P4P5P6P6P7P2E[p=@f2R8P5P6P6P7P4P2F\p=6f3R9P5P6P6P7P8P4P2GYp=8g00?1R:#3R;#3#3R<#3#3#3#H#B%H<#BR<#N[g00inR=P9P8P4C?P=f4R>1098P4C?%49%42f5R?/0>,12'2f6R@,R4114@RA%<A'LP0f7R0,18RA%<AP=f;RAf:RB/0>RC#A%J<9`<2RDCE1G2C'2X9<,F<P2f8,19REP0P>p-0RFg013>RG#JRH%XGRGP31D38RIP4%W3CC%V3RJ%U3RK1=3:RL1=3;R;'>,5KRM%T6RNPKP31Q31ROg00m`RPPLC7,5KRQ1@K>56KPNA6KQMC8C81MK7RQP2P8g014VRRg0156RS'O1P28=;RSdAK314CSR1b5b6b7X03X13W21124RS%44/29%481189'2[[^03^13^2FP2f9RR,0BRT,1?PBP?P4P>O5b4O2W8P2O1%<EPHPGP3PIP41D39CCRIPJP3A93L;%a:,=3R:=I3;593g015VA93L:C7,5KPQP1b5b6b7X03X13X3310241:84'010285;3^03^13^33P2P?PBPAO3b41:>R,0T=;3CP310AB1:?BRC'0P=f>%A4PDCE1G24'2X9<,F<XE3P0PCPHPGPIPJPKPKP5P6P6P7PME_PNPK1@K?A93;:,>L,5K56KPNP3POPPAI3L;R;C7,5K1>;:,5K56KC8C8PQP1b5b6b7X03X13X33X2Fg016=\S1089,14,2>1:89R4#4114>'2[[^03^13^33^2FP2%4@PBPAP@P8P?O6b4O210A?P2E^b:W8P2O1n200110100021010211100bDW=X@3P=P@P?10>9C?eW>W<W;XA3XC3X?3WBo"). Qed.

Lemma stage_words : forall m, acc asegs m RS_PAD 16 -> acc asegs m g_read_stage 112 ->
  ro_cells asegs m 0x800b4d28 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof.
  intros m H1 H2. unfold RS_PAD, g_read_stage in *.
  pose proof (acc_app m 6187328 16 112 H1 H2 ltac:(lia)) as H.
  pose proof (acc_word_zero m 6187328 ltac:(reflexivity) (acc_sub asegs m _ _ 6187328 64 H ltac:(lia) ltac:(lia))) as W1.
  pose proof (acc_word_zero m 6187392 ltac:(reflexivity) (acc_sub asegs m _ _ 6187392 64 H ltac:(lia) ltac:(lia))) as W2.
  change (shad 6187328) with 2148224296 in W1. change (shad 6187392) with 2148224304 in W2.
  destruct W1 as [_ B1]. destruct W2 as [_ B2]. split; [cbn; tauto|].
  cbn [cells_bytes cbytes] in B1, B2 |- *. rewrite app_nil_r in B1, B2 |- *.
  apply bytes_at_app. split; [exact B1|]. rewrite length_le8. exact B2.
Qed.

Section XRead.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis RIP : rip_stmt.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, g_read_stage in *; lia.

Lemma aclient_split : forall Σ m usp a, ART RT Σ m -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp a ->
  usp <= a \/ a < rt_sp0 RT Σ - STACK_WIN.
Proof using AF.
  intros Σ m usp a ART0 [H|[H|[H|[H|H]]]].
  - left; lia.
  - right. pose proof (client_static_range a H). pose proof (af_sp0_range RT AF Σ m ART0). ul.
  - right. destruct H as (p & n & Hin & Hp). pose proof (af_live_range RT AF Σ m p n ART0 Hin). lia.
  - right. destruct H as (f & k & Hin & Hf). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H2 & _).
    unfold fs_size in *. pose proof (Z.shiftl_nonneg 64 (Z.of_nat k)) as E. lia.
  - right. destruct H as (f & k & Hin & Hf). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H2 & _).
    pose proof (af_sp0_range RT AF Σ m ART0). pose proof (af_sp0_win RT AF Σ m ART0).
    unfold shad, SHB in Hf. unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *. Z.div_mod_to_equations. lia.
Qed.

Theorem read_file_ok : read_icontract_file RT.
Proof using AF AF_ICPT RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf count p off data lo Ha0 Ha1 Ha2 HBUF Hfd Hcnt Hb0 Hbt CHK HLK HFS ART0 MI0 CALL bs.
  subst a0 a1 a2 buf.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_ICPT Σ m ART0) as (AI & RR & M2S & ACCP & _).
  destruct CHK as (CHKa & CHKcl & CHKwr). destruct (CHKa ltac:(lia)) as (ACCB & _).
  assert (ACC112 : acc asegs m g_read_stage 112).
  { apply (af_acc_static RT AF Σ m _ 112 ART0); [ul|]. intros i Hi. split; [apply stage_static; lia| unfold g_read_stage; lia]. }
  pose proof (stage_words m ACCP ACC112) as SW.
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (read_walkA usp fd count ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
                ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) RR AI MI0) as W1.
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  set (msA := MSsvc (mkR (Z_to_bv 64 0xb9b24) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 g_read_stage)
                       (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
                       t3 t4 t5 t6)
                  F (Z_to_bv 64 0xb4fe0) (Z_to_bv 64 63) fc None m1 (seg_rom asegs)) in *.
  assert (WR1 : wr_at asegs m1 g_read_stage count) by exact (wr_at_transport asegs m m1 _ _ CHKwr WM1).
  unfold ASTA in Hc1'.
  apply (ast_read_file asegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 g_read_stage) bs) []) = ms)
           (fun mo => ARTM RT Σ mo /\ PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0 mo)
           fd g_read_stage count p off data); [lia| lia| ul| exact (ASTA_PM_mat_stable RT AF Σ _ fs0)| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact WR1| reflexivity].
  - intros mo (HAR & HF & HF2). rewrite HF, HF2. split; [exact HLK|]. split; [exact HFS|].
    split; [apply (af_with_fds RT AF); exact HAR| split; [reflexivity| exact HF2]].
  - intros c2 Hc2.
    set (r := Z.of_nat (length bs)) in *.
    assert (Hr : 0 <= r <= count).
    { subst r bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
    set (m2 := write_to_mem m1 (wa g_read_stage) bs).
    assert (EQ : nretA msA (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 g_read_stage) bs) [])
                 = MS (mkR (Z_to_bv 64 0xb9b24) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 g_read_stage)
                        (Z_to_bv 64 r) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   F (Z_to_bv 64 0xb4fe4) fc None m2 (seg_rom asegs)).
    { unfold msA. rewrite nretA_MSsvc_w, mkR_set_a0, pc_93368, apply_mem_delivered. reflexivity. }
    rewrite EQ in Hc2. clear EQ.

    assert (BS2 : bytes_at asegs m2 g_read_stage bs) by (apply bytes_at_write_same; ul).
    assert (MU2 : munch [(g_read_stage, g_read_stage + r)] m1 m2).
    { apply munch_write; [apply munch_refl| ul| ul|]. unfold inside. cbn. lia. }
    assert (WM2 : wmono asegs m1 m2) by (apply wmono_write, wmono_refl).
    assert (MI2 : mem_inv asegs m2).
    { apply mem_inv_store; [exact MI1|]. rewrite <- (Z.add_0_r g_read_stage). apply (wr_at_store_ok asegs m1 _ count 0 _ WR1); lia. }

    assert (MU12 : munch [(usp - 2144, usp); (g_read_stage, g_read_stage + r)] m m2).
    { apply (munch_merge [(usp - 2144, usp)] [(g_read_stage, g_read_stage + r)] _ m m1 m2 MU1 MU2).
      intros x Hx. cbn in Hx |- *. intuition lia. }
    assert (WM12 : wmono asegs m m2) by exact (wmono_trans asegs m m1 m2 WM1 WM2).

    assert (FIN : forall c3 m3 (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0)
        (eq (MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m3 (seg_rom asegs))) c3 ->
      munch [(usp + -2208, usp)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 -> stk asegs m3 lo usp ->
      rz asegs c3 T).
    { intros c3 m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3 MU3 WM3 MI3 ST3. apply Hk.
      assert (MUT : munch [(usp - 2208, usp); (g_read_stage, g_read_stage + r)] m m3).
      { apply (munch_merge _ [(usp + -2208, usp)] _ m m2 m3 MU12 MU3). intros x Hx. cbn in Hx |- *. intuition lia. }
      eapply ASTA_conseq; [exact Hc3|]. intros ms <-. exists m3. split.
      { rewrite ESP. do 16 eexists. reflexivity. }
      split; [split; [| split; [exact MI3| split; [exact (wmono_trans asegs m m2 m3 WM12 WM3)| exact ST3]]]|].
      - apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact (wmono_trans asegs m m2 m3 WM12 WM3)].
        intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
        intros Hin. apply Ha. right; left. apply stage_static'. lia.
      - split.
        + intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
          destruct (aclient_split Σ m usp _ ART0 Ha); ul.
        + apply (bytes_at_agree asegs m2 m3 _ _ BS2). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn. ul. }

    assert (AG2 : agree_on (fun x => usp - 2144 <= x < usp) m1 m2) by (apply (agree_of_munch _ _ _ _ MU2); intros x Hx; cbn; ul).
    assert (AGS : agree_on (fun x => 0xbb2f0 <= x < 0xc4ff8 \/ SHB <= x < 0x10007fff8000) m m2).
    { apply (agree_of_munch _ _ _ _ MU12). intros x Hx. cbn. unfold SHB in Hx. split; [ul| split; [| exact I]]. ul. }
    pose proof (rw_cells_agree asegs m1 m2 _ _ FRr ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRr2.
    pose proof (rw_cells_agree asegs m1 m2 _ _ FRb ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRb2.
    pose proof (rw_cells_agree asegs m1 m2 _ _ FRt ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRt2.
    assert (ST2 : stk asegs m2 lo (usp + -2144)) by (apply stk_write; [exact ST1| ul| ul]).
    assert (M2S2 : m2s_cells m2).
    { destruct M2S as (G1 & G2 & G3). split; [| split].
      - apply (rw_cells_agree asegs m m2 _ _ G1); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia.
      - apply (rw_cells_agree asegs m m2 _ _ G2); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia.
      - apply (rw_cells_agree asegs m m2 _ _ G3); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia. }
    assert (SW2 : ro_cells asegs m2 0x800b4d28 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
    { apply (ro_cells_agree asegs m m2 _ _ SW). apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. unfold SHB. lia. }
    destruct (Z.eq_dec r 0) as [R0|R0]; [|destruct (Z_le_gt_dec r 64) as [R64|R64]].
    +
      rewrite R0 in Hc2.
      pose proof (read_walkB_eof usp fd count ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1
                    ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) FRr2 FRb2 FRt2 MI2) as W2.
      lazymatch type of W2 with evt asegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes asegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3) & Hc3').
      rewrite <- R0 in Hc3'.
      exact (FIN c3 m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3' (munch_refl _ _) (wmono_refl asegs _) MI2 ST3).
    +
      pose proof (read_walkB_qc usp fd count r ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1
                    ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) M2S2 SW2 FRr2 FRb2 FRt2 MI2) as W2.
      lazymatch type of W2 with evt asegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes asegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3) & Hc3').
      exact (FIN c3 m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3' (munch_refl _ _) (wmono_refl asegs _) MI2 ST3).
    +
      assert (ACC2 : acc asegs m2 g_read_stage r).
      { apply (acc_agree_sh m m2); [apply (acc_sub asegs m _ _ g_read_stage r ACCB); lia| ul| ul|].
        apply (agree_sub _ _ _ _ AGS). intros x Hx. right. exact Hx. }
      pose proof (read_walkB_rip RIP usp fd count r ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1
                    ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) M2S2 ACC2 FRr2 FRb2 FRt2 MI2) as W2.
      lazymatch type of W2 with evt asegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes asegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & MU3 & WM3 & MI3 & ST3) & Hc3').
      exact (FIN c3 m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3' MU3 WM3 MI3 ST3).
Qed.

Theorem read_dir_ok : read_icontract_dir RT.
Proof using AF AF_ICPT.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf count lo Ha0 Ha1 Ha2 HBUF Hfd Hcnt Hb0 Hbt CHK HLK HERRS HTP (errv & ERR0) ART0 MI0 CALL.
  subst a0 a1 a2 buf tp.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_ICPT Σ m ART0) as (AI & RR & M2S & ACCP & _).
  destruct CHK as (CHKa & CHKcl & CHKwr).
  assert (EE : errno_cell (Z_to_bv 64 0x5f72d8) = 0x5f7234) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0, HERRS, Hk.
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (read_walkA usp fd count ra gp (Z_to_bv 64 0x5f72d8) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) RR AI MI0) as W1.
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  set (msA := MSsvc (mkR (Z_to_bv 64 0xb9b24) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5f72d8) t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 g_read_stage) (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0xb4fe0) (Z_to_bv 64 63) fc None m1 (seg_rom asegs)) in *.
  unfold ASTA in Hc1'.
  apply (ast_read_dir asegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA (efferr EISDIR) = ms) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           fd g_read_stage count); [lia| lia| ul| ul| exact (ASTA_PM_mat_stable RT AF Σ _ fs0)| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - intros mo (HAR & HF & HF2). rewrite HF. split; [exact HLK|]. split; [exact HAR| split; assumption].
  - intros c2 Hc2.
    assert (EQ : nretA msA (efferr EISDIR)
                 = MS (mkR (Z_to_bv 64 0xb9b24) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5f72d8) t0 t1 t2 (Z_to_bv 64 usp)
                        (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (- 21)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 0xb4fe4) fc None m1 (seg_rom asegs)).
    { unfold msA, efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368. reflexivity. }
    rewrite EQ in Hc2. clear EQ.
    assert (ERR1 : rw_cells asegs m1 0x5f7234 [C4 errv]).
    { apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
      apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
    pose proof (read_walkB_err usp fd count 21 ra gp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo junk junk1 errv
                  ST1 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) ERR1 FRr FRb FRt MI1) as W2.
    lazymatch type of W2 with evt asegs _ ?X =>
      assert (W2' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W2) end.
    clear W2.
    apply (cps_realizes asegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3. apply Hk.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & RS & MU3 & WM3 & MI3 & ERR3 & ST3) & Hc3').
    assert (MUT : munch [(usp - 2144, usp); (0x5f7234, 0x5f7238)] m m3).
    { apply (munch_merge [(usp - 2144, usp)] [(usp + -2144, usp); (0x5f7234, 0x5f7238)] _ m m1 m3 MU1 MU3).
      intros x Hx. cbn in Hx |- *. intuition lia. }
    assert (WMT : wmono asegs m m3) by exact (wmono_trans asegs m m1 m3 WM1 WM3).
    eapply ASTA_conseq; [exact Hc3'|]. intros ms <-. exists m3. split.
    { rewrite ESP. destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      do 16 eexists. reflexivity. }
    split; [split; [| split; [exact MI3| split; [exact WMT| exact ST3]]]|].
    + apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact WMT].
      intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
      intros Hin. apply Ha. right; left. replace (bv_unsigned a) with (0x5f7234 + (bv_unsigned a - 0x5f7234)) by lia.
      apply HERRS. lia.
    + intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
      destruct (aclient_split Σ m usp _ ART0 Ha); ul.
Qed.

End XRead.
