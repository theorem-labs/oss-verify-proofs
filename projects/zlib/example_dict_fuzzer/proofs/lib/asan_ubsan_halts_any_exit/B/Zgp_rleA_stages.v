(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zgp_rle_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_slow_kit Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateOverlay RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_trees_iface Zp_defl_iface Zp_slowA_defs Zp_slowA_pass Zp_slowA_kit2 Zgp_defl_iface2A Zgp_defl_iface3A Zgp_rleA_defs Zgp_rleA_kit Zgp_rleA_kit2 Zgp_rleA_fill Zgp_rleA_run0 Zgp_rleA_scan Zgp_rleA_dist Zgp_rleA_lit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_rleA_stages () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_wsC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_lbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<RefDeflFast35tlit1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit3RKAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit3RKIK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit5RINVAC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs3RX7C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs4RX25C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs4RX28K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface7za_sameK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7ZAp_env5denvA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zp_defl_iface6slow_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit4FRMAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep4dl_SC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7ZAp_env7de_liveI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7ZAp_env6de_lowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit8RINVA_AMC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit:WINVR_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit5WINVRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep:dlay_belowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AbC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_lit9rleA_litwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_lit8litpostRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift9asta_evt'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_unpackI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zgp_rleA_kit>RINVA_of_WINVRC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqK46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic6eq_symI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs5rleRAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep=zs_call_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep3dinC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep4doutI47Corelib4Init5Peano2le00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P;Zp_slow_kit3Box00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep3DSTI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula07K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs3RX6I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8Zp_dimgA3haIK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs7RA_HEADC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs6RA_FBAI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs6RA_LITC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_match_lengthc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B?Zgp_rleA_stages7RKdistAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_scan;rleA_mtestwC56Stdlib6ZArith6BinInt1Z3ltbC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs8RA_MTESTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs7RA_DISTK46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_dist:rleA_distwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_dist9distpostRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P=Zgp_rle_model4rtd1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P=Zgp_rle_model4rtd2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P=Zgp_rle_model8rl_earlyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_scan:rleA_scanwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_scan9scanpostRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_run07RKscanAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P=Zgp_rle_model6rl_lenC56Stdlib6ZArith6BinInt1Z3minC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zgp_rleA_defs7RA_SCANI47Corelib4Init5Logic2or00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section STG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_RLE_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Notation FI := (RINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation RKA' := (RKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation RKI' := (RKI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation RKscanA' := (RKscanA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Definition RKdistA (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (v0 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    FI Σc k Y m v0 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRA L sp_ gp (wz TP_A) x1 x5 RX6 (RX7 L) x10 x11 x12 (wz (ds_match_length Y)) x14 x15 x16 x17 (RX25 L) x26 (RX28 L) x29 x30 x31) F (wz RA_DIST) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Local Ltac stg_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (RINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ SINV) as W0;
  pose proof BEL as BEL'; below_openA BEL'; unfold ZA_RLE_STACK, RT_STACK in LO;
  assert (G_LO : lo + 512 <= sp_) by lia.

Lemma stage_litR : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * dl_ws L ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * dl_lb L -> ds_sym_end X = 3 * (dl_lb L - 1) ->
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  ds_w_size X = dl_ws L -> ds_lit_bufsize X = dl_lb L ->
  (ds_sym_next X + 3 <> ds_sym_end X -> RKA' T Σc k RA_HEAD (tlit1 X)) ->
  (ds_sym_next X + 3 = ds_sym_end X -> RKI' T Σc k RA_FBA (tlit1 X)) ->
  RKI' T Σc k RA_LIT X.
Proof.
intros T Σc k X Rstr LA1 Rsl Rsn0 Rsn1 SYE Rwb Rlfc WS LBS KH KF.
  unfold RKI. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m v0 zp1 zp2 zp3 zresv c SINV Hc.
  stg_open SINV.
  pose proof (rleA_litw RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 G_LO LOS SPH LAY BEL IO LV LOW
                m X x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 Rstr LA1 Rsl Rsn0 Rsn1 SYE Rwb Rlfc WS LBS) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & u1 & u5 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u26 & u29 & u30 & u31 & W1 & ->) & Hc1'); clear Hc1.
  pose proof (RINVA_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.eq_dec (ds_sym_next X + 3) (ds_sym_end X)) as [EQ|NE].
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with true in Hc1' by (symmetry; apply Z.eqb_eq; exact EQ).
    eapply (KF EQ); [exact SINV1| exact Hc1'].
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with false in Hc1' by (symmetry; apply Z.eqb_neq; exact NE).
    eapply (KH NE); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_mtestR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  0 <= ds_match_length Y <= 258 ->
  (ds_match_length Y < 3 -> RKI' T Σc k RA_LIT Y) ->
  (3 <= ds_match_length Y -> RKdistA T Σc k Y) ->
  RKI' T Σc k RA_MTEST Y.
Proof.
intros T Σc k Y RML KL KD.
  unfold RKI. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m v0 zp1 zp2 zp3 zresv c SINV Hc.
  stg_open SINV.
  pose proof (rleA_mtestw RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 G_LO LOS SPH LAY BEL IO LV LOW
                m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RML) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y10 & ->) & Hc1'); clear Hc1.
  destruct (Z_lt_le_dec (ds_match_length Y) 3) as [LT|GE].
  - replace (ds_match_length Y <? 3) with true in Hc1' by (symmetry; apply Z.ltb_lt; exact LT).
    eapply (KL LT); [exact SINV| exact Hc1'].
  - replace (ds_match_length Y <? 3) with false in Hc1' by (symmetry; apply Z.ltb_ge; exact GE).
    eapply (KD GE); [exact SINV| exact Hc1'].
Qed.

Lemma stage_distR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  3 <= ds_match_length Y -> ds_match_length Y <= ds_lookahead Y -> ds_match_length Y <= 258 ->
  0 <= ds_strstart Y -> ds_strstart Y + ds_lookahead Y <= 2 * dl_ws L ->
  0 <= ds_sym_next Y -> ds_sym_next Y + 3 <= 3 * dl_lb L -> ds_sym_end Y = 3 * (dl_lb L - 1) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc Y) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Y) i < 65536) ->
  ds_w_size Y = dl_ws L -> ds_lit_bufsize Y = dl_lb L ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKA' T Σc k RA_HEAD (rtd2 (rtd1 Y))) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKI' T Σc k RA_FBA (rtd2 (rtd1 Y))) ->
  RKdistA T Σc k Y.
Proof.
intros T Σc k Y ML3 MLLA ML258 Rss0 Rssla Rsn0 Rsn1 SYE Rlfc Rdfc WS LBS KH KF.
  unfold RKdistA. intros x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 F fc m v0 zp1 zp2 zp3 zresv c SINV Hc.
  stg_open SINV.
  pose proof (rleA_distw RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 G_LO LOS SPH LAY BEL IO LV LOW
                m Y x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0
                ML3 MLLA ML258 Rss0 Rssla Rsn0 Rsn1 SYE Rlfc Rdfc WS LBS) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & u1 & u5 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u26 & u29 & u30 & u31 & W1 & ->) & Hc1'); clear Hc1.
  pose proof (RINVA_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.eq_dec (ds_sym_next Y + 3) (ds_sym_end Y)) as [EQ|NE].
  - replace (ds_sym_next Y + 3 =? ds_sym_end Y) with true in Hc1' by (symmetry; apply Z.eqb_eq; exact EQ).
    eapply (KF EQ); [exact SINV1| exact Hc1'].
  - replace (ds_sym_next Y + 3 =? ds_sym_end Y) with false in Hc1' by (symmetry; apply Z.eqb_neq; exact NE).
    eapply (KH NE); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_scanR : forall (T : TSet) (Σc : rts RT) (k : Z) (X0 : deflate_state),
  3 <= ds_lookahead X0 <= 2 * dl_ws L -> 0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L ->
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X0) j < 256) -> ds_w_size X0 = dl_ws L ->
  (rl_early (ds_window X0) (ds_strstart X0) = false -> RKI' T Σc k RA_MTEST X0) ->
  (rl_early (ds_window X0) (ds_strstart X0) = true ->
     RKdistA T Σc k (set_match_length X0 (Z.min (ds_lookahead X0) (rl_len (ds_window X0) (ds_strstart X0))))) ->
  RKscanA' T Σc k X0.
Proof.
intros T Σc k X0 Hla Hss0 Hss Hwb WS KM KD.
  unfold RKscanA. intros x1 x5 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m v0 zp1 zp2 zp3 zresv c SINV Hc.
  stg_open SINV.
  pose proof (rleA_scanw RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 G_LO LOS SPH LAY BEL IO LV LOW
                m X0 x1 x5 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 Hla Hss0 Hss Hwb WS) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & SP & Hc1'); clear Hc1.
  unfold scanpostR in SP. cbv zeta in SP.
  destruct SP as [(EF & u1 & u5 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u26 & u29 & u30 & u31 & m1 & W1 & ->)
                 |(ET & u1 & u5 & u10 & u11 & u12 & u14 & u15 & u16 & u17 & u26 & u29 & u30 & u31 & m1 & W1 & ->)].
  - pose proof (RINVA_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    eapply (KM EF); [exact SINV1| exact Hc1'].
  - pose proof (RINVA_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    eapply (KD ET); [exact SINV1| exact Hc1'].
Qed.
End STG.
