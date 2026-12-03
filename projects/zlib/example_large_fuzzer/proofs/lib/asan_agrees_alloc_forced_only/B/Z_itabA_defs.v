(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees ItableModel RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Z_bkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_iimgA ZA_itab_kit Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_itabA_defs () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs6tx_spaK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic3notc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_Frc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs4tx_LC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AsK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsidec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs4tx_Wc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_W1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list02I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs4itxA00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsi99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7itx_rtA00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_m0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7tx_callc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7tx_dselc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs4tx_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState:iset_codesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9iset_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Z_infl_iface;it_bits_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9iset_workc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs<it_res_statec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_tyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_lensc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7tx_lofsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs8tx_codesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8is_codesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Z_infl_iface;it_bits_getC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_workC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z8Inftrees=inflate_tableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Z_infl_iface9it_resultI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7itx_okA00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5xo_AsC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5xo_Frc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5xo_loc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7xo_sepFC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3IST00i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs3ITM00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5ist_Ac99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tm_muc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs:W1_apart_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9isA_munchI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5ist_Tc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs:W1_apart_TC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9isT_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep8ist_lensc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs=W1_apart_lensC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep;ilens_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep7ist_winC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=is_window_blkc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs6xo_winC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep7ist_layC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep8istrm_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep:iwin_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep9ichunk_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3isTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep5ilensC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit6u16arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr6u32arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4iwinc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7xo_arrsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5iarrsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs6xo_layC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep8ilay_okAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=iset_distbitsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState<iset_lenbitsK47Corelib4Init5Logic3and01C47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep;ilay_okA_wbK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3IST01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep3isAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState:is_lenbitsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs8tx_tablec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs7tx_bitsC45stdpp9bitvector;definitions7Z_to_bvc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_gpc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_tpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs4tx_Fc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs5tx_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs:itab_postAI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs6tx_uspC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_itabA_defs9PC_IT_EPI".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition PC_IT_CNT0 : Z := 0xa5318.
Definition PC_IT_CNT : Z := 0xa5344.
Definition PC_IT_MAX0 : Z := 0xa53c4.
Definition PC_IT_MAXJ : Z := 0xa54c0.
Definition PC_IT_MINL : Z := 0xa54d4.
Definition PC_IT_KRAFT : Z := 0xa5504.
Definition PC_IT_MAX1 : Z := 0xa5fd0.
Definition PC_IT_OFFS : Z := 0xa560c.
Definition PC_IT_SORT0 : Z := 0xa56c0.
Definition PC_IT_SORTS : Z := 0xa56ec.
Definition PC_IT_SORTN : Z := 0xa56f0.
Definition PC_IT_SORT : Z := 0xa56f8.
Definition PC_IT_TYPE : Z := 0xa57b4.
Definition PC_IT_DISTS : Z := 0xa5808.   (* large's beq s7,a0 at 0xa57d0 -> 0xa5820 *)
Definition PC_IT_COMMON : Z := 0xa5840.
Definition PC_IT_INIT : Z := 0xa58a0.
Definition PC_IT_REENT : Z := 0xa58e4.
Definition PC_IT_SUBJ : Z := 0xa58ec.
Definition PC_IT_TRIP : Z := 0xa5908.
Definition PC_IT_JOIN : Z := 0xa59c0.
Definition PC_IT_FILL : Z := 0xa5a04.
Definition PC_IT_INCR0 : Z := 0xa5a84.
Definition PC_IT_INCR : Z := 0xa5a98.
Definition PC_IT_HUFF : Z := 0xa5aac.
Definition PC_IT_NEXT : Z := 0xa5b88.
Definition PC_IT_SUB : Z := 0xa5ba0.
Definition PC_IT_LEFT : Z := 0xa5bec.
Definition PC_IT_USED : Z := 0xa5c50.
Definition PC_IT_DONE : Z := 0xa5db4.
Definition PC_IT_TAIL : Z := 0xa5e14.
Definition PC_IT_RET0 : Z := 0xa5e74.
Definition PC_IT_EPI : Z := 0xa5e7c.
Definition PC_IT_NOSYM : Z := 0xa6004.
Definition PC_IT_TRAP : Z := 0xa60e0.

Record itxA : Type := mkITX {
  tx_L : ilay; tx_s : inflate_state; tx_ty : codetype; tx_dsel : bool; tx_lofs : Z; tx_codes : Z; tx_lo : Z; tx_m0 : mem;
  tx_usp : Z; tx_spa : Z; tx_Fr : Z; tx_gp : word; tx_tp : word; tx_F : bvmap 5 word; tx_fc : bv 32
}.

Definition tx_W1 (X : itxA) : list ivl :=
  [(tx_spa X + 16, tx_spa X + 128); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X) + 808, il_As (tx_L X) + 7160)].

Definition tx_W (X : itxA) : list ivl :=
  [(tx_spa X + 16, tx_spa X + 128); (tx_Fr X + 32, tx_Fr X + 64); (tx_Fr X + 96, tx_Fr X + 128); (il_As (tx_L X), il_As (tx_L X) + ZI_SIZE)].

Lemma tx_W1_sub : forall X, sub_fp (tx_W1 X) (tx_W X).
Proof.
  intros X x. unfold tx_W1, tx_W. cbn [outside inside fst snd]. intros H. lia.
Qed.

Definition tx_lens (X : itxA) : arr := is_lens (tx_s X).
Definition tx_bits (X : itxA) : Z := it_bits_get (tx_dsel X) (tx_s X).
Definition tx_table (X : itxA) : Z := is_next (tx_s X).

Definition tx_lensA (X : itxA) : Z := il_As (tx_L X) + 168 + 2 * tx_lofs X.
Definition tx_bitsA (X : itxA) : Z := il_As (tx_L X) + (if tx_dsel X then 140 else 136).
Definition tx_cnt (X : itxA) : Z := tx_Fr X + 32.
Definition tx_ofs (X : itxA) : Z := tx_Fr X + 96.

Definition tx_bitsSh (X : itxA) : Z := Z.shiftr (tx_bitsA X) 3 + SHB.

Definition tx_tabSh (X : itxA) : Z := Z.shiftr (il_As (tx_L X) + 160) 3 + SHB.

Record itx_okA (X : itxA) : Prop := mkITXok {
  xo_spa : 0x7fff7f800000 <= tx_spa X /\ tx_spa X + 272 <= 2^47;
  xo_lo : tx_lo X <= tx_spa X;
  xo_Fr : 0x5f9a00 <= tx_Fr X /\ tx_Fr X mod 64 = 0 /\ tx_Fr X + 256 <= tx_lo X;
  xo_As : 0 < il_As (tx_L X) /\ il_As (tx_L X) mod 16 = 0 /\ il_As (tx_L X) + ZI_SIZE <= tx_lo X /\ il_As (tx_L X) + ZI_SIZE <= 2^47;
  xo_win : is_window_blk (tx_s X) <> None -> il_Aw (tx_L X) + ZI_WIN <= tx_lo X /\ (tx_Fr X + 256 <= il_Aw (tx_L X) \/ il_Aw (tx_L X) + ZI_WIN <= tx_Fr X);
  xo_sh : SHB <= shad (tx_Fr X) /\ shad (tx_Fr X) + 32 <= 17594333495296 /\ shad (tx_Fr X + 32) = shad (tx_Fr X) + 4 /\ shad (tx_Fr X + 96) = shad (tx_Fr X) + 12;
  xo_sepF : tx_Fr X + 256 <= il_As (tx_L X) \/ il_As (tx_L X) + ZI_SIZE <= tx_Fr X;
  xo_sepH : tx_Fr X + 256 <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= tx_Fr X;
  xo_sepA : il_As (tx_L X) + ZI_SIZE <= shad (tx_Fr X) \/ shad (tx_Fr X) + 32 <= il_As (tx_L X);
  xo_codes : 0 <= tx_lofs X /\ 0 <= tx_codes X /\ tx_lofs X + tx_codes X <= 320;
  xo_arrs : iarrs (tx_s X);
  xo_lay : ilay_okA haII (tx_L X) (tx_s X)
}.

Section RTS.
Variable RT : rt_sig.
Record itx_rtA (Σ : rts RT) (X : itxA) : Prop := mkITXrt {
  xr_art : ART RT Σ (tx_m0 X);
  xr_low : rt_sp0 RT Σ - STACK_WIN <= tx_lo X;
  xr_in : In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ);
  xr_wc1 : wclient (tx_W1 X) (rt_live RT Σ) (rt_frames RT Σ) (tx_lo X);
  xr_wc : wclient (tx_W X) (rt_live RT Σ) (rt_frames RT Σ) (tx_lo X)
}.
Hypothesis AF : art_facts RT.
Lemma itx_AM1 : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W1 X) (tx_m0 X) m' -> wmono bsegs (tx_m0 X) m' -> ART RT Σ m'.
Proof. intros Σ X [HA LOW _ WC1 _] m' MU WM. exact (ART_of_munch RT AF Σ (tx_m0 X) m' (tx_W1 X) (tx_lo X) HA LOW MU WM WC1). Qed.
Lemma itx_AM : forall Σ X, itx_rtA Σ X -> forall m', munch (tx_W X) (tx_m0 X) m' -> wmono bsegs (tx_m0 X) m' -> ART RT Σ m'.
Proof. intros Σ X [HA LOW _ _ WC] m' MU WM. exact (ART_of_munch RT AF Σ (tx_m0 X) m' (tx_W X) (tx_lo X) HA LOW MU WM WC). Qed.
End RTS.

Ltac itx_am AF XR :=
  let AM := fresh "AM" in let IN := fresh "IN" in
  pose proof (itx_AM1 _ AF _ _ XR) as AM; pose proof (xr_in _ _ _ XR) as IN; unfold tx_W1 in AM.
Ltac itx_amW AF XR :=
  let AM := fresh "AM" in let IN := fresh "IN" in
  pose proof (itx_AM _ AF _ _ XR) as AM; pose proof (xr_in _ _ _ XR) as IN; unfold tx_W in AM.

Definition it_res_state (s : inflate_state) (dsel : bool) (tb : arr) (nxt bts : Z) (wk : arr) : inflate_state :=
  iset_work (it_bits_set dsel (iset_next (iset_codes s tb) nxt) bts) wk.

Definition tx_call (X : itxA) : Z * arr * Z * Z * arr :=
  inflate_table (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)).

Lemma it_result_eq : forall X ret tb nxt bts wk, tx_call X = (ret, tb, nxt, bts, wk) ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof. intros X ret tb nxt bts wk H. unfold P.Z_infl_iface.it_result. unfold tx_call, tx_lens, tx_table, tx_bits in H. rewrite H. reflexivity. Qed.

Definition itab_postA (X : itxA) : machine_state -> Prop :=
  fun ms => exists (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
    ms = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz ret) x11 x12 x13 x14 x15 x16 x17
                 (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
            (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs)
    /\ it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s')
    /\ IST haII bsegs m (tx_L X) s' /\ mem_inv bsegs m /\ munch (tx_W X) (tx_m0 X) m /\ wmono bsegs (tx_m0 X) m.

Definition it_loc (c16 c24 c32 c40 c48 c56 c64 c72 c80 c88 c96 c104 c112 : cell) (X : itxA) : list cell :=
  [c16; c24; c32; c40; c48; c56; c64; c72; c80; c88; c96; c104; c112; C8 (wz (il_As (tx_L X) + 160))].

Record ITM (X : itxA) (loc : list cell) (cnt ofs wk tb : arr) (m : mem) : Prop := mkITM {
  tm_loc : rw_cells bsegs m (tx_spa X + 16) loc;
  tm_ofs : u8arr bsegs m (tx_Fr X + 98) (u16s (av16s ofs 1 15));
  tm_cnt : u8arr bsegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  tm_work : u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288);
  tm_codes : u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  tm_zc : zsh bsegs m (tx_Fr X + 32) 4;
  tm_zo : zsh bsegs m (tx_Fr X + 96) 4;
  tm_mi : mem_inv bsegs m;
  tm_mu : munch (tx_W1 X) (tx_m0 X) m;
  tm_wm : wmono bsegs (tx_m0 X) m
}.

Lemma W1_apart_A : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X)) 168.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_T : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 7160) 16.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.
Lemma W1_apart_lens : forall X, itx_okA X -> disjoint_from (tx_W1 X) (il_As (tx_L X) + 168) 640.
Proof. intros X XO. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO). pose proof (xo_sepF X XO). unfold tx_W1 in *. cbn [disjoint_from]. lia. Qed.

Lemma ITM_isA : forall X loc cnt ofs wk tb m, itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> ITM X loc cnt ofs wk tb m -> isA haII bsegs m (tx_L X) (tx_s X).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_itabA_defs ()) [] "h02STh12TMh21Xh32XOh43cnth53loch61mh73ofsh82tbh92wkp;1p;5p;7p;6p;8p;2p;:g00;Nj1?Tg0044j10Tg00\Oj14Tg00\mj15Tg00]Pj1>Tg01Oij1:Tg00^2j13Tg007mj12Tg014Fj11Tg01f;j57Tg01gZj76Tg00H9j18Tg01i>j69Tg01j]j8=Tg01lAj2<Tg01mjl:;Tg00T<g01oM#?g0000R0g00Ua#0#0#0R1#0#0#0#4#5%41#5#>[f6R1#:g020mR2g00n6R3f7R4#3%24%14D7f8R5P4P1f5R6f4R7f3R8f2R9F6P2P3f9R:#3R;P8%2:R<%1:R=%8:P2P3P;P<P=f1E9P:P5P4P1P6P7P8f0G=1<:9M:;W1W0W3W6X80X90X70W4W5W2o"). Qed.
Lemma ITM_isT : forall X loc cnt ofs wk tb m, itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> ITM X loc cnt ofs wk tb m -> isT bsegs m (tx_L X) (tx_s X).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_itabA_defs ()) [] "h02STh12TMh21Xh32XOh43cnth53loch61mh73ofsh82tbh92wkp;1p;5p;7p;6p;8p;2p;9g00;Nj1?Tg0044j10Tg00\Oj14Tg00\mj15Tg00]Pj1>Tg01Oij1:Tg00^2j13Tg007mj12Tg014Fj11Tg01f;j57Tg01gZj76Tg00H9j18Tg022Kj69Tg01j]j8=Tg023jj2<Tg025Sl9;Tg00T<g01oM#?g0000R0g00Ua#0#0#0R1#0#0#0#4#5%41#5#>[f6R1#:g020mR2g00n6R3f7R4#3%24%14D7f8R5P4P1f5R6f4R7f3R8f2R9F6P3f9R:#3R;P8%2:R<%1:R=%8:P2P3P;P<P=f1E9P:P5P4P1P6P7P8f0G=1<:9M9;W1W0W3W6X80X90X70W4W5W2o"). Qed.
Lemma ITM_ilens : forall X loc cnt ofs wk tb m, itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> ITM X loc cnt ofs wk tb m -> ilens bsegs m (tx_L X) (tx_s X).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_itabA_defs ()) [] "h02STh12TMh21Xh32XOh43cnth53loch61mh73ofsh82tbh92wkp;1p;5p;7p;6p;8p;2p;9g00;Nj1?Tg0044j10Tg00\Oj14Tg00\mj15Tg00]Pj1>Tg01Oij1:Tg00^2j13Tg007mj12Tg014Fj11Tg01f;j57Tg01gZj76Tg00H9j18Tg0276j69Tg01j]j8=Tg028Xj2<Tg02:Dl9;Tg00T<g01oM#?g0000R0g00Ua#0#0#0R1#0#0#0#4#5%41#5#>[f6R1#:g020mR2g00n6R3f7R4#3%24%14D7f8R5P4P1f5R6f4R7f3R8f2R9F6P3f9R:#3R;P8%2:R<%1:R=%8:P2P3P;P<P=f1E9P:P5P4P1P6P7P8f0G=1<:9M9;W1W0W3W6X80X90X70W4W5W2o"). Qed.
Lemma ITM_iwin : forall X loc cnt ofs wk tb m, itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> ITM X loc cnt ofs wk tb m -> iwin bsegs m (tx_L X) (tx_s X).
Proof.
  (* a hand proof replaces the replayed term, which spelled the 1.3.1 tx_W1 (spa + 96, As + 792 .. As + 7144) *)
  intros X loc cnt ofs wk tb m XO ST TM.
  eapply iwin_munch; [exact (ist_win _ _ _ _ _ ST)| exact (tm_mu X loc cnt ofs wk tb m TM)|].
  intros NE.
  pose proof (xo_win X XO NE) as (W1 & W2). pose proof (xo_As X XO) as AS. pose proof (xo_Fr X XO) as FR. pose proof (xo_lo X XO) as LO.
  pose proof (ist_lay _ _ _ _ _ ST) as (_ & _ & _ & _ & _ & LW).
  destruct (LW NE) as (_ & AP & _).
  unfold apart in AP. unfold tx_W1. cbn [disjoint_from]. lia.
Qed.
Lemma IST_result : forall X m tb nxt bts wk,
  itx_okA X -> isA haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk) ->
  isT bsegs m (tx_L X) (tx_s X) -> ilens bsegs m (tx_L X) (tx_s X) ->
  u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  iwin bsegs m (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  IST haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb nxt bts wk).
Proof.
  intros X m tb nxt bts wk XO GA GT Gl Gw Gc Gwin LW LT. pose proof (xo_arrs X XO) as ARRS. pose proof (xo_lay X XO) as LAY.
  unfold it_res_state, P.Z_infl_iface.it_bits_set in *. destruct (tx_dsel X).
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| exact LAY]].
    unfold iarrs in *. ired. tauto.
  - constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| | apply (ilay_okA_wb haII _ (tx_s X)); [reflexivity| exact LAY]].
    unfold iarrs in *. ired. tauto.
Qed.

Lemma isA_result_same : forall X m tb wk, isA haII bsegs m (tx_L X) (tx_s X) ->
  isA haII bsegs m (tx_L X) (it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk).
Proof.
  intros X m tb wk GA. unfold it_res_state, P.Z_infl_iface.it_bits_set, tx_bits, tx_table, P.Z_infl_iface.it_bits_get. destruct (tx_dsel X); exact GA.
Qed.

Lemma itab_postA_intro : forall X (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (m : mem) ret s',
  x10 = wz ret ->
  it_result (tx_ty X) (tx_dsel X) (tx_lofs X) (tx_codes X) (tx_s X) = (ret, s') ->
  IST haII bsegs m (tx_L X) s' -> mem_inv bsegs m -> munch (tx_W X) (tx_m0 X) m -> wmono bsegs (tx_m0 X) m ->
  itab_postA X (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
                  (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs)).
Proof.
  intros until s'. intros -> ER ST MI MU WM. unfold itab_postA. do 25 eexists. split; [reflexivity|].
  split; [exact ER|]. split; [exact ST|]. split; [exact MI|]. split; [exact MU| exact WM].
Qed.
