(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_tr_bt9.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 RefBuildTree4 GenBitlenModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trbtA_iface Z_trbtA1 Z_trbtA3 Z_trbtA5 Z_trbtA2 Z_trbtA4 Z_trbtA7 Z_trbtA8.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trbtA9 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface4parrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface@arr_get_set_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIfaceAarr_get_set_otherC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA29AM_shift0K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4avctC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4list01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA79bt4_slotsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>BuildTreeModel6bt_updC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA9=l4A_iter_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA74al4RK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideK47Corelib4Init5Logic3and01C47Corelib4Init5Logic3notC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7and_indC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneI47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega5Tauto8GFormula02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview<avct_zlengthc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA98AM_shiftC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA7?l4A_remove_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA7:l4A_removeC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview3av8C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes6option01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6ibs_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>call_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac8call_ctxK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacDrw_cells_transport_sC47Corelib4Init9Datatypes6lengthK46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr?u8arr_transportC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>BuildTreeModel7bt_heapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees:pqdownheapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA7=l4A_node_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA78l4A_nodeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameFstk_transport_disjointK47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z9SendModel=wrap16_range'K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trcbA4;wrap8_rangeK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;av8_zlengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA8=l4A_down_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA88l4A_downC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P8Z_tr_bt98l4_modelC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees@build_tree_loop4I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6leb_leC47Corelib4Init5Logic5proj2K47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z6leb_gtK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit4u16sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr6u32arrK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC56Stdlib6ZArith6BinInt1Z3divK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_setK46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z=RefBuildTree44dmaxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init5Logic4True01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op203I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA75BT_L4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface;ZA_BT_PARTBI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id00I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA3:Z_PQ_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haII47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA77L4_NODEI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA77L4_DOWNK47Corelib4Init9Datatypes4bool02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA9>bt_loop4A_postC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses7rew_iffc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA98l4A_iterC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z8inj_succ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Notation W5h lo x9 L T N := [(lo%Z, bv_unsigned x9); (T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Ltac name_term X EX t :=
  let H := fresh in
  assert (H : exists X0, X0 = t) by (eexists; reflexivity);
  destruct H as [X EX]; rewrite <- ?EX in *.

Definition l4A_iter_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM node lo : Z) (BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 FC' DL' HP' DP' pcx m',
    ms' = MS (al4R L T (HL - 1) (node + 1) x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom bsegs)
    /\ munch (W5h lo x9 L T N) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned x9)
    /\ u8arr bsegs m' T (u16s (avct FC' DL' N)) /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz (HL - 1)); C4 (wz (HM - 2))]
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ (forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP' i < N) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256)
    /\ ((pcx = BT_L4 /\ 2 <= HL - 1 /\ R = build_tree_loop4 f (bt_upd s t FC' DL' HP' (HL - 1) (HM - 2) DP' BC OL SL MC) t (node + 1))
        \/ (pcx = ZA_BT_PARTB /\ HL - 1 < 2 /\ R = bt_upd s t FC' DL' HP' (HL - 1) (HM - 2) DP' BC OL SL MC)).

Section L4I.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma AM_shift : forall (W W' : list ivl) (M0 m : mem), sub_fp W' W -> munch W M0 m -> wmono bsegs M0 m ->
  (forall m', munch W M0 m' -> wmono bsegs M0 m' -> ART RT Σ m') -> forall m', munch W' m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof. exact (AM_shift0 RT Σ). Qed.

Lemma l4A_iter : forall (s : deflate_state) (t : tree_id) (T N HL HM node lo E : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state)
    (x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m T (u16s (avct FC DL N)) -> u32arr bsegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bsegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bsegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells bsegs m (bv_unsigned x9 + 256) (bt4_slots L T E) ->
  mem_inv bsegs m -> (forall m', munch (W5h lo x9 L T N) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  stk bsegs m lo (bv_unsigned x9) -> lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL < 573 -> 0 <= node < N -> 3 <= HM <= 573 -> 0 <= E < 2^32 ->
  R = build_tree_loop4 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t node ->
  evt bsegs (l4A_iter_post L s t T N HL HM node lo BC OL SL MC f R x8 x9 gp tp F fc m)
      (MS (al4R L T HL node x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz BT_L4) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC FR MI AM STK LO LOs LOt SPH AL4 RT1 RT2 RN LFC LDL LHP LDP PQ RFC RDP RHL Rnode RHM RE ER.
  pose proof (munch_refl (W5h lo x9 L T N) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). unfold Z_PQ_STACK in LO.
  assert (SUB45 : sub_fp (W4h lo x9 L) (W5h lo x9 L T N)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  assert (SUB5m : sub_fp (W5m L T N) (W5h lo x9 L T N)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT.
  unfold bt4_slots in FR.
  pose proof (AM_shift _ _ _ _ SUB45 MU WM AM) as AM4.
  call (l4A_remove RT AF Σ L LAY INs s t T N HL HM node lo E FC DL HP DP BC OL SL MC x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp).
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact FR. } 1:{ exact MI. } 1:{ exact AM4. }
  1:{ exact STK. } 1:{ unfold Z_PQ_STACK; lia. } 1:{ exact LOs. } 1:{ exact LOt. } 1:{ exact SPH. }
  1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LHP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ exact RHL. }
  clear AM4.
  pose proof (PQ 1 ltac:(lia)) as Rn.
  match goal with EQ2 : pqdownheap _ _ _ = bt_upd _ _ _ _ ?hp2 _ _ _ _ _ _ _, H : u32arr bsegs ?mm _ (av32 ?hp2 573), HD : u8arr bsegs ?mm (dl_As L + 5308) _, HG : rw_cells bsegs ?mm (dl_As L + 5300) _,
                   HLn : arr_len ?hp2 = 573, HQ : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get ?hp2 i < N,
                   HFR : rw_cells bsegs ?mm (bv_unsigned x9 + 256) _, HT : u8arr bsegs ?mm T _, MUr : munch _ m ?mm, WMr : wmono bsegs m ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename hp2 into HP2; rename EQ2 into E2; rename HLn into LHP2; rename HQ into PQ2; pose proof (PQ2 1 ltac:(lia)) as Rm;
    assert (EHP2 : HP2 = ds_heap (pqdownheap (bt_upd s t FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP BC OL SL MC) t 1)) by (rewrite E2, bt_heap; reflexivity);
    pose proof (AM_shift _ _ _ _ SUB5m MUr WMr AM) as AM5;
    call (l4A_node RT AF Σ L LAY INs T N (HL - 1) HM node (arr_get HP 1) (arr_get HP2 1) E FC DL HP2 DP);
    [exact HT| exact H| exact HD| exact HG| exact HFR| eassumption| exact AM5| lia| exact SPH| exact AL4| exact RT1| exact RT2| exact RN| exact LFC| exact LDL| exact LHP2| exact LDP| exact RFC| exact RDP
    | reflexivity| exact Rn| exact Rm| exact Rnode| lia| exact RHM| exact RE|]; clear AM5 end.
  match goal with H : u8arr bsegs _ T (u16s (avct ?fc' ?dl' N)) |- _ => name_term FC' EFC fc'; name_term DL' EDL dl'; rename H into ARR' end.
  match goal with H : u32arr bsegs _ _ (av32 ?hp3 573) |- _ => name_term HP3 EHP3 hp3; rename H into HPA3 end.
  match goal with H : u8arr bsegs _ (dl_As L + 5308) (av8 ?dp' 573) |- _ => name_term DP' EDP dp'; rename H into DPA' end.
  assert (LFC' : arr_len FC' = N) by (rewrite EFC, arr_len_set; exact LFC).
  assert (LDL' : arr_len DL' = N) by (rewrite EDL, !arr_len_set; exact LDL).
  assert (LHP3 : arr_len HP3 = 573) by (rewrite EHP3, !arr_len_set; exact LHP2).
  assert (LDP' : arr_len DP' = 573) by (rewrite EDP, arr_len_set; exact LDP).
  assert (RFC' : forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).
  { intros i Hi. rewrite EFC. destruct (Z.eq_dec node i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RFC; exact Hi]. }
  assert (RDP' : forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256).
  { intros i Hi. rewrite EDP. destruct (Z.eq_dec node i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply wrap8_range| rewrite arr_get_set_other by exact NE; apply RDP; exact Hi]. }
  assert (E31 : arr_get HP3 1 = node) by (rewrite EHP3; apply arr_get_set_same; rewrite !arr_len_set; lia).
  assert (PQ3 : forall i, 1 <= i <= HL - 1 -> 0 <= arr_get HP3 i < N).
  { intros i Hi. rewrite EHP3. destruct (Z.eq_dec 1 i) as [<-|NE1]; [rewrite arr_get_set_same by (rewrite !arr_len_set; lia); exact Rnode|].
    rewrite arr_get_set_other by exact NE1. destruct (Z.eq_dec (HM - 2) i) as [<-|NE2]; [rewrite arr_get_set_same by (rewrite !arr_len_set; lia); exact Rm|].
    rewrite arr_get_set_other by exact NE2. destruct (Z.eq_dec (HM - 1) i) as [<-|NE3]; [rewrite arr_get_set_same by lia; exact Rn|].
    rewrite arr_get_set_other by exact NE3. apply PQ2. exact Hi. }
  pose proof (avct_zlength FC' DL' N ltac:(lia)) as LCT'. pose proof (av8_zlength DP' 573 ltac:(lia)) as L8'.
  match goal with HG : rw_cells bsegs ?mm (dl_As L + 5300) _, HS : stk bsegs ?mm _ _, HFR : rw_cells bsegs ?mm (bv_unsigned x9 + 256) _,
                   MUr : munch _ m ?mm, WMr : wmono bsegs m ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (AM_shift _ _ _ _ SUB45 MUr WMr AM) as AM4;
    call (l4A_down RT AF Σ L LAY INs s t T N (HL - 1) (HM - 2) node (arr_get HP 1) lo E FC' DL' HP3 DP' BC OL SL MC);
    [exact ARR'| exact HPA3| exact DPA'| exact HG| exact HFR| eassumption| exact AM4| exact HS| unfold Z_PQ_STACK; lia| exact LOs| exact LOt| exact SPH| exact AL4| exact RT1| exact RT2| exact RN| exact LFC'| exact LHP3
    | exact PQ3| exact RFC'| exact RDP'| lia| lia|]; clear AM4 end.
  match goal with EQf : pqdownheap _ _ _ = bt_upd _ _ _ _ ?hpf _ _ _ _ _ _ _, H : u32arr bsegs _ _ (av32 ?hpf 573) |- _ =>
    rename hpf into HPf; rename EQf into Ef; rename H into HPAf;
    assert (EHPf : HPf = ds_heap (pqdownheap (bt_upd s t FC' DL' HP3 (HL - 1) (HM - 2) DP' BC OL SL MC) t 1)) by (rewrite Ef, bt_heap; reflexivity) end.
  pose proof (l4_model s t BC OL SL MC FC DL HP HL HM DP node f R HP2 (arr_get HP2 1) FC' DL' HP3 DP' HPf ER EHP2 eq_refl EFC EDL EHP3 EDP EHPf) as EM.
  apply evt_done. unfold l4A_iter_post. do 12 eexists. exists FC', DL', HPf, DP'. do 2 eexists.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ARR'|]. split; [exact HPAf|]. split; [eassumption|]. split; [eassumption|].
  split; [exact LFC'|]. split; [exact LDL'|]. split; [assumption|]. split; [exact LDP'|]. split; [assumption|]. split; [exact RFC'|]. split; [exact RDP'|].
  match goal with H : _ /\ _ \/ _ /\ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - left. split; [reflexivity|]. split; [exact K|]. rewrite (proj2 (Z.leb_le 2 (HL - 1)) K) in EM. exact EM.
  - right. split; [reflexivity|]. split; [exact K|]. rewrite (proj2 (Z.leb_gt 2 (HL - 1)) K) in EM. exact EM.
Qed.

Definition bt_loop4A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N lo E : Z) (BC : arr) (OL SL MC : Z) (R : deflate_state)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 FC' DL' HP' DP' HM' node' m',
    ms' = MS (al4R L T 1 node' x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz ZA_BT_PARTB) fc None m' (seg_rom bsegs)
    /\ munch (W5h lo x9 L T N) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned x9)
    /\ u8arr bsegs m' T (u16s (avct FC' DL' N)) /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM')]
    /\ rw_cells bsegs m' (bv_unsigned x9 + 256) (bt4_slots L T E)
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ 0 <= arr_get HP' 1 < N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP' i < 256)
    /\ 1 <= HM' <= 571 /\ 0 <= node'
    /\ R = bt_upd s t FC' DL' HP' 1 HM' DP' BC OL SL MC.

Lemma bt_loop4A : forall (f : nat) (s : deflate_state) (t : tree_id) (T N HL HM node lo E : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (R : deflate_state) (M0 : mem)
    (x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m T (u16s (avct FC DL N)) -> u32arr bsegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bsegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bsegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells bsegs m (bv_unsigned x9 + 256) (bt4_slots L T E) ->
  mem_inv bsegs m -> munch (W5h lo x9 L T N) M0 m -> wmono bsegs M0 m -> (forall m', munch (W5h lo x9 L T N) M0 m' -> wmono bsegs M0 m' -> ART RT Σ m') ->
  stk bsegs m lo (bv_unsigned x9) -> lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  2 <= HL -> HL <= Z.of_nat f -> 0 <= node -> node + HL <= N -> 2 * HL <= HM + 1 -> HM <= 573 -> 0 <= E < 2^32 ->
  R = build_tree_loop4 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t node ->
  evt bsegs (bt_loop4A_post L s t T N lo E BC OL SL MC R x8 x9 gp tp F fc M0)
      (MS (al4R L T HL node x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz BT_L4) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA DPA GC FR MI MU WM AM STK LO LOs LOt SPH AL4 RT1 RT2 RN LFC LDL LHP LDP PQ RFC RDP RHL Hf Rnode RC RK RHM RE ER.
  { exfalso. lia. }
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). unfold Z_PQ_STACK in LO.
  unfold bt4_slots in FR.
  pose proof (AM_shift _ _ _ _ (fun xx Hxx => Hxx) MU WM AM) as AMi.
  call (l4A_iter s t T N HL HM node lo E FC DL HP DP BC OL SL MC f R x5 x6 x7 x8 x9 x10 x11 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp).
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact FR. } 1:{ exact MI. } 1:{ exact AMi. }
  1:{ exact STK. } 1:{ unfold Z_PQ_STACK; lia. } 1:{ exact LOs. } 1:{ exact LOt. } 1:{ exact SPH. }
  1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact RE. } 1:{ exact ER. }
  clear AMi.
  match goal with H : _ \/ _ |- _ => destruct H as [(-> & K & ER')|(-> & K & ER')] end.
  - match goal with HT : u8arr bsegs ?mm T (u16s (avct ?fc' ?dl' N)), HA : u32arr bsegs ?mm _ (av32 ?hp' 573), HD : u8arr bsegs ?mm (dl_As L + 5308) (av8 ?dp' 573),
                     HG : rw_cells bsegs ?mm (dl_As L + 5300) _, HS : stk bsegs ?mm _ _, HFR : rw_cells bsegs ?mm (bv_unsigned x9 + 256) _,
                     MUr : munch _ M0 ?mm, WMr : wmono bsegs M0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N (HL - 1) (HM - 2) (node + 1) lo E fc' dl' hp' dp' BC OL SL MC R M0);
        [exact HT| exact HA| exact HD| exact HG| exact HFR| eassumption| exact MUr| exact WMr| exact AM| exact HS| unfold Z_PQ_STACK; lia| exact LOs| exact LOt| exact SPH| exact AL4| exact RT1| exact RT2| exact RN
        | assumption| assumption| assumption| assumption| assumption| assumption| assumption| exact K| lia| lia| lia| lia| lia| exact RE| exact ER'] end.
  - replace (HL - 1) with 1 in * by lia.
    apply evt_done. unfold bt_loop4A_post. do 12 eexists.
    match goal with HT : u8arr bsegs ?mm T (u16s (avct ?fc' ?dl' N)), HA : u32arr bsegs ?mm _ (av32 ?hp' 573), HD : u8arr bsegs ?mm (dl_As L + 5308) (av8 ?dp' 573),
                     HQ : forall i, 1 <= i <= 1 -> _, HS : stk bsegs ?mm _ _, HFR : rw_cells bsegs ?mm (bv_unsigned x9 + 256) _ |- _ =>
      exists fc', dl', hp', dp', (HM - 2), (node + 1); eexists;
      split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact HS|]; split; [exact HT|]; split; [exact HA|]; split; [exact HD|]; split; [eassumption|];
      split; [exact HFR|];
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [apply HQ; lia|]; split; [assumption|]; split; [assumption|];
      split; [lia|]; split; [lia| exact ER'] end.
Qed.
End L4I.
