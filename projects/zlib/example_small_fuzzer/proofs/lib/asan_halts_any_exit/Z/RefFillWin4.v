(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefFillWin4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefFillWin4 () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_wsrI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_slC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel7wf_lookK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_wszI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_insC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_hwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>set_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_len_fillC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_inbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_get_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz@fill_window_high".

Module RefFillWin1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable S : Z.
Variable sp : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.

Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).


Definition LF : franges :=
  [(sp - 176, 176); (S + 128, 4); (S + 152, 8); (S + 172, 12); (S + 5932, 4); (S + 5944, 8);
   (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].


Definition fr_layout : list (Z * nat) :=
  [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat); (48, 8%nat);
   (56, 8%nat); (64, 8%nat); (72, 8%nat); (80, 8%nat); (88, 8%nat)].


Definition CSTL (s : deflate_state) : Prop :=
  arr_len (ds_window s) = 2 * ws /\ arr_len (ds_prev s) = ws /\ arr_len (ds_head s) = hs
  /\ cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds
  /\ ds_w_size s = ws /\ ds_hash_size s = hs.





Lemma fr_layout_within : layout_within fr_layout 96 = true.
Proof. vm_compute. reflexivity. Qed.


Definition shv (m : Z) : Z := if m <? ws then 0 else m - ws.
Definition LB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)].


Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P20 & P2 & P8 & P9 & P18 & P19 & P21 & P22).





Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.





Lemma CSTL_set_window : forall s w', CSTL s -> arr_len w' = 2 * ws -> CSTL (set_window s w').
Proof. intros s w' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.






Definition slide_fields (s1 : deflate_state) : deflate_state :=
  let s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws)) in
  let s3 := set_strstart s2 (ds_strstart s1 - ws) in
  let s4 := set_block_start s3 (ds_block_start s1 - ws) in
  if ds_strstart s1 - ws <? ds_insert s1 then set_insert s4 (ds_strstart s1 - ws) else s4.


Local Ltac in_LF := unfold LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].


Local Ltac cstl := intros; unfold CSTL in *; dsred; assumption.
Lemma CSTL_match_start : forall s v, CSTL s -> CSTL (set_match_start s v). Proof. cstl. Qed.
Lemma CSTL_strstart : forall s v, CSTL s -> CSTL (set_strstart s v). Proof. cstl. Qed.
Lemma CSTL_lookahead : forall s v, CSTL s -> CSTL (set_lookahead s v). Proof. cstl. Qed.
Lemma CSTL_block_start : forall s v, CSTL s -> CSTL (set_block_start s v). Proof. cstl. Qed.
Lemma CSTL_ins_h : forall s v, CSTL s -> CSTL (set_ins_h s v). Proof. cstl. Qed.
Lemma CSTL_insert : forall s v, CSTL s -> CSTL (set_insert s v). Proof. cstl. Qed.
Lemma CSTL_high_water : forall s v, CSTL s -> CSTL (set_high_water s v). Proof. cstl. Qed.

Lemma CSTL_set_head : forall s h', CSTL s -> arr_len h' = hs -> CSTL (set_head s h').
Proof. intros s h' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.
Lemma CSTL_set_prev : forall s pv', CSTL s -> arr_len pv' = ws -> CSTL (set_prev s pv').
Proof. intros s pv' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.

End Walk.
End RefFillWin1.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin1.

Module RefFillWin2.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable S : Z.
Variable sp : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.

Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation CSTL := (RefFillWin1.CSTL ds).
Local Notation LF := (RefFillWin1.LF S sp p ds).
Local Notation moreof := (RefFillWin1.moreof ds).
Local Notation CSTL_match_start := (RefFillWin1.CSTL_match_start ds).
Local Notation CSTL_strstart := (RefFillWin1.CSTL_strstart ds).
Local Notation CSTL_lookahead := (RefFillWin1.CSTL_lookahead ds).
Local Notation CSTL_block_start := (RefFillWin1.CSTL_block_start ds).
Local Notation CSTL_ins_h := (RefFillWin1.CSTL_ins_h ds).
Local Notation CSTL_insert := (RefFillWin1.CSTL_insert ds).
Local Notation CSTL_high_water := (RefFillWin1.CSTL_high_water ds).
Local Notation CSTL_set_window := (RefFillWin1.CSTL_set_window ds).
Local Notation CSTL_set_head := (RefFillWin1.CSTL_set_head ds).
Local Notation CSTL_set_prev := (RefFillWin1.CSTL_set_prev ds).
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P20 & P2 & P8 & P9 & P18 & P19 & P21 & P22).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold RefFillWin1.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Definition ck_ra (wrap : Z) : Z := if wrap =? 1 then 0x13614 else 0x1362c.

End Walk.
End RefFillWin2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin2.

Module RefFillWin3.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable S : Z.
Variable sp : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.

Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation CSTL := (RefFillWin1.CSTL ds).
Local Notation LF := (RefFillWin1.LF S sp p ds).
Local Notation moreof := (RefFillWin1.moreof ds).
Local Notation CSTL_match_start := (RefFillWin1.CSTL_match_start ds).
Local Notation CSTL_strstart := (RefFillWin1.CSTL_strstart ds).
Local Notation CSTL_lookahead := (RefFillWin1.CSTL_lookahead ds).
Local Notation CSTL_block_start := (RefFillWin1.CSTL_block_start ds).
Local Notation CSTL_ins_h := (RefFillWin1.CSTL_ins_h ds).
Local Notation CSTL_insert := (RefFillWin1.CSTL_insert ds).
Local Notation CSTL_high_water := (RefFillWin1.CSTL_high_water ds).
Local Notation CSTL_set_window := (RefFillWin1.CSTL_set_window ds).
Local Notation CSTL_set_head := (RefFillWin1.CSTL_set_head ds).
Local Notation CSTL_set_prev := (RefFillWin1.CSTL_set_prev ds).
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P20 & P2 & P8 & P9 & P18 & P19 & P21 & P22).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold RefFillWin1.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].






Definition ILINV (s : deflate_state) (str : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str /\ ds_insert s = ds_strstart s - str /\ 0 <= ds_insert s
  /\ 0 <= ds_ins_h s < 2 ^ 32 /\ 0 <= ds_lookahead s
  /\ ds_strstart s + ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

Definition il_next (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
  set_insert s3 (ds_insert s3 - 1).

End Walk.
End RefFillWin3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable S : Z.
Variable sp : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.

Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation CSTL := (RefFillWin1.CSTL ds).
Local Notation LF := (RefFillWin1.LF S sp p ds).
Local Notation moreof := (RefFillWin1.moreof ds).
Local Notation CSTL_match_start := (RefFillWin1.CSTL_match_start ds).
Local Notation CSTL_strstart := (RefFillWin1.CSTL_strstart ds).
Local Notation CSTL_lookahead := (RefFillWin1.CSTL_lookahead ds).
Local Notation CSTL_block_start := (RefFillWin1.CSTL_block_start ds).
Local Notation CSTL_ins_h := (RefFillWin1.CSTL_ins_h ds).
Local Notation CSTL_insert := (RefFillWin1.CSTL_insert ds).
Local Notation CSTL_high_water := (RefFillWin1.CSTL_high_water ds).
Local Notation CSTL_set_window := (RefFillWin1.CSTL_set_window ds).
Local Notation CSTL_set_head := (RefFillWin1.CSTL_set_head ds).
Local Notation CSTL_set_prev := (RefFillWin1.CSTL_set_prev ds).
Local Notation ILINV := (RefFillWin3.ILINV ds).
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P20 & P2 & P8 & P9 & P18 & P19 & P21 & P22).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold RefFillWin1.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].





Lemma fill_window_high_wf : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefFillWin4 ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g001TS11g0030S12p,2dsO1g004NS13p,2dsO1f0O3g005oQ12p,2dsO1Q13p,2dsO1f1f0O4g007JS14g007eS15g008AS16g008_S17Q17Q17Q17Q17Q17Q17Q17Q17g009DS18O1O1S19O1S1:O1O1S1;O1S1<O1O1S1=O1S1>O1S1?Q12p,2dsO1O2S1@Q15Q12p,2dsO1Q16Q17Q17Q17Q17Q17Q17Q1>O1O1O1O1O1O1S1AO1S1BO2O2S1Cg009iQ12p,2dsO1Q13p,2dsO1f2f1O4Q15g00;CS1Dg00;`S1Ef2O1g00=@S1Ff2O1O2g00>aS1GQ16Q17Q18O1O1S1HQ12p,2dsO1O2S1IO2g00?>Q12p,2dsO1Q13p,2dsO1f3f2O4Q15g00@ZS1JQ1Ff3O1O2g00A8Q12p,2dsO1Q13p,2dsO1f4f3O4g00BSS1Kg00BmS1Lg00CKS1Mf4O1Q1IO3g00DnQ12p,2dsO1Q13p,2dsO1f5f4O4Q14Q15Q1Jg00FIS1Nf5O1O2Q15Q1Nf5O1Q1Ef5O1O2O2g00GgQ12p,2dsO1Q13p,2dsO1f6f5O4Q14Q15Q1Jg00IAS1Of6O1O2g00JcS1PQ1Of6O1g00K?S1QQ1HQ16Q1<O1S1RO2S1SO2O2g00K\S1TQ1LQ1IQ1LQ11Q12p,2dsO1Q13p,2dsO1g00L:S1UQ10g00LZS1VQ1Of8O1f0O2Q1UQ10Q1VQ1Of8O1Q1DQ1Ef8O1Q1Ff8O1O2S1WO2g00M7S1Xg00NZS1Yf8g00P9S1ZQ1Lg00QPS1[f8O1Q1Wg00RnS1\Q1UQ1LQ1VQ16Q17g00TCS1]Q1<O1O1O1S1^g00ThS1_f0Q1WO2S1`O2Q1^Q1`n0100000020000S1aO1Q1JO5O2Q1DQ1WQ1aO2O2Q1UQ10Q1VQ1Of8O1Q1DQ1WQ1^O2S1bO2Q1XQ1Yf8Q1ZQ1LQ1[f8O1Q1Of8O1Q1\Q1UQ1LQ1VQ1_f0Q1Of8O1O2S1cQ1_Q1bQ1Of8O1O2S1dO2Q1cQ1dn0100000020000S1eO1Q1JO5O2S1fQ1DQ1OQ1fO1Q1eO2O2f8n0100000020100n0100000020101f8n0100000020100O3i201zpB0120f6Q11Q12p,2dsO1Q13p,2dsO1f7O3g00UES1gQ1Of8O1Q1IO2g00UgS1hQ1PQ1Of8O1Q1IO2Q15Q1IQ1Of8O1O2Q1VQ1Of8O1Q1IO2O3Q1VQ1Of9O1Q1IO2Q1UQ1hQ1PQ1Of:O1Q1IO2Q15Q1IQ1Of:O1O2Q11Q12p,2dsO1Q13p,2dsO1Q1UQ10f1Q1UQ10Q1VQ1Of<O1Q1DQ1Ef<O1Q1Ff<O1O2S1iO2S1jQ1XQ1Yf<Q1ZQ1LQ1[f<O1Q1iQ1\Q1UQ1LQ1VQ1^Q1_Q1IQ1iO2S1kO2Q1^Q1kn0100000020000S1lO1Q1JO5O2Q1DQ1iQ1lO2O2Q1UQ10Q1VQ1Of<O1Q1DQ1iQ1^O2S1mO2Q1XQ1Yf<Q1ZQ1LQ1[f<O1Q1Of<O1Q1\Q1UQ1LQ1VQ1_Q1IQ1Of<O1O2S1nQ1_Q1mQ1Of<O1O2S1oO2Q1nQ1on0100000020000S1pO1Q1JO5O2S1qQ1DQ1OQ1qO1Q1pO2O2f<n0100000020100n0100000020101S1rf<n0100000020100O3f1Q1PQ1Of;O1Q1IO2Q1gQ1Of<O1Q1iO2Q1hQ1PQ1Of<O1Q1iO2Q15Q1iQ1Of<O1O2Q1jO3Q1VQ1Of=O1Q1DQ1Ef=O1Q1Ff=O1O2O2Q1UQ1hQ1PQ1Of>O1Q1DQ1Ef>O1Q1Ff>O1O2S1sO2Q15Q1sQ1Of>O1O2Q11Q12p,2dsO1Q13p,2dsO1Q1UQ10f1Q1XQ1Yf@Q1ZQ1LQ1[f@O1Q1DQ1Ef@O1Q1Ff@O1O2S1tQ1\Q1UQ1LQ1VQ1^Q1_Q1IQ1tO2S1uO2Q1^Q1un0100000020000S1vO1Q1JO5O2Q1DQ1tQ1vO2O2Q1UQ10Q1VQ1Of@O1Q1DQ1tQ1^O2S1wO2S1xQ1XQ1Yf@Q1ZQ1LQ1[f@O1Q1Of@O1Q1\Q1UQ1LQ1VQ1_Q1IQ1Of@O1O2S1yQ1_Q1wQ1Of@O1O2S1zO2Q1yQ1zn0100000020000S1{O1Q1JO5O2S1|Q1DQ1OQ1|O1Q1{O2O2f@n0100000020100n0100000020101O3f1Q1PQ1Of?O1Q1DQ1Ef?O1Q1Ff?O1O2S1}O2Q11Q12p,2dsO1Q13p,2dsO1f@Q11Q12p,2dsO1Q13p,2dsO1Q1XQ1YfAQ1ZQ1LQ1[fAO1Q1DQ1EfAO1Q1FfAO1O2S1~Q1\Q1UQ1LQ1VQ1^Q1_Q1IQ1~O2S20O2Q1^Q20n0100000020000S21O1Q1JO5O2Q1DQ1~Q21O2O2O3f?Q1KQ1LQ12f\O1Q12p,2dsO1O3Q1CQ1KQ1Lg00VKS22Q1LQ1[f^O1O2Q1IO3Q1KQ1LQ1Mf_O1Q1IO3Q1KQ1LQ22Q1Lg00WaS23f`O1O2Q12p,2dsO1O3Q1KQ1Lg00Y=S24faO1Q1_Q12p,2dsO1Q16Q18O1O2S25O3Q1KQ1LQ13fbO1Q13p,2dsO1O3Q14Q15Q16Q18O1Q13p,2dsO1O2Q15Q13p,2dsO1Q16Q17Q1AO1O1S26O2O2S27Q1KQ1LQ22Q1Lg00Z[S28fdO1O2Q13p,2dsO1O3Q1KQ1Lg00\7S29feO1Q1_Q13p,2dsO1Q16Q18O1O2S2:O3Q14Q15Q1Jg00]XS2;ffO1O2Q1PQ2;ffO1Q16Q1;O1S2<O2O2Q14Q15Q1JQ1NfgO1O2Q15Q1NfgO1Q1EfgO1O2O2Q15Q1JQ1FfhO1O2Q15Q1DQ1EfiO1Q1FfiO1O2Q1IO2Q14Q15Q1Jg00_:S2=fjO1O2Q1PQ2=fjO1Q1QQ1HQ2<O2S2>O2O2Q14Q15Q1Jg00`]S2?fkO1O2Q1PQ2?fkO1Q2>O2O2Q14Q15Q1JQ1OflO1O2Q1PQ1OflO1Q1SO2O2Q15Q1Jg00b:S2@g00cYS2AfmO1O1O2Q14Q15Q1Jg00e5S2BQ2AfnO1O1S2CO2Q1PQ2CQ2>O2O2Q15Q1DQ2@Q2AfoO1O1Q2BQ2AfoO1O1O2Q22Q1Lg00fUS2DQ2AfoO1O1O2O2Q14Q15Q1Jg00h2S2EQ2AfpO1O1S2FO2Q1PQ2FQ1SO2O2Q14Q15Q1Jg00iRS2GfqO1O2Q15Q2GfqO1Q1HO2O2Q1KQ1LQ2GfrO1Q16Q18O1O3Q14Q15Q1Jg00jnS2HQ2AfsO1O1S2IO2Q1PQ2IQ1SO2O2pB1000Q1KQ1LQ2GfsO1Q1HO3Q14Q15Q1JQ2HQ2AftO1O1S2JO2Q1PQ2JQ1SO2O2pB1000Q1LQ14Q15Q1Jf0O2S2KQ1Pf0Q1IO2O2S2LQ14Q15Q1Jg00lKS2MQ1LQ1[fvO1f1O3S2NO2Q1PQ2NQ16Q1=O1S2OO2O2pB1000i211ipB1121Q1LQ14Q2KQ1Pf0Q12p,2dsO1O2O2S2PQ14Q15Q1JQ2MQ1LQ23fwO1f1O3S2QO2Q1PQ2QQ26O2O2pB1000pB1121Q1LQ14Q2KQ1Pf0Q13p,2dsO1O2O2S2RQ14Q15Q1JQ2MQ1LQ28fxO1f1O3S2SO2Q1PQ2SQ26O2O2pB1000pB1121Q1LQ14Q2KQ1Pf0Q22Q1LQ2DQ2AfxO1O1O2O2O2Q14Q15Q1JQ2MQ1LQ2DQ2AfyO1O1f1O3S2TO2Q1PQ2TQ2OO2O2pB1000pB1121g00maS2UQ12p,2dsO1Q13p,2dsO1Q1XQ1YfxQ1ZQ1LQ1[fxO1Q1DQ1EfxO1Q1FfxO1O2S2VQ1\Q1UQ1LQ1VQ1^Q1_Q1IQ2VO2S2WO2S2XQ1^Q2Wn0100000020000S2YO1S2ZQ1JO5S2[O2Q1DQ2VQ2YO2O2S2\fKQ1KQ1LQ12Q2\O1Q12p,2dsO1O3efvQ1CeQ1TQ1LQ22Q1LQ1[fxO1O2Q1LQ1KQ1Lf0Q1IO3pB0120S2]fIQ22Q1LQ2[O2g00o=S2^Q1LQ1[fxO1Q2VQ2ZQ1JO5O6Q1KQ1LQ22Q1LQ1[Q2\O1O2Q1IO3efsQ1KQ1LQ1MQ2\O1Q1IO3efGQ1KQ1LQ22Q1LQ23Q2\O1O2Q12p,2dsO1O3efFQ1KQ1LQ24Q2\O1Q25O3efEQ1KQ1LQ13Q2\O1Q13p,2dsO1O3efDQ27eS2_fCQ1KQ1LQ22Q1LQ28Q2\O1O2Q13p,2dsO1O3efBQ1KQ1LQ29Q2\O1Q2:O3efAQ14Q15Q1JQ2;Q2\O1S2`O2Q1PQ2`Q2<O2O2efrQ14Q15Q1JQ1NQ2\O1S2aO2Q15Q2aQ1EQ2\O1S2bO2O2eftQ15Q1JQ1FQ2\O1S2cO2efuQ15Q1DQ2bQ2cO2Q1IO2ef=Q14Q15Q1JQ2=Q2\O1S2dO2Q1PQ2dQ2>O2O2ef<Q14Q15Q1JQ2?Q2\O1S2eO2Q1PQ2eQ2>O2O2eQ1gQ1^Q2WO2Q1hQ1PQ1^Q2WO2Q15Q2WQ1^O2Q2XO3Q1VQ1^Q1_Q1IQ1DQ1EfyO1Q1FfyO1O2S2fO2S2gO2S2hQ1UQ1hQ1PQ1^Q1_Q1IQ1DQ1EfzO1Q1FfzO1O2S2iO2S2jO2Q15Q2jQ1^O2Q14Q15Q1JQ1DQ1DQ1Ef|O1Q1Ff|O1O2S2kQ1UQ1Lf1Q1^Q1_Q1IQ2kO2n0100000020000O2S2lO2Q1PQ2lQ1SO2O2f1Q1PQ1^Q1_Q1IQ1DQ1Ef{O1Q1Ff{O1O2O2S2mO2g010XS2nQ1HQ2<O2S2oQ1PQ1JQ1HO2S2pQ15Q1JQ2<O2Q1PQ1JQ2>O2pB1000pB1000S2qQ15Q1JQ1HO2S2rg011@S2sg011\S2tQ1HQ2<f1O3pB0000i222HapB0122S2uQ2rQ2sQ15Q1JQ2>O2pB1000pB1122S2vQ2nQ1HQ1RO2S2wQ2pQ15Q1JQ1RO2Q1PQ1JQ1SO2pB1000pB1000S2xQ2rQ2sQ2tQ1HQ1Rf1O3pB0000pB0122S2yQ2rQ2sQ15Q1JQ1SO2pB1000pB1122S2zQ14Q15Q1JQ1Op+01AO1O2S2{Q1PQ1Op+01AO1Q1SO2S2|Q14Q15Q1JQ1DQ1DQ1Ep+01BO1Q1Fp+01BO1O2S2}Q1^O2S2~O2Q1PQ2~Q1SO2O2fyQ15Q1JQ1Op+01CO1O2S30Q1PQ1Op+01DO1Q1SO2S31Q14Q15Q1JQ2EQ2Ap+01EO1O1S32O2S33Q1PQ32Q1SO2S34Q14Q15Q1JQ1DQ1DQ1Ep+01FO1Q1Fp+01FO1O2S35Q1^O2S36O2Q1PQ36Q1SO2O2fCQ15Q1JQ2EQ2Ap+01GO1O1O2S37Q1PQ2EQ2Ap+01HO1O1S38Q1SO2S39Q14Q15Q1JQ2BQ2Ap+01IO1O1S3:O2S3;Q1PQ3:Q2>O2S3<Q14Q15Q1JQ1DQ1DQ1Ep+01JO1Q1Fp+01JO1O2S3=Q1^O2S3>O2Q1PQ3>Q1SO2O2fIQ15Q1JQ2BQ2Ap+01KO1O1O2S3?Q1PQ2BQ2Ap+01LO1O1S3@Q2>O2S3AQ14Q15Q1JQ1Op+01MO1O2S3BQ1PQ1Op+01MO1Q1SO2S3CQ14Q15Q1JQ1DQ1DQ1Ep+01NO1Q1Fp+01NO1O2S3DQ1^O2S3EO2Q1PQ3EQ1SO2O2fOQ15Q1JQ1Op+01OO1O2S3FQ1PQ1Op+01PO1Q1SO2S3GQ14Q15Q1JQ2?p+01QO1O2S3HQ1PQ2?p+01QO1Q2>O2S3IQ14Q15Q1JQ1DQ1DQ1Ep+01RO1Q1Fp+01RO1O2S3JQ1^O2S3KO2Q1PQ3KQ1SO2O2fTQ15Q1JQ2?p+01SO1O2S3LQ1PQ2?p+01TO1Q2>O2S3MQ14Q15Q1JQ2=p+01UO1O2S3NQ1PQ2=p+01UO1Q2>O2S3OQ14Q15Q1JQ1DQ1DQ1Ep+01VO1Q1Fp+01VO1O2S3PQ1^O2S3QO2Q1PQ3QQ1SO2O2fYQ15Q1JQ2=p+01WO1O2S3RQ1PQ2=p+01XO1Q2>O2S3SQ14Q15Q1JQ2;p+01YO1O2S3TQ1PQ2;p+01YO1Q2<O2S3UQ14Q15Q1JQ1DQ1DQ1Ep+01ZO1Q1Fp+01ZO1O2S3VQ1^O2S3WO2Q1PQ3WQ1SO2O2faQ15Q1JQ2;p+01[O1O2S3XQ1PQ2;p+01\O1Q2<O2S3Yp-0p-0Q1LQ1LQ1LQ1LQ1Lg012@S3Zg012`S3[g013LS3\g0148S3]Q1Lg014aS3^Q1Lg015JS3_Q3_Q3_Q3_Q3_g015iS3`O1O1S3aO1S3bO1S3cO1S3dO2S3eQ3]Q1Lg016HQ1Lg0171Q1LQ1HO2Q3^Q1LQ3aO2O3Q3^Q1LQ3`O2S3fO3S3gO3g017ZS3hO2Q3ZQ3[Q3\Q3]Q1LQ3^Q1LQ3cO2S3iQ3]Q1LQ3^Q1LQ3bO2Q3fO3O3S3jQ3hO2g018FS3kQ3[O1O3O3g018fS3lQ3[O1g019FS3mQ1LQ3mQ1Lg019dS3nQ1Lf3O2S3of2Q3mQ1Lg01:BS3pQ1LO1f5Q3mQ1LQ3nQ1Lf5O2S3qf5Q3pQ1LO1O4O4O4f1Q3mQ1LQ3mQ1LQ3mQ1LQ3nQ1Lf4O2S3rf5Q3pQ1LO1O4f5Q3pQ1LO1O4f5Q3pQ1LO1O4O4g01:`S3sQ1LO1g01;>S3tg01;bS3uQ1LO1g01<MS3vg01<lS3wQ3wg01=LS3xg01=lS3yQ3uQ1LO1Q3vQ3wQ3wQ3xg01>PS3zQ1Lg01?;S3{Q1LQ1^O2S3|g01?^S3}g01@ES3~Q1Lg01@hS40Q1LQ3{Q1LQ1HO2S41g01AKS42Q1LQ19O2S43O3g01AnS44Q1LQ42Q1LQ18O2S45Q42Q1LQ17Q18O1O2S46O3S47O3O4g01BQS48O7g01C1S49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ42Q1LQ1]Q1:O1O2S4:Q3}Q47O4Q48O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ3{Q1LQ1JO2S4;g01CSS4<Q4:O4Q48O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xg01D:S4=Q3uQ1LO1Q3vQ3wQ3wQ3xg01D^S4>Q3uQ1LO1Q3vQ3wQ3wQ3xf7O6Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ43Q4<Q3{Q1LQ1BO2S4?O4Q48O7O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ4>Q3uQ1LO1Q3vQ3wQ3wQ3xf8O6S4@Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ42Q1LQ17Q1]Q1]Q17Q18O1O1S4AO1O1O2Q4<Q41O4Q48O7S4BO7Q49Q3wO1Q4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q44Q1LQ47Q3|O3S4CO4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4CQ3}g01EBQ1LQ41g01EeQ1<O1O3S4DO4Q48O7O7O8O8O8O8O8g01FCQ3uQ1LO1Q3xO2S4Eg01Fef0f2g01GWQ1Ug01H1S4FO2Q1KQ1Ug01HQf0f2O2Q4FO3dg01I=Q1LQ1Jf1O3O4S4Gi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128i294__x4pB0129i2:4__x5pB012:i2;4__p1pB012;i2<4__p2pB012<p-0p-0Q1LQ1LQ1LQ1LQ1LQ1PQ1^Q1_Q1GQ1Hf2O2Q1Df0f1O2O2O2Q1Pf4Q1Df1f2O2S4HO2Q15Q1Jf5O2S4IQ14f8Q15f5Q1BO2O2Q14f:Q15f8Q1HO2O2Q14Q15Q1JQ1DQ1Df5f6O2Q1^O2S4JO2Q1PQ4JQ1SO2O2pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112:pB112;pB112<f0Q15Q1JQ2Gp+01^O1O2S4KQ1@Q2Gp+01^O1Q1Op+01^O1Q12p,2dsO1Q1Fp+01^O1Q1Ep+01^O1fQp+01NfJp+01\f[O<i2=7__arithpB212=i2>3H15pB012>i2?3H14pB012?f1f0O2n2001000010121000000i2@3H13pB012@i2A3H12pB012Af1f0O2n2001000010121000000i2B3H11pB012Bi2C3H10pB012Cf1f0O2n2001000010121000000i2D2H9pB012Di2E2H8pB012Ef1f0O2n2001000010121000000i2F2H7pB012Fi2G2H6pB012Gf1f0O2n2001000010121000000i2H2H5pB012Hi2I2H4pB012If1f0O2n2001000010121000000i2J2H3pB012Ji2K2H2pB012Kf1f0O2n2001000010121000000i2L6__sat3pB212Li2M6__sat4pB212Mi2N6__sat5pB212Ni2O6__sat6pB212Oi2P2H1pB012Pf0O1Q15Q2mQ1^O2Q2oQ2qQ2uQ2vQ2wQ2xQ2yQ2zQ14Q2{Q2|Q14Q15Q1JQ1DQ2}Q1_Q1IQ2}O2O2S4LO2Q1PQ4LQ1SO2O2fyQ30Q31Q14Q33Q34Q14Q15Q1JQ1DQ35Q1_Q1IQ35O2O2S4MO2Q1PQ4MQ1SO2O2fCQ37Q39Q14Q3;Q3<Q14Q15Q1JQ1DQ3=Q1_Q1IQ3=O2O2S4NO2Q1PQ4NQ1SO2O2fIQ3?Q3AQ14Q3BQ3CQ14Q15Q1JQ1DQ3DQ1_Q1IQ3DO2O2S4OO2Q1PQ4OQ1SO2O2fOQ3FQ3GQ14Q3HQ3IQ14Q15Q1JQ1DQ3JQ1_Q1IQ3JO2O2S4PO2Q1PQ4PQ1SO2O2fTQ3LQ3MQ14Q3NQ3OQ14Q15Q1JQ1DQ3PQ1_Q1IQ3PO2O2S4QO2Q1PQ4QQ1SO2O2fYQ3RQ3SQ14Q3TQ3UQ14Q15Q1JQ1DQ3VQ1_Q1IQ3VO2O2S4RO2Q1PQ4RQ1SO2O2faQ3XQ3Yp-0Q1LQ1LQ1LQ1LQ3ZQ3[g01I\Q3fQ3\Q3]Q1LQ3fQ3iO3Q3hO2O2Q3ZQ3[Q3\Q3gQ3hO2Q3kQ3[O1O3O3S4SQ3lQ3[O1Q3mQ1LQ3mQ1LQ3pQ1LO1f2Q3mQ1LQ3pQ1LO1f4Q3mQ1LQ3rf4Q3pQ1LO1O4O4O4f1Q3oO4Q3sQ1LO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ3{Q1LQ1?O2S4TQ4<Q42Q1LQ1]Q18O1O2S4UO4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4UQ4<Q4?O4Q48O7O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ4>Q3uQ1LO1Q3vQ3wQ3wQ3xf6O6Q4BO7Q49Q3wO1Q4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q44Q1LQ47Q3~Q1LQ40Q1LQ41Q4UO3Q47O3O3S4VO4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4VQ3}Q4DO4Q48O7O7O8O8Q4EQ4GpB2123pB2124pB2125pB0126pB0127pB0128pB0129pB012;p-0Q1LQ1LQ1LQ1LQ14Q15Q1?f2O2Q15f2Q1BO2O2Q14f5Q15f4Q1HO2O2Q14Q15Q1JQ1DQ1Df2f3O2S4WQ1_Q1GQ1Hf4O2Q4WO2O2S4XO2Q1PQ4XQ1SO2O2pB1000pB1000pB1126pB1127pB1128pB1129pB112;f0Q4KQ2Gp+01^O1Q12p,2dsO1Q1Fp+01^O1Q1Ep+01^O1p+01\f[O7pB212=pB012>pB012?f1f0O2n2001000010121000000pB012@pB012Af1f0O2n2001000010121000000pB012BpB012Cf1f0O2n2001000010121000000pB012DpB012Ef1f0O2n2001000010121000000pB012FpB012Gf1f0O2n2001000010121000000pB012HpB012If1f0O2n2001000010121000000pB012JpB012Kf1f0O2n2001000010121000000pB212LpB212MpB212NpB212OpB012Pf0O1i2Q1bn200212Q00001021100011000i2R2b0pB212RpB212QQ14Q15Q1JQ1OQ2\O1S4YO2Q1PQ4YQ1SO2O2ef:Q15Q1JQ2@Q2AQ2\O1S4ZO1S4[O2ef9Q14Q15Q1JQ2BQ4ZO1S4\O2Q1PQ4\Q2>O2O2ef8Q15Q1DQ4[Q4\O2Q22Q1LQ2DQ4ZO1O2O2ef7Q14Q15Q1JQ2EQ4ZO1S4]O2Q1PQ4]Q1SO2O2ef6Q14Q15Q1JQ2GQ2\O1S4^O2Q15Q4^Q1HO2O2ef5Q1KQ1LQ4^Q16Q18O1O3Q14Q15Q1JQ2HQ2AQ1XQ1YfyQ1ZQ1LQ1[fyO1Q2fQ1\Q1UQ1LQ2hQ1^Q2gn0100000020000S4_O1Q1JO5O2Q1DQ2fQ4_O2O2O1S4`O1S4aO2Q1PQ4aQ1SO2O2S4bpB1000ef4Q1KQ1LQ4^Q1HO3Q4bpB1000eQ1LQ2LQ1TQ1LQ1UQ1Lg01JHS4cQ4cg01JfS4dQ2if1O2Q1Vf1Q1DQ2ig01KCS4eQ1JQ1\Q1UQ1LQ1VQ1^Q2jO2Q1^Q2jn0100000020000S4fO1S4gO2O2O2O2g01K`S4hQ1LQ1[fzO1f1O3O2S4iQ1JQ2MQ1LQ1[fzO1f1O3S4jn0100000020000Q1LQ14Q2KQ1Pf0Q2OO2O2pB0120S4kQ4iQ1UQ1UQ14Q15Q1JQ1UQ1Lf0Q1JQ2MQ1LQ1[f|O1f3O3n0100000020000S4lO2Q1PQ4lQ2OO2O2f0Q2oQ2qQ2uQ2vQ2wQ2xQ2yQ2zQ14Q15Q1Jf6O2S4mQ1Pf6Q1IO2S4nQ14Q15Q1JQ1JO2Q1PQ1JQ2OO2O2S4of5Q15Q1Jf8O2S4pQ1Pf9Q1IO2S4qQ14Q15Q1JQ1Op+01DO1O2Q31Q4of|Q15Q1JQ1Op+01FO1O2Q1PQ1Op+01GO1Q1SO2Q14Q15Q1JQ38O2Q39Q4ofFQ15Q1JQ2EQ2Ap+01JO1O1O2Q1PQ2EQ2Ap+01KO1O1S4rQ1SO2Q14Q15Q1JQ3@O2Q3AQ4ofLQ15Q1JQ2BQ2Ap+01NO1O1O2Q1PQ2BQ2Ap+01OO1O1S4sQ2>O2Q14Q15Q1JQ1Op+01PO1O2Q3GQ4ofRQ15Q1JQ1Op+01RO1O2Q1PQ1Op+01SO1Q1SO2Q14Q15Q1JQ2?p+01TO1O2Q3MQ4ofWQ15Q1JQ2?p+01VO1O2Q1PQ2?p+01WO1Q2>O2Q14Q15Q1JQ2=p+01XO1O2Q3SQ4of\Q15Q1JQ2=p+01ZO1O2Q1PQ2=p+01[O1Q2>O2Q14Q15Q1JQ2;p+01\O1O2Q3YQ4ofdQ15Q1JQ2;p+01^O1O2Q1PQ2;p+01_O1Q2<O2Q3kQ3[O1Q3lQ3[O1Q3pQ1LO1Q3sQ1LO1Q4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q4;O4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q3}Q3{Q1LQ2OO2O4Q48O7O7Q4EQ4GpB2123pB2124pB2125Q4of0pB212=S4ti2S3H16pB012SpB012>f1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB012KpB012Pf1f0O2n2001000000121000000pB212LpB212MpB212NpB212Of6f2f1O2S4un0112Q00020100pB212QQ2MQ1LQ1ZQ1LQ1[fzO1Q2iQ4gQ1JO5S4vf1O3g01M6S4wQ1LQ1[fzO1Q2iQ4gQ1Jf1O6O6i2T2HipB012TpB0121Q1LQ2LQ14Q15Q1JQ2MQ1LQ1[Q1XQ1YfzQ4vO2Q1DQ2iQ4fO2O2S4xO1f1O3S4yO2Q1PQ4yQ2OO2O2pB1000pB1121ef2Q1LQ2PQ14Q15Q1JQ2MQ1LQ23Q4xO1f1O3S4zO2Q1PQ4zQ26O2O2pB1000pB1121ef1Q1LQ2RQ14Q15Q1JQ2MQ1LQ28Q4xO1f1O3S4{O2Q1PQ4{Q26O2O2pB1000pB1121ef0Q1LQ14Q2KQ1Pf0Q22Q1LQ2DQ4`O1O2O2O2Q14Q15Q1JQ2MQ1LQ2DQ2AQ4xO1O1f1O3S4|O2Q1PQ4|Q2OO2O2pB1000pB1121eOOi2U5wf_ibpB012Ui2V5wf_hbpB012Vi2W5wf_pbpB012Wi2X5wf_wbpB012Xi2Y6wf_ad2pB012Yi2Z6wf_ad1pB012Zi2[7wf_wrappB012[i2\5wf_tipB012\i2]8wf_inlenpB012]i2^5wf_aipB012^i2_5wf_nipB012_i2`5wf_hwpB012`i2a5wf_ihpB012ai2b5wf_mspB012bi2c5wf_slpB012ci2d7wf_lookpB012di2e6wf_inspB012ei2f9wf_hshiftpB012fi2g8wf_hmaskpB012gi2h5wf_hlpB012hi2i6wf_hsrpB012ii2j5wf_hspB012ji2k8wf_wmaskpB012ki2l5wf_plpB012li2m6wf_wszpB012mi2n5wf_wlpB012ni2o6wf_wsrpB012oi2p5wf_wspB012pfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12Ui2q2H0pB012qf0O1Q15Q1}Q1Of?O1O2Q1gQ1Of@O1Q1wO2Q1hQ1PQ1Of@O1Q1wO2Q15Q1wQ1Of@O1O2Q1xO3Q1VQ1OfAO1Q1DQ1~Q1^O2O2Q1UQ1hQ1PQ1OfBO1Q1DQ1DQ1EfBO1Q1FfBO1O2Q1^O2S4}O2Q15Q4}Q1OfBO1O2Q11Q12p,2dsO1Q13p,2dsO1Q1UQ10f1Q1XQ1YfDQ1ZQ1LQ1[fDO1Q1OfDO1Q1\Q1UQ1LQ1VQ1_Q1IQ1OfDO1O2S4~Q1_Q1DQ1DQ1EfDO1Q1FfDO1O2Q1^O2Q1OfDO1O2S50O2Q4~Q50n0100000020000S51O1Q1JO5O2S52Q1DQ1OQ52O1Q51O2O2fDn0100000020100O3f1Q1PQ1OfCO1Q1DQ1DQ1EfCO1Q1FfCO1O2Q1^O2S53O2Q11Q12p,2dsO1Q13p,2dsO1fDQ11Q12p,2dsO1Q13p,2dsO1Q1XQ1YfEQ1ZQ1LQ1[fEO1Q1OfEO1Q1\Q1UQ1LQ1VQ1_Q1IQ1OfEO1O2S54Q1_Q1DQ1DQ1EfEO1Q1FfEO1O2Q1^O2Q1OfEO1O2S55O2Q54Q55n0100000020000S56O1Q1JO5O2S57Q1DQ1OQ57O1Q56O2O2O3fCQ1KQ1LQ12f`O1Q12p,2dsO1O3Q1CQ1KQ1LQ22Q1LQ1[fbO1O2Q1IO3Q1KQ1LQ1MfcO1Q1IO3Q1KQ1LQ22Q1LQ23fdO1O2Q12p,2dsO1O3Q1KQ1LQ24feO1Q25O3Q1KQ1LQ13ffO1Q13p,2dsO1O3Q27Q1KQ1LQ22Q1LQ28fhO1O2Q13p,2dsO1O3Q1KQ1LQ29fiO1Q2:O3Q14Q15Q1JQ2;fjO1O2Q1PQ2;fjO1Q2<O2O2Q14Q15Q1JQ1NfkO1O2Q15Q1NfkO1Q1EfkO1O2O2Q15Q1JQ1FflO1O2Q15Q1DQ1EfmO1Q1FfmO1O2Q1IO2Q14Q15Q1JQ2=fnO1O2Q1PQ2=fnO1Q2>O2O2Q14Q15Q1JQ2?foO1O2Q1PQ2?foO1Q2>O2O2Q14Q15Q1JQ1OfpO1O2Q1PQ1OfpO1Q1SO2O2Q15Q1JQ2@Q2AfqO1O1O2Q14Q15Q1JQ2BQ2AfrO1O1S58O2Q1PQ58Q2>O2O2Q15Q1DQ2@Q2AfsO1O1Q2BQ2AfsO1O1O2Q22Q1LQ2DQ2AfsO1O1O2O2Q14Q15Q1JQ2EQ2AftO1O1S59O2Q1PQ59Q1SO2O2Q14Q15Q1JQ2GfuO1O2Q15Q2GfuO1Q1HO2O2Q1KQ1LQ2GfvO1Q16Q18O1O3Q14Q15Q1JQ2HQ2AfwO1O1S5:O2Q1PQ5:Q1SO2O2pB1000Q1KQ1LQ2GfwO1Q1HO3Q14Q15Q1JQ2HQ2AfxO1O1S5;O2Q1PQ5;Q1SO2O2pB1000Q1LQ2LQ14Q15Q1JQ4jO2Q1PQ4jQ2OO2O2pB1000pB1121Q1LQ2PQ14Q15Q1JQ2MQ1LQ23f{O1f1O3S5<O2Q1PQ5<Q26O2O2pB1000pB1121Q1LQ2RQ14Q15Q1JQ2MQ1LQ28f|O1f1O3S5=O2Q1PQ5=Q26O2O2pB1000pB1121Q1LQ14Q2KQ1Pf0Q22Q1LQ2DQ2Af|O1O1O2O2O2Q14Q15Q1JQ2MQ1LQ2DQ2Af}O1O1f1O3S5>O2Q1PQ5>Q2OO2O2pB1000pB1121Q2UQ12p,2dsO1Q13p,2dsO1Q1XQ1Yf|Q1ZQ1LQ1[f|O1Q1Of|O1Q1\Q1UQ1LQ1VQ1_Q1IQ1Of|O1O2S5?Q1_Q1DQ2kQ1^O2Q1Of|O1O2S5@O2S5AQ5?Q5@n0100000020000S5BO1S5CQ1JO5S5DO2S5EQ1DQ1OQ5EO1Q5BO2O2S5FfKQ1KQ1LQ12Q5FO1Q12p,2dsO1O3efzQ1CeQ1TQ1LQ22Q1LQ1[f|O1O2Q2]fIQ22Q1LQ5DO2Q2^Q1LQ1[f|O1Q1Of|O1Q5CQ1JO5O6Q1KQ1LQ22Q1LQ1[Q5FO1O2Q1IO3efwQ1KQ1LQ1MQ5FO1Q1IO3efGQ1KQ1LQ22Q1LQ23Q5FO1O2Q12p,2dsO1O3efFQ1KQ1LQ24Q5FO1Q25O3efEQ1KQ1LQ13Q5FO1Q13p,2dsO1O3eQ2_fCQ1KQ1LQ22Q1LQ28Q5FO1O2Q13p,2dsO1O3efBQ1KQ1LQ29Q5FO1Q2:O3efAQ14Q15Q1JQ2;Q5FO1S5GO2Q1PQ5GQ2<O2O2efvQ14Q15Q1JQ1NQ5FO1S5HO2Q15Q5HQ1EQ5FO1S5IO2O2efxQ15Q1JQ1FQ5FO1S5JO2efyQ15Q1DQ5IQ5JO2Q1IO2ef=Q14Q15Q1JQ2=Q5FO1S5KO2Q1PQ5KQ2>O2O2ef<Q14Q15Q1JQ2?Q5FO1S5LO2Q1PQ5LQ2>O2O2eQ1gQ5?Q5@O2Q1hQ1PQ5?Q5@O2Q15Q5@Q5?O2Q5AO3Q1VQ1_Q1IQ1Of}O1O2S5MQ1_Q1DQ1DQ1Ef}O1Q1Ff}O1O2Q1^O2Q1Of}O1O2S5NO2S5OQ1UQ1hQ1PQ1_Q1IQ1Of~O1O2S5PQ1_Q1DQ1DQ1Ef~O1Q1Ff~O1O2Q1^O2Q1Of~O1O2S5QO2Q15Q5QQ5PO2Q14Q15Q1JQ1DQ1Op+01AO1Q1UQ1Lf1Q1_Q1IQ1Op+01AO1O2Q1_Q1DQ1DQ1Ep+01AO1Q1Fp+01AO1O2Q1^O2Q1Op+01AO1O2n0100000020000O2S5RO2Q1PQ5RQ1SO2O2f1Q1PQ1_Q1IQ1Op+01@O1O2S5SQ1_Q1DQ1DQ1Ep+01@O1Q1Fp+01@O1O2Q1^O2Q1Op+01@O1O2S5TO2Q2oQ2qQ2uQ2vQ2wQ2xQ2yQ2zQ14Q15Q1JQ1Op+01EO1O2S5UQ1PQ1Op+01EO1Q1SO2S5VQ14Q15Q1JQ1DQ1Op+01FO1Q1_Q1IQ1Op+01FO1O2O2S5WO2Q1PQ5WQ1SO2O2f}Q15Q1JQ1Op+01GO1O2S5XQ1PQ1Op+01HO1Q1SO2S5YQ14Q15Q1JQ2EQ2Ap+01IO1O1S5ZO2S5[Q1PQ5ZQ1SO2S5\Q14Q15Q1JQ1DQ1Op+01JO1Q1_Q1IQ1Op+01JO1O2O2S5]O2Q1PQ5]Q1SO2O2fCQ15Q1JQ4rO2S5^Q1PQ2EQ2Ap+01LO1O1S5_Q1SO2S5`Q14Q15Q1JQ2BQ2Ap+01MO1O1S5aO2S5bQ1PQ5aQ2>O2S5cQ14Q15Q1JQ1DQ1Op+01NO1Q1_Q1IQ1Op+01NO1O2O2S5dO2Q1PQ5dQ1SO2O2fIQ15Q1JQ4sO2S5eQ1PQ2BQ2Ap+01PO1O1S5fQ2>O2S5gQ14Q15Q1JQ1Op+01QO1O2S5hQ1PQ1Op+01QO1Q1SO2S5iQ14Q15Q1JQ1DQ1Op+01RO1Q1_Q1IQ1Op+01RO1O2O2S5jO2Q1PQ5jQ1SO2O2fOQ15Q1JQ1Op+01SO1O2S5kQ1PQ1Op+01TO1Q1SO2S5lQ14Q15Q1JQ2?p+01UO1O2S5mQ1PQ2?p+01UO1Q2>O2S5nQ14Q15Q1JQ1DQ1Op+01VO1Q1_Q1IQ1Op+01VO1O2O2S5oO2Q1PQ5oQ1SO2O2fTQ15Q1JQ2?p+01WO1O2S5pQ1PQ2?p+01XO1Q2>O2S5qQ14Q15Q1JQ2=p+01YO1O2S5rQ1PQ2=p+01YO1Q2>O2S5sQ14Q15Q1JQ1DQ1Op+01ZO1Q1_Q1IQ1Op+01ZO1O2O2S5tO2Q1PQ5tQ1SO2O2fYQ15Q1JQ2=p+01[O1O2S5uQ1PQ2=p+01\O1Q2>O2S5vQ14Q15Q1JQ2;p+01]O1O2S5wQ1PQ2;p+01]O1Q2<O2S5xQ14Q15Q1JQ1DQ1Op+01^O1Q1_Q1IQ1Op+01^O1O2O2S5yO2Q1PQ5yQ1SO2O2faQ15Q1JQ2;p+01_O1O2S5zQ1PQ2;p+01`O1Q2<O2S5{p-0Q1LQ1LQ1LQ4SQ3lQ3[O1Q3mQ1LQ3mQ1LQ3pQ1LO1f2Q3mQ1LQ3pQ1LO1f3Q3mQ1LQ3of3Q3pQ1LO1O4O4O4f1Q3pQ1LO1O4Q3sQ1LO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4TQ4<Q46O4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ46Q4<Q4?O4Q48O7O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ4>Q3uQ1LO1Q3vQ3wQ3wQ3xf5O6Q4BO7Q49Q3wO1Q4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q44Q1LQ45Q3~Q1LQ40Q1LQ41Q46O3Q45O3O3S5|O4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ5|Q3}Q4DO4Q48O7O7O8O8Q4EQ4GpB2123pB2124pB2125pB0126pB0127pB0128pB012;p-0Q1LQ1LQ1LQ14Q15Q1?f1O2Q15f1Q1BO2O2Q14f4Q15f3Q1HO2O2Q14Q15Q1JQ1Df2Q1_Q1GQ1Hf3O2S5}f2O2O2S5~O2Q1PQ5~Q1SO2O2pB1000pB1000pB1126pB1127pB1128pB112;f0Q15Q1JQ2Gp+01bO1O2S60Q2Gp+01bO1Q12p,2dsO1Q1Op+01bO1p+01`f[O6pB212=pB012SpB012>f1f0O2n2001000010121000000pB012?pB012@f1f0O2n2001000010121000000pB012ApB012Bf1f0O2n2001000010121000000pB012CpB012Df1f0O2n2001000010121000000pB012EpB012Ff1f0O2n2001000010121000000pB012GpB012Hf1f0O2n2001000010121000000pB012IpB012Jf1f0O2n2001000010121000000pB212LpB212MpB212NpB212OpB012Kf0O1Q15Q5TQ5SO2Q2oQ2qQ2uQ2vQ2wQ2xQ2yQ2zQ14Q5UQ5VQ14Q15Q1JQ1DQ1Op+01FO1Q1_Q36Q1Op+01FO1O2O2S61O2Q1PQ61Q1SO2O2f}Q5XQ5YQ14Q5[Q5\Q14Q15Q1JQ1DQ1Op+01JO1Q1_Q3>Q1Op+01JO1O2O2S62O2Q1PQ62Q1SO2O2fCQ5^Q5`Q14Q5bQ5cQ14Q15Q1JQ1DQ1Op+01NO1Q1_Q3EQ1Op+01NO1O2O2S63O2Q1PQ63Q1SO2O2fIQ5eQ5gQ14Q5hQ5iQ14Q15Q1JQ1DQ1Op+01RO1Q1_Q3KQ1Op+01RO1O2O2S64O2Q1PQ64Q1SO2O2fOQ5kQ5lQ14Q5mQ5nQ14Q15Q1JQ1DQ1Op+01VO1Q1_Q3QQ1Op+01VO1O2O2S65O2Q1PQ65Q1SO2O2fTQ5pQ5qQ14Q5rQ5sQ14Q15Q1JQ1DQ1Op+01ZO1Q1_Q3WQ1Op+01ZO1O2O2S66O2Q1PQ66Q1SO2O2fYQ5uQ5vQ14Q5wQ5xQ14Q15Q1JQ1DQ1Op+01^O1Q1_Q1DQ1DQ1Ep+01^O1Q1Fp+01^O1O2Q1^O2Q1Op+01^O1O2O2S67O2Q1PQ67Q1SO2O2faQ5zQ5{p-0p-0Q1LQ1LQ1LQ1LQ1LQ1LQ3ZQ3[Q3\Q3]Q1LQ3^Q1LQ3_Q3dO1O2Q3gO3Q3hO2Q3ZQ3[Q3\Q3]Q1LQ3eQ3jO3Q3hO2Q3kQ3[O1O3O3Q3lQ3[O1Q3mQ1LQ3mQ1LQ3pQ1LO1f2Q3mQ1LQ3pQ1LO1f6Q3mQ1LQ3nQ1Lf6O2f6Q3pQ1LO1O4O4O4f1Q3mQ1LQ3rf3Q3mQ1LQ3pQ1LO1f6Q3qO4O4O4Q3sQ1LO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ3~Q1LQ44Q1LQ44Q1LQ46Q4UO3Q3|O3Q45O3S68Q4<Q3~Q1LQ40Q1LQ41Q42Q1LQ4AO2S69O3Q45O3O4Q48O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q42Q1LQ1]Q1]Q1]Q18O1O1O1O2S6:O4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ6:Q4<Q46O4Q48O7O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q4UO4Q48O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ4@Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ69Q4<Q4?O4Q48O7O7Q49Q3wO1Q3tQ3uQ1LO1Q3vQ3wQ3wQ3xQ4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ4>Q3uQ1LO1Q3vQ3wQ3wQ3xf9O6Q4BO7Q49Q3wO1Q4=Q3uQ1LO1Q3vQ3wQ3wQ3xQ3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ4;Q4<Q44Q1LQ45Q68O3S6;O4Q48O7Q3yQ3uQ1LO1Q3vQ3wQ3wQ3xQ3zQ1LQ6;Q3}Q4DO4Q48O7O7O8O8O8O8O8Q4EQ4GpB2123pB2124pB2125pB0126pB0127pB0128pB0129pB012:i2r4__x6pB012rpB012;pB012<p-0p-0Q1LQ1LQ1LQ1LQ1LQ1LQ15Q1_Q1DQ4HQ1^O2f0O2Q1_Q5}f0O2O2Q14Q4IQ15f5f2O2O2Q15Q1Jf4O2Q14f9Q15f6Q1BO2O2Q14f;Q15f9Q1HO2O2Q14Q15Q1JQ1Df5Q1_Q1DQ1Df6f7O2Q1^O2f5O2O2S6<O2Q1PQ6<Q1SO2O2pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112:pB112rpB112;pB112<f0Q60Q1@Q2Gp+01bO1Q1Np+01bO1Q12p,2dsO1Q1Fp+01bO1Q1Ep+01bO1Q1Op+01bO1fQp+01\p+01^p+01`f[O=pB212=pB012SpB012>f1f0O2n2001000010121000000pB012?pB012@f1f0O2n2001000010121000000pB012ApB012Bf1f0O2n2001000010121000000pB012CpB012Df1f0O2n2001000010121000000pB012EpB012Ff1f0O2n2001000010121000000pB012GpB012Hf1f0O2n2001000010121000000pB012IpB012Jf1f0O2n2001000010121000000pB212LpB212MpB212NpB212OpB012Kf0O1n200212Q00001021100011000pB212RpB212QQ14Q15Q1JQ1OQ5FO1S6=O2Q1PQ6=Q1SO2O2ef:Q15Q1JQ2@Q2AQ5FO1S6>O1S6?O2ef9Q14Q15Q1JQ2BQ6>O1S6@O2Q1PQ6@Q2>O2O2ef8Q15Q1DQ6?Q6@O2Q22Q1LQ2DQ6>O1O2O2ef7Q14Q15Q1JQ2EQ6>O1S6AO2Q1PQ6AQ1SO2O2ef6Q14Q15Q1JQ2GQ5FO1S6BO2Q15Q6BQ1HO2O2ef5Q1KQ1LQ6BQ16Q18O1O3Q14Q15Q1JQ2HQ2AQ1XQ1Yf}Q1ZQ1LQ1[f}O1Q1Of}O1Q1\Q1UQ1LQ5OQ5MQ5Nn0100000020000S6CO1Q1JO5O2S6DQ1DQ1OQ6DO1Q6CO2O2O1S6EO1S6FO2Q1PQ6FQ1SO2O2S6GpB1000ef4Q1KQ1LQ6BQ1HO3Q6GpB1000eQ1LQ2LQ1TQ1LQ1UQ1LQ4cQ4cQ4dQ1Of~O1f1O2Q1Vf1Q1DQ1Of~O1Q4eQ1JQ1\Q1UQ1LQ1VQ5PQ5QO2Q5PQ5Qn0100000020000S6HO1S6IO2O2O2O2Q4hQ1LQ1[f~O1f1O3O2S6JQ1JQ2MQ1LQ1[f~O1f1O3n0100000020000Q4kQ6JQ1UQ1UQ14Q15Q1JQ1UQ1Lf0Q1JQ2MQ1LQ1[p+01AO1f3O3n0100000020000S6KO2Q1PQ6KQ2OO2O2f0Q2oQ2qQ2uQ2vQ2wQ2xQ2yQ2zQ14Q4mQ4nQ4of5Q4pQ4qQ14Q15Q1JQ1Op+01HO1O2Q5YQ4op+01AQ15Q1JQ1Op+01JO1O2Q1PQ1Op+01KO1Q1SO2Q14Q15Q1JQ5_O2Q5`Q4ofFQ15Q1JQ2EQ2Ap+01NO1O1O2Q1PQ2EQ2Ap+01OO1O1Q1SO2Q14Q15Q1JQ5fO2Q5gQ4ofLQ15Q1JQ2BQ2Ap+01RO1O1O2Q1PQ2BQ2Ap+01SO1O1Q2>O2Q14Q15Q1JQ1Op+01TO1O2Q5lQ4ofRQ15Q1JQ1Op+01VO1O2Q1PQ1Op+01WO1Q1SO2Q14Q15Q1JQ2?p+01XO1O2Q5qQ4ofWQ15Q1JQ2?p+01ZO1O2Q1PQ2?p+01[O1Q2>O2Q14Q15Q1JQ2=p+01\O1O2Q5vQ4of\Q15Q1JQ2=p+01^O1O2Q1PQ2=p+01_O1Q2>O2Q14Q15Q1JQ2;p+01`O1O2Q5{Q4ofdQ15Q1JQ2;p+01bO1O2Q1PQ2;p+01cO1Q2<O2Q4ti2s3H17pB012spB012Sf1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB012FpB012Gf1f0O2n2001000000121000000pB012HpB012If1f0O2n2001000000121000000pB012JpB012Kf1f0O2n2001000000121000000pB212LpB212MpB212NpB212OQ4un0112Q00020100pB212QQ2MQ1LQ1ZQ1LQ1[f~O1Q1Of~O1Q6IQ1JO5S6Lf1O3Q4wQ1LQ1[f~O1Q1Of~O1Q6IQ1Jf1O6O6pB012TpB0121Q1LQ2LQ14Q15Q1JQ2MQ1LQ1[Q1XQ1Yf~Q6LO2S6MQ1DQ1OQ6MO1Q6HO2O2S6NO1f1O3S6OO2Q1PQ6OQ2OO2O2pB1000pB1121ef2Q1LQ2PQ14Q15Q1JQ2MQ1LQ23Q6NO1f1O3S6PO2Q1PQ6PQ26O2O2pB1000pB1121ef1Q1LQ2RQ14Q15Q1JQ2MQ1LQ28Q6NO1f1O3S6QO2Q1PQ6QQ26O2O2pB1000pB1121ef0Q1LQ14Q2KQ1Pf0Q22Q1LQ2DQ6EO1O2O2O2Q14Q15Q1JQ2MQ1LQ2DQ2AQ6NO1O1f1O3S6RO2Q1PQ6RQ2OO2O2pB1000pB1121eOOpB012UpB012VpB012WpB012XpB012YpB012ZpB012[pB012\pB012]pB012^pB012_pB012`pB012apB012bpB012cpB012dpB012epB012fpB012gpB012hpB012ipB012jpB012kpB012lpB012mpB012npB012opB012pfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12UpB012Pf0O1Q15Q53Q1OfCO1O2fCpB012Pf0O1n200212Q00001021100010000pB212RpB212QpB012qf0O1n200212Q00001021100011000pB212RpB212QQ11Q12p,2dsO1Q13p,2dsO1Q1rO3ei2t1HpB012tf0O1Q15Q1IQ1Of;O1O2f;pB012tf0O1n200212Q00001021100010000pB212RpB212Qi2u3HW'pB212uQ1Mf7O1f2O6Q11Q12p,2dsO1Q13p,2dsO1g01NQf7O1O3ei2v3VhwpB212vi2w4VinspB212wi2x4VwszpB212xi2y5VlookpB212yi2z3VslpB212zi2{3LwspB212{i2|2HWpB012|i2}1spB012}o").
Qed.

End Walk.
