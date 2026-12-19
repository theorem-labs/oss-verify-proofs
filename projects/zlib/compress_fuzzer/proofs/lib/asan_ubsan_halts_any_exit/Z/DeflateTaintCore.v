(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintCore () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintBlk4DRELI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel3INV00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore:WRUN_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore4WRUNC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore:DREL_cleanC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel5cleanC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;putShortMSBC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:Z_DEFLATEDC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_bitsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface>Z_HUFFMAN_ONLYC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;PRESET_DICTC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cset_adlerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz<adler32_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:BUSY_STATEC56Stdlib6ZArith6BinInt1Z2leI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel?clean_eq_fieldTK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore@WRUN_putShortMSBC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init9Datatypes4bool01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore?WRUN_set_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore=WRUN_set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_avail_outC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCore@putShortMSB_strmC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCoreDputShortMSB_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe7zhdr_stC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel>INV_set_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel<INV_set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel6iv_ainC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCoreCcset_adler_avail_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?DeflateTaintRel7iv_aoutC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintCoreDcset_adler_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@DeflateTaintBits?INV_putShortMSB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DREL_clean s1 s2 : DREL s1 s2 -> clean s1 = clean s2.
Proof. intros (W & C & B & bnd & ms & pm & R & _). exact (r_clean _ _ _ _ _ _ _ _ R). Qed.

Lemma DQ_set_strm s1 s2 c : DQ s1 s2 -> DQ (set_strm s1 c) (set_strm s2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_set_last_flush s1 s2 v : DQ s1 s2 -> DQ (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_err_return s1 s2 e : DQ s1 s2 -> snd (err_return s1 e) = snd (err_return s2 e) /\ DQ (fst (err_return s1 e)) (fst (err_return s2 e)).
Proof.
  intros D. pose proof (DQ_clean _ _ D) as EC. unfold err_return. cbn [fst snd]. split; [reflexivity|].
  rewrite <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). apply DQ_set_strm. exact D.
Qed.
Lemma DREL_set_status s1 s2 v : DREL s1 s2 -> DREL (set_status s1 v) (set_status s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_last_flush s1 s2 v : DREL s1 s2 -> DREL (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_wrap s1 s2 v : DREL s1 s2 -> DREL (set_wrap s1 v) (set_wrap s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_wrap; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma INV_err_return s e : INV s -> INV (fst (err_return s e)).
Proof. intros I. unfold err_return. cbn [fst]. apply INV_set_strm; [dsr; exact (iv_ain s I)|dsr; exact (iv_aout s I)|exact I]. Qed.

Lemma bi_flush_noop s : ds_bi_valid s <= 7 -> ds_pending (bi_flush s) = ds_pending s.
Proof.
  intros H. rewrite bi_flush_pending. destruct (Z.eqb_spec (ds_bi_valid s) 16); [lia|]. destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia|reflexivity].
Qed.

Lemma flush_pending_DREL W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, i < WHI s1 -> W i) -> (ds_level s1 <> 0 -> bnd <= ds_strstart s1) -> SYMB B s1 -> HWI s1 ->
  0 <= ds_pending_out s1 -> (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i) ->
  (ds_pending_out s1 = 0 \/ ds_pending (bi_flush s1) = ds_pending s1) ->
  ds_pending_out s1 + ds_pending (bi_flush s1) <= 65536 ->
  DREL (flush_pending s1) (flush_pending s2) /\ INV (flush_pending s1) /\ INV (flush_pending s2)
  /\ lzm (flush_pending s1) = lzm s1 /\ ds_sym_next (flush_pending s1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in (ds_strm s1).
Proof.
  intros R I1 I2 HW Hb HS HH PO0 PB PZ HL.
  pose proof (iv_bl s1 I1) as BL1.
  pose proof (flush_pending_rel _ _ _ _ _ _ _ _ R I1 I2 PO0 ltac:(rewrite BL1; exact HL) PB PZ) as (R' & K1 & K2).
  pose proof (bi_flush_pending_le s1) as BFL.
  pose proof (flush_pending_shape s1 (iv_aout s1 I1) (iv_pend s1 I1) ltac:(lia)) as SH.
  cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen & Hpo & _).
  pose proof (k_bi_flush lzv true true keeps_lzv eq_refl s1) as L3.
  pose proof (k_bi_flush ds_sym_next true false keeps_sym_next eq_refl s1) as SN3.
  pose proof (iv_po _ K1) as PO'.
  revert R' K1 K2 PO'. rewrite E. set (s9 := bi_flush s1) in *. clearbody s9. set (t2 := flush_pending s2). clearbody t2. intros R' K1 K2 PO'.
  assert (LL : lzm s9 = lzm s1) by (apply lzm_of_lzv; exact L3).
  split; [|split; [exact K1|]; split; [exact K2|]; dsr; lzm_rw LL; split; [reflexivity|]; split; [exact SN3|rewrite Ea; reflexivity]].
  exists W, C, (Bx B (ds_pending s1) (ds_pending s9)), bnd, ms, pm. split; [exact R'|].
  revert PO'. unfold WHI, PBC, SYMB, HWI, Bx in *. lzm_rw LL. intros PO'.
  split; [exact HW|]. split; [exact Hb|]. split.
  { rewrite Eo. destruct Hpo as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]].
    - left. split; [exact A2|intros; lia].
    - right. split; [lia|]. intros i Hi. destruct PZ as [PZ|PZ]; [|left; apply PB; lia].
      rewrite PZ in *. destruct (Z_lt_le_dec i (ds_pending s1)); [left; apply PB; lia|right; lia].
    - rewrite A1 in *. destruct (Z.eq_dec (ds_pending s9) 0) as [Z0|Z0].
      + left. split; [apply PO'; lia|intros; lia].
      + right. split; [lia|]. intros i Hi. destruct PZ as [PZ|PZ]; [|left; apply PB; lia].
        rewrite PZ in *. destruct (Z_lt_le_dec i (ds_pending s1)); [left; apply PB; lia|right; lia]. }
  rewrite ?SN3. split; [intros i Hi; left; apply HS; exact Hi|exact HH].
Qed.

Lemma CFG_lzv s t : lzv t = lzv s -> CFG s -> CFG t.
Proof.
  intros E (C1 & C2 & C3). pose proof (lzv_fields _ _ E) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
  unfold CFG. repeat match goal with H : ?f t = ?f s |- context [?f t] => rewrite H end. repeat split; assumption.
Qed.

Definition WRUN (s1 t1 t2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2
    /\ (forall i, i < WHI s1 -> W i) /\ (ds_level s1 <> 0 -> bnd <= ds_strstart s1) /\ SYMB B s1 /\ HWI s1
    /\ lzm t1 = lzm s1 /\ ds_sym_next t1 = ds_sym_next s1 /\ ds_pending_out t1 = 0 /\ 0 <= ds_pending t1
    /\ cs_avail_in (ds_strm t1) = cs_avail_in (ds_strm s1) /\ cs_avail_out (ds_strm t1) = cs_avail_out (ds_strm s1).

Lemma WRUN_start s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 -> WRUN s1 s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
  exists W, C, B, bnd, ms, pm. split; [rewrite Hp; apply rel_Bx_same; exact R|].
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hpo|]. split; [lia|]. split; reflexivity.
Qed.

Lemma WRUN_put_byte s1 t1 t2 c : WRUN s1 t1 t2 -> WRUN s1 (put_byte t1 c) (put_byte t2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split.
  { pose proof (put_byte_rel _ _ _ _ _ _ _ _ c R) as R1. rewrite put_byte_pending in *.
    apply (rel_weaken _ _ _ _ _ _ _ _ _ _ _ R1); [auto| |apply Z.le_refl]. unfold Bx. intros i [X|X]; [left; left; exact X|]. destruct (Z_lt_le_dec i (ds_pending t1)); [left; right; lia|right; lia]. }
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. unfold put_byte. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_putShortMSB s1 t1 t2 b : WRUN s1 t1 t2 -> WRUN s1 (putShortMSB t1 b) (putShortMSB t2 b).
Proof. intros H. unfold putShortMSB. apply WRUN_put_byte, WRUN_put_byte, H. Qed.
Lemma WRUN_set_strm s1 t1 t2 st1 st2 :
  WRUN s1 t1 t2 -> st1 = st2 -> cs_avail_in st1 = cs_avail_in (ds_strm t1) -> cs_avail_out st1 = cs_avail_out (ds_strm t1) ->
  WRUN s1 (set_strm t1 st1) (set_strm t2 st2).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) <- E1 E2. exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. rewrite E1, E2. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_set_status s1 t1 t2 v : WRUN s1 t1 t2 -> WRUN s1 (set_status t1 v) (set_status t2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.

Lemma WRUN_flush s1 t1 t2 : WRUN s1 t1 t2 -> INV t1 -> INV t2 -> ds_bi_valid t1 <= 7 -> ds_pending t1 <= 65536 ->
  DREL (flush_pending t1) (flush_pending t2) /\ INV (flush_pending t1) /\ INV (flush_pending t2)
  /\ lzm (flush_pending t1) = lzm s1 /\ ds_sym_next (flush_pending t1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending t1)) = cs_avail_in (ds_strm s1).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) K1 K2 Hbv Hpl.
  pose proof (bi_flush_noop t1 Hbv) as NB.
  assert (Lf : lzm t1 = lzm s1) by exact L.
  pose proof (lzm_fields _ _ L) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  pose proof (flush_pending_DREL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2 R K1 K2) as X.
  unfold WHI, SYMB, HWI in X, HW, HS, HH. rewrite E1, E2, E3, E4, E10, Esn, Hpo, NB in X.
  specialize (X HW Hb ltac:(intros i Hi; left; apply HS; exact Hi) HH ltac:(lia) ltac:(intros i Hi; right; lia) ltac:(left; reflexivity) ltac:(lia)).
  destruct X as (D & J1 & J2 & L' & Esn' & Eai'). split; [exact D|]. split; [exact J1|]. split; [exact J2|].
  rewrite L', Esn', Eai'. split; [exact Lf|]. split; [reflexivity|exact Eai].
Qed.

Lemma putShortMSB_strstart s b : ds_strstart (putShortMSB s b) = ds_strstart s. Proof. reflexivity. Qed.
Lemma putShortMSB_strm s b : ds_strm (putShortMSB s b) = ds_strm s. Proof. reflexivity. Qed.

Lemma zhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (zhdr_st s1) (zhdr_st s2) /\ ds_pending (zhdr_st s1) <= 6.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateTaintCore ()) [] "p%1p%2p%3p%4p%5p'2g0000S10Q10g001Uf1f0O2g0032f2O1g004PS11g004jS12g005HS13f3O1g006hS14O3g007Ff4f3f2f1f0O5g008jS15f4f4f3O3g00:Hf5f4f3O3Q11Q10g00;lS16f5O1Q16f4O1O3g00=JS17Q12g00=hS18f6O1Q12g00?IS19Q15f7g00?dS1:g00ADS1;g00BbS1<Q10g00CBS1=g00C`S1>f0Q14O2O1S1?g00D=S1@Q1@Q1@f7g00E[S1AQ1<Q12Q1=Q1>Q18f7O1Q14O2O1S1Bg00F8S1CQ1Cg00FUS1DQ1Ag00G5S1EQ1Dg00HOS1Fg00HlS1Gf7O1g00JKS1Hg00JiS1IQ1IQ1Ig00KNS1JO1O1S1KO1S1LO1S1MO2Q1HQ1KO1S1NO2O2Q1MO2Q1DQ1<Q12g00L3S1Og00LPS1Pg00LmS1Qg00NKS1Rf7O1O2g00OlS1Sg00PIS1Tf7O1Q1HQ1IQ1JO1O1S1UO2O2Q14Q1<Q12Q1SQ1Tf7O1Q1HQ1Ig00QgS1VQ1JO1O1O1S1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf7O1Q1WO2Q1UQ1HQ1VQ1JO1O1S1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S1Yg00RLS1ZO2S1[Q1Yn0100000020101S1\Q1FQ1HQ1VQ1VQ1VQ1VQ1JO1O1O1O1S1]O1S1^g00SmS1_Q1\Q1^O2O2O2O2S1`g00TMS1ag00UcS1bg00VCS1cg00WaS1dQ1`O1O1S1eQ1HQ1IQ1LO1O1S1fO2O1O2g00Y>S1gQ1eQ1HQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1]O1O1O1S1hO1O1O1O1O1O1O1O1O1S1iO2O2S1jQ1`n0100000020101S1kg00Y\S1lQ1dQ1kO1g00[<S1mO2O2g00\[S1nO2S1oQ1:Q1;Q1<Q10Q1=Q1>Q18Q1@f6Q1AQ1<Q12Q1=Q1>Q18f6O1Q14O2O1S1pQ1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf6O1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1Rf6O1O2Q1SQ1Tf6O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf6O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf6O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S1qQ1ZO2Q1qn0100000020101S1rQ1FQ1^Q1_Q1rQ1^O2O2O2S1sO2S1tO1S1uQ14O2O1Q1@Q1@Q1tQ1aQ1bQ1cQ1dQ1tO1S1vO1S1wQ1fO2O1O2Q1gQ1wQ1iO2O2S1xQ1tn0100000020101S1yQ1lQ1dQ1yO1Q1mO2O2Q1nO2S1zO3g00^;S1{Q13Q1oO1Q1WO2O2i201zpB0120Q17Q12Q18f5O1Q12Q19Q15f7Q1:Q1;Q1<Q10Q1BQ1jQ1`n0100000020101S1|Q1lQ1dQ1|O1Q1mO2O2Q1nO2S1}Q1:Q1;Q1<Q10Q1?Q1xQ1tn0100000020101S1~Q1lQ1dQ1~O1Q1mO2O2Q1nO2O3Q1{Q13Q1}O1Q1WO2O2pB0120Q17g00^WS20Q1df6O1Q20Q19Q15f7Q1:Q1;Q1<Q10Q1BQ1@Q1@Q1`Q1aQ1bQ1cf0O1Q1fO2O1S21O2Q1gQ1cf0O1Q1iO2S22O2Q1`n0100000020101S23Q1lQ1dQ23O1Q1mO2O2Q1nO2S24Q1:Q1;Q1<Q10Q1pQ1xQ1tn0100000020101S25Q1lQ1dQ25O1Q1mO2O2Q1nO2O3Q1{Q13Q24O1Q1WO2O2i211cpB0121Q17Q20Q1df5O1Q20Q19Q15f7Q1:Q1;Q1<Q10Q1BQ1@Q1@Q1`Q1aQ1bQ1cQ1df7O1O1S26Q1fO2O1S27O2Q1gQ26Q1iO2S28O2Q1`n0100000020101S29Q1lQ1dQ29O1Q1mO2O2Q1nO2S2:Q1:Q1;Q1<Q10Q1pQ1@Q1@Q1tQ21O2Q22O2Q1tn0100000020101S2;Q1lQ1dQ2;O1Q1mO2O2Q1nO2O3Q1{Q13Q2:O1Q1WO2O2pB0121g00`4S2<Q12Q18f6O1Q18f5O1g00`PS2=Q12Q18f6f5f0Q10g00b8S2>Q12Q18f0O1O2i221spB0122O6O4Q11Q12Q18f5O1Q18f6O1O3Q17Q12Q18f7O1Q12Q19Q15f8Q1:Q1;Q1<Q10Q1=Q1>Q18f8O1Q14O2O1S2?Q1@Q1@Q1@f8Q1AQ1<Q12Q2?Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf8O1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1Rf8O1O2Q1SQ1Tf8O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf8O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf8O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2S2@O2S2AQ1ZO2Q2An0100000020101S2BQ1FQ1^Q1_Q2BQ1^O2O2O2O2S2CQ1aQ1bQ1cQ1df8O1O1S2DQ1fO2O1S2EO2Q1gQ2DQ1iO2S2FO2Q2Cn0100000020101S2GQ1lQ1dQ2GO1Q1mO2O2Q1nO2S2HQ1:Q1;Q1<Q10Q1?Q1@Q1@Q1@f7Q1AQ1<Q12Q1?Q1[Q1Yn0100000020101S2IQ1FQ1^Q1_Q2IQ1^O2O2O2O2S2JQ27O2Q28O2Q2Jn0100000020101S2KQ1lQ1dQ2KO1Q1mO2O2Q1nO2O3Q1{Q13Q2HO1Q1WO2O2pB0120Q2<Q12Q1Gf7O1Q1Gf6O1Q2=Q12Q1Gf7f6f1Q10Q2>Q12Q1Gf0O1O2pB0122O6O4Q11Q12Q1Gf6O1Q1Gf7O1O3Q17Q12Q1Gf8O1Q12Q19Q15f9Q1:Q1;Q1<Q10Q1=Q1>Q18f9O1Q14O2O1S2LQ1@Q1@Q1@f9Q1AQ1<Q12Q2LQ1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf9O1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1Rf9O1O2Q1SQ1Tf9O1Q1UO2S2MO2Q14Q1<Q12Q1SQ1Tf9O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf9O1Q1WO2Q1UQ1Xn0100000020000n0100000020000S2Nn0100000020000Q1WO2O2S2OQ1ZO2Q2On0100000020101S2PQ1FQ1^Q1_Q2PQ1^O2O2O2O2S2QQ1aQ1bQ1cQ1df9O1O1S2RQ1fO2O1S2SO2Q1gQ2RQ1iO2S2TO2Q2Qn0100000020101S2UQ1lQ1dQ2UO1Q1mO2O2Q1nO2S2VQ1:Q1;Q1<Q10Q2LQ1@Q1@Q1@f8Q1AQ1<Q12Q2LQ1CQ1CQ1DQ1AQ1EQ1DQ1Ff0Q1MO2Q1NO2O2Q1MO2Q2@O2S2WQ1ZO2Q2Wn0100000020101S2XQ1FQ1^Q1_Q2XQ1^O2O2O2O2S2YQ2EO2Q2FO2Q2Yn0100000020101S2ZQ1lQ1dQ2ZO1Q1mO2O2Q1nO2O3Q1{Q13Q2VO1Q1WO2O2pB0120Q2<Q12Q1Rf8O1Q1Rf7O1Q2=Q12Q1Rf8f7f2Q10Q2>Q12Q1Rf0O1O2pB0122O6O4Q11Q12Q1Rf7O1Q1Rf8O1O3Q17Q12Q1Rf9O1Q12Q19Q15f:Q1:Q1;Q1<Q10Q1=Q1>Q18f:O1Q14O2O1S2[Q1@Q1@Q1@f:Q1AQ1<Q12Q2[Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf:O1Q1MO2Q1NO2O2Q1MO2S2\Q1DQ1<Q12Q1OQ1PQ1QQ1Rf:O1O2Q1SQ1Tf:O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf:O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf:O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S2]Q1ZO2Q2]n0100000020101S2^Q1FQ1^Q1_Q2^Q1^O2O2O2O2S2_Q1aQ1bQ1cQ1df:O1O1S2`Q1fO2O1S2aO2Q1gQ2`Q1iO2S2bO2Q2_n0100000020101S2cQ1lQ1dQ2cO1Q1mO2O2Q1nO2S2dQ1:Q1;Q1<Q10Q2[Q1@Q1@Q1@f9Q1AQ1<Q12Q2[Q1CQ1CQ2\Q1DQ1<Q12Q1OQ1PQ1Qf0O2Q2MO2Q14Q2Nn0100000020000Q1WO2O2S2eQ1ZO2Q2en0100000020101S2fQ1FQ1^Q1_Q2fQ1^O2O2O2O2S2gQ2SO2Q2TO2Q2gn0100000020101S2hQ1lQ1dQ2hO1Q1mO2O2Q1nO2O3Q1{Q13Q2dO1Q1WO2O2pB0120Q2<Q12Q1Tf9O1Q1Tf8O1Q2=Q12Q1Tf9f8f3Q10Q2>Q12Q1Tf0O1O2pB0122O6O4Q11Q12Q1Tf8O1Q1Tf9O1O3Q17Q12Q1Tf:O1Q12Q19Q15f;Q1:Q1;Q1<Q10Q1=Q1>Q18f;O1Q14O2O1S2iQ1@Q1@Q1@f;Q1AQ1<Q12Q2iQ1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf;O1Q1MO2Q1NO2O2Q1MO2S2jQ1DQ1<Q12Q1OQ1PQ1QQ1Rf;O1O2S2kQ1SQ1Tf;O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf;O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf;O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S2lQ1ZO2Q2ln0100000020101S2mQ1FQ1^Q1_Q2mQ1^O2O2O2S2nO2S2oQ1aQ1bQ1cQ1df;O1O1S2pQ1fO2O1O2Q1gQ2pQ1iO2O2Q2on0100000020101S2qQ1lQ1dQ2qO1Q1mO2O2Q1nO2S2rQ1:Q1;Q1<Q10Q2iQ1@Q1@Q1@f:Q1AQ1<Q12Q2iQ1CQ1CQ2jQ1DQ1<Q12Q1OQ2kQ1Sf0Q1UO2O2Q14Q1<Q12Q1Sf0Q1WO2Q1HQ1JO1Q1<Q12Q1>f0Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S2sQ1ZO2Q2sn0100000020101S2tQ1FQ1^Q1_Q2tQ1^O2O2O2O2S2uQ2aO2Q2bO2Q2un0100000020101S2vQ1lQ1dQ2vO1Q1mO2O2Q1nO2O3Q1{Q13Q2rO1Q1WO2O2pB0120Q2<Q20Q1df:O1Q1df9O1Q2=Q20Q1df:f9f4Q10Q2>Q20Q1df0O1O2pB0122S2wO6O4Q11Q20Q1df9O1Q1df:O1O3Q17Q20Q1df;O1Q20Q19Q15f<Q1:Q1;Q1<Q10Q1=Q1>Q18f<O1Q14O2O1S2xQ1@Q1@Q1@f<Q1AQ1<Q12Q2xQ1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf<O1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1Rf<O1O2Q1SQ1Tf<O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf<O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf<O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S2yQ1ZO2Q2yn0100000020101S2zQ1FQ1^Q1_Q2zQ1^O2O2O2S2{O2S2|Q1aQ1bQ1cQ1df<O1O1S2}Q1fO2O1O2Q1gQ2}Q1iO2O2Q2|n0100000020101S2~Q1lQ1dQ2~O1Q1mO2O2Q1nO2S30Q1:Q1;Q1<Q10Q2xQ1@Q1@Q1@f;Q2{O2S31Q21O2Q22O2Q31n0100000020101S32Q1lQ1dQ32O1Q1mO2O2Q1nO2O3Q1{Q13Q30O1Q1WO2O2pB0121Q2nQ12g00bRS33f<f<f;f0f7O5Q15f<Q1@f<f0O2Q1@f;f0O2O3g00d<Q18f=O1Q14O2g00d^S34Q11Q12Q18f=O1Q14O3Q1>Q18f=O1Q14O2O2Q1>Q18f>O1Q14O2Q1<Q34Q11Q12Q18f?O1Q14O3Q1AQ1<Q12Q1=f1O1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfAO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfAO1O2Q1SQ1TfAO1Q1UO2O2Q14Q1<Q12Q1SQ1TfAO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfAO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S35Q1ZO2S36Q35n0100000020101S37Q1FQ1^Q1_Q37Q1^O2O2O2Q12Q15fBQ1@fBf0O2Q1@fAf0O2O3S38Q19Q15fCQ1:Q1;Q1<Q10Q1=f3O1Q1@Q1@Q1@fCf1O2S39Q1aQ1bQ1cQ1dfCO1O1S3:Q1fO2O1S3;O2S3<Q1gQ3:Q1iO2S3=O2S3>Q39n0100000020100S3?Q1lQ1dQ3?O1Q1mO2O2Q1nO2S3@Q1:Q1;Q1<Q10Q1=f3O1Q1@Q1@Q1@fBf1O2S3AQ3;O2S3BQ3=O2S3CQ3An0100000020100S3DQ1lQ1dQ3DO1Q1mO2O2Q1nO2O3Q1{Q13Q3@O1Q1WO2O2i232W1pB1123i243hdrpB2124f1Q11Q12Q18f@O1Q14O3S3EQ1AQ1<Q12Q1=g00eAS3FO1Q36Q35n0100000020101S3GQ1FQ1^Q1_Q3GQ1^O2O2O2Q12Q38Q17Q20Q1dfCO1Q20Q19Q15fDQ1:Q1;Q1@fDf2O2S3HQ1lf0Q1mO2S3IO2Q1nO2S3JQ1:Q1;Q1@fCf2O2S3KQ1lQ1dQ3KO1Q1mO2O2Q1nO2O3Q1{Q13Q3JO1Q1WO2O2pB0121Q17Q20Q1dfBO1Q20Q19Q15fDQ1:Q1;Q3HQ1lQ1dfDO1Q1mO2S3LO2S3MQ1nO2S3NQ1:Q1;Q3KQ3IO2Q1nO2O3Q1{Q13Q3NO1Q1WO2S3OO2pB0121Q2<Q20Q1dfCO1Q1dfBO1Q2=Q20Q1dfCfBf=Q2wO6O4S3PQ11Q20Q1dfBO1Q1dfCO1O3S3QQ17Q20Q1dfDO1Q20Q19Q15fEQ1:Q1;Q1@fEf3O2S3RQ1lQ1dfEO1Q1mO2S3SO2Q1nO2S3TQ1:Q1;Q1@fDf3O2S3UQ3IO2Q1nO2O3Q1{Q13Q3TO1Q1WO2O2pB0121g00eaS3VQ15fDQ3NQ1:Q1;Q3KQ3LO2S3WQ1nO2O3Q3Og00f<S3XfDQ3MQ3WQ1ng00geS3YfDQ3HQ3KQ3LQ3Lf1Q2>Q20Q3LO2Q2>Q12g00iLS3ZQ1dQ3HO1S3[O1S3\O2Q11Q12Q3ZQ3LO1Q3\O3S3]eQ3]eQ2>Q12g00jmS3^Q3[O1S3_O2Q11Q12Q3^Q3LO1Q3_O3S3`eQ3`eO9O5Q2>Q12Q1AQ1<Q12Q1=Q3FO1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfDO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfDO1O2Q1SQ1TfDO1Q1UO2O2Q14Q1<Q12Q1SQ1TfDO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfDO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S3aQ1ZO2Q3an0100000020101S3bQ1FQ1^Q1_Q3bQ1^O2O2O2S3cO2Q11Q12f2Q3cO3S3deQ3dg00lOS3eQ1<Q12Q1=Q3FO1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfEO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfEO1O2Q1SQ1TfEO1Q1UO2O2Q14Q1<Q12Q1SQ1TfEO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfEO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S3fQ1ZO2Q3fn0100000020101S3gQ1^O2Q1{Q14Q3gO2Q1{Q14Q1^O2S3hQ1{Q14Q1_Q1<Q12Q1=Q3FO1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfGO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfGO1O2Q1SQ1TfGO1Q1UO2O2Q14Q1<Q12Q1SQ1TfGO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfGO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S3iQ1ZO2S3jQ3in0100000020101Q1^O2O2pB1000pB1000Q12g00m@S3kg00m`S3lO1g00nLS3mQ3lO1g00nlQ12f1O2S3ng00oJS3oQ12O1g00ohS3pg010LS3qQ12O1g0117S3rg011VS3sQ3sg0126S3tg012VS3uQ3qQ12O1Q3rQ3sQ3sQ3tg013:S3vQ12g013eQ12Q1JO2S3wg014Hg014oS3xQ12Q14O2O4g015RS3yO7S3zg0162S3{Q3sO1Q3uQ3qQ12O1Q3rQ3sQ3sQ3tQ3vQ12g016TS3|Q12Q3|Q12Q3wQ3xQ12Q1HQ1JO1O2S3}O3Q3}O3S3~g0177S40Q3xQ12Q1WO2S41O4Q3yO7O8g017^Q3qQ12O1Q3tO2S42g018@f0f2Q2>Q1<Q3FO2Q11Q1<g0192f0f2O2Q3FO3dg019^Q12Q14f1O3O4S43i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q12Q11Q12f0Q14O3S44Q1{Q1AQ1Af1Q1HQ1JO1O2Q1HQ1JO1O2S45Q1WO2pB1000pB1128f0Q13fGO1fCO2i297__arithpB2129i2:6__sat3pB212:i2;7heq_hdrpB212;Q1{Q13Q1:Q1;g01:=S46g01;^S47Q46Q47fDg01=CS48Q12g01>ZS49fDO1Q13fDO1g01@>S4:Q1bf2Q1MO2O1O4O2S4;Q1AQ13Q4;O1Q1HQ1JO1O2O2S4<Q48Q12Q49Q4<O1Q13Q4<O1Q4:Q1gf2Q1HQ1hO1S4=O2O1O4O2S4>Q1AQ13Q4>O1Q1HQ1JO1O2O2Q3LO2Q1nO2O1Q1WO2S4?eQ4?eQ3OeO4Q1dfCO1f0O6i2<1HpB212<Q1dQ3AO1S4@g01ASS4AfBf1O2S4BO6Q1dQ39O1S4CQ4AfCf1O2S4DO6Q19Q15fCQ1:Q1;Q1<Q10Q1=Q3FO1Q3>Q39n0100000020100S4EQ1lQ1dQ4EO1Q1mO2O2Q1nO2S4FQ1:Q1;Q1<Q10Q1=Q3FO1Q3CQ3An0100000020100S4GQ1lQ1dQ4GO1Q1mO2O2Q1nO2O3Q1{Q13Q4FO1Q1WO2O2epB0123pB2124i2=1epB012=f0O1g01C=Q3EO1Q1AQ1<Q12Q1=g01CVS4HO1Q36Q35n0100000020101S4IQ1FQ1^Q1_Q4IQ1^O2O2O2Q12Q38Q17Q20Q1dQ3<O1S4JQ20Q19Q15fDQ1:Q1;Q1@Q1@Q3HQ1aQ1bQ1cQ1dfDO1O1S4KQ1fO2O1S4LO2Q1gQ4KQ1iO2S4MO2S4NQ3IO2Q1nO2S4OQ1:Q1;Q1@Q1@Q3KQ4LO2Q4MO2S4PQ1lQ1dQ4PO1Q1mO2O2Q1nO2O3Q1{Q13Q4OO1Q1WO2O2pB0121S4QQ17Q20Q4CQ4QQ17Q20Q1dfCO1Q4QQ17Q20Q1dQ3BO1S4RQ20Q19Q15fDQ1:Q1;Q4NQ3LO2Q1nO2S4SQ1:Q1;Q4PQ3IO2Q1nO2O3Q1{Q13Q4SO1Q1WO2O2pB0121S4TQ17Q20Q4@Q4TQ17Q20Q1dfBO1Q4TQ3PQ3QQ17Q20Q1dfDO1Q20Q19Q15fEQ1:Q1;Q1@Q1@Q3RQ1aQ1bQ1cQ1dfEO1O1S4UQ1fO2O1S4VO2Q1gQ4UQ1iO2S4WO2Q3SO2Q1nO2S4XQ1:Q1;Q1@Q1@Q3UQ4VO2Q4WO2Q3IO2Q1nO2O3Q1{Q13Q4XO1Q1WO2O2pB0121Q4KQ12Q33fEQ1@Q3RQ1aQ1bf0Q1fO2O1S4YO2S4ZQ1@Q3UQ4YO2S4[Q1gf0Q1iO2S4\Q33fEQ3RQ3UQ4Yf2O5O5Q15fEQ1@Q4ZQ4\O2Q1@Q4[Q4\O2O3Q3VQ15fFQ1:Q1;Q1@Q1@Q1@fFf4O2Q1aQ1bf1Q1fO2O1S4]O2Q1gf1Q1iO2S4^O2S4_Q1lQ1dfFO1Q1mO2S4`O2S4aQ1nO2S4bQ1:Q1;Q1@Q1@Q1@fEf4O2Q4]O2Q4^O2S4cQ4`O2S4dQ1nO2O3Q1{Q13Q4bO1Q1WO2S4eQ3XfFQ4aQ4dQ1nQ3YfFQ4_Q4cQ4`Q4`f0Q2>Q20Q4`O2Q2>Q12Q3ZQ1dQ4_O1S4fO1S4gO2Q11Q12Q3ZQ4`O1Q4gO3S4heQ4heQ2>Q12Q3^Q4fO1S4iO2Q11Q12Q3^Q4`O1Q4iO3S4jeQ4jeO9O5Q2>Q12Q1cQ1dfFO1O1S4kO2Q11Q12f1Q4kO3S4leQ4lQ2>Q12Q1AQ1<Q12Q1=Q4HO1Q3jQ3in0100000020101S4mQ1FQ1^Q1_Q4mQ1^O2O2O2S4nO2Q11Q12f5Q4nO3S4oeQ4oQ3eQ1<Q12Q1=Q4HO1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfHO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfHO1O2Q1SQ1TfHO1Q1UO2O2Q14Q1<Q12Q1SQ1TfHO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfHO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S4pQ1ZO2Q4pn0100000020101S4qQ1^O2Q1{Q14Q4qO2Q3hQ1{Q14Q1_Q1<Q12Q1=Q4HO1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1GfJO1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1RfJO1O2Q1SQ1TfJO1Q1UO2O2Q14Q1<Q12Q1SQ1TfJO1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1TfJO1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S4rQ1ZO2Q4rn0100000020101Q1^O2O2pB1000pB1000Q12Q3kQ3lO1Q3mQ3lO1Q3nQ3oQ12O1Q3pQ3qQ12O1Q3rQ3sQ3sQ3tQ3zQ3{Q3sO1Q3uQ3qQ12O1Q3rQ3sQ3sQ3tQ3vQ12Q3|Q12Q3|Q12Q3|Q12Q3|Q12Q3~Q3}O3Q3}O3Q3}O3Q3}O3Q40Q41O4Q3yO7O8Q42Q43pB2125pB2126pB2127pB0128Q12Q44Q1{Q1AQ1AQ1AQ1AQ45Q1HQ1JO1O2Q1HQ1JO1O2Q1HQ1JO1O2Q1HQ1JO1O2Q1WO2pB1000pB1128f0Q13fJO1fFO2pB2129i2>6__sat4pB212>pB212;i2?5heq_apB212?Q1{Q13Q1:Q1;Q46Q47Q46Q47Q46Q47Q46Q47Q46Q47Q46Q47fFQ48Q12Q49fFO1Q13fFO1Q4:Q1bf4Q1MO2O1O4O2S4sQ1AQ13Q4sO1Q1HQ1JO1O2O2S4tQ48Q12Q49Q4tO1Q13Q4tO1Q4:Q1gf4Q4=O2O1O4O2S4uQ1AQ13Q4uO1Q1HQ1JO1O2O2S4vQ48Q12Q49Q4vO1Q13Q4vO1Q4:Q1bQ4]Q1MO2O1O4O2S4wQ1AQ13Q4wO1Q1HQ1JO1O2O2S4xQ48Q12Q49Q4xO1Q13Q4xO1Q4:Q1gQ4]Q4=O2O1O4O2S4yQ1AQ13Q4yO1Q1HQ1JO1O2O2S4zQ48Q12Q49Q4zO1Q13Q4zO1Q4:Q1bQ4^Q1MO2O1O4O2S4{Q1AQ13Q4{O1Q1HQ1JO1O2O2S4|Q48Q12Q49Q4|O1Q13Q4|O1Q4:Q1gQ4^Q4=O2O1O4O2S4}Q1AQ13Q4}O1Q1HQ1JO1O2O2Q4`O2Q1nO2O1Q1WO2S4~eQ4~eQ4eeO4i2@2W3pB212@i2A1apB212AQ1dfCO1f0O6pB212<Q4@Q4BO6Q4RQ4AQ3AQ3;O2O6Q1dQ3CO1Q4AQ3BQ3=O2O6Q4CQ4DO6Q4JQ4AQ39Q3;O2O6Q1dQ3>O1Q4AQ3<Q3=O2O6Q19Q15fCQ1:Q1;Q1<Q10Q1=Q4HO1Q3>Q39n0100000020100S50Q1lQ1dQ50O1Q1mO2O2Q1nO2S51Q1:Q1;Q1<Q10Q1=Q4HO1Q3CQ3An0100000020100S52Q1lQ1dQ52O1Q1mO2O2Q1nO2O3Q1{Q13Q51O1Q1WO2O2epB0123pB2124i2B1npB012Bf0O1i2C1bi2D1rn10212C12D01021112=1112Bf2O1pB212CpB212DpB2123pB2124Q1df:O1f0O6pB212<Q1Tf9O1f0O6pB212<Q1Rf8O1f0O6pB212<Q1Gf7O1f0O6pB212<Q18f6O1f0O6pB212<Q1dQ1@f5Q1AQ1<Q12Q1=Q1>Q18f5O1Q14O2O1Q1CQ1CQ1DQ1AQ1EQ1DQ1FQ1Gf5O1Q1MO2Q1NO2O2Q1MO2Q1DQ1<Q12Q1OQ1PQ1QQ1Rf5O1O2Q1SQ1Tf5O1Q1UO2O2Q14Q1<Q12Q1SQ1Tf5O1Q1WO2Q1HQ1JO1Q1<Q12Q1>Q1Tf5O1Q1WO2Q1UQ1Xn0100000020000n0100000020000n0100000020000Q1WO2O2S53Q1ZO2Q53n0100000020101S54Q1FQ1^Q1_Q54Q1^O2O2O2S55O2S56O1S57Q4Af5Q55O2O6Q1vQ4Af6Q1sO2O6Q18Q56O1S58g01D6S59f5Q55O2O6Q1uQ59f6Q1sO2O6Q19Q15f6Q1zQ1:Q1;Q1<Q10Q1=Q1>Q58Q14O2O1Q1@Q1@Q56Q1aQ1bQ1cQ57O1S5:Q1fO2O1O2Q1gQ5:Q1iO2O2Q56n0100000020101S5;Q1lQ1dQ5;O1Q1mO2O2Q1nO2O3Q1{Q13Q1zO1Q1WO2O2eQ19Q15f6g01EdS5<f6O1Q5<f5O1O3Q1{Q13Q5<f6O1O1Q1WO2O2ei2E2ECpB212Ei2F2W0pB212Fi2G2HppB012Gi2H2I1pB012Hi2I1DpB012Ii2J2s2pB012Ji2K2s1pB012Ko").
Qed.

Lemma put_byte_level s c : ds_level (put_byte s c) = ds_level s. Proof. reflexivity. Qed.
Lemma put_byte_strategy s c : ds_strategy (put_byte s c) = ds_strategy s. Proof. reflexivity. Qed.

Lemma set_strm_level s v : ds_level (set_strm s v) = ds_level s. Proof. reflexivity. Qed.
Lemma set_strm_strategy s v : ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma set_strm_pending s v : ds_pending (set_strm s v) = ds_pending s. Proof. reflexivity. Qed.
Lemma set_status_pending s v : ds_pending (set_status s v) = ds_pending s. Proof. reflexivity. Qed.

Lemma cset_adler_avail_in c v : cs_avail_in (cset_adler c v) = cs_avail_in c. Proof. reflexivity. Qed.
Lemma cset_adler_avail_out c v : cs_avail_out (cset_adler c v) = cs_avail_out c. Proof. reflexivity. Qed.

Lemma gzhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (gzhdr_st s1) (gzhdr_st s2) /\ ds_pending (gzhdr_st s1) <= 10.
Proof.
  intros D I1 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as W0. pose proof (DREL_clean _ _ D) as EC.
  unfold gzhdr_st. cbv zeta. rewrite !put_byte_level, !put_byte_strategy, !set_strm_level, !set_strm_strategy. eqc_fields EC.
  split; [|rewrite set_status_pending, !put_byte_pending, set_strm_pending; lia].
  apply WRUN_set_status. repeat apply WRUN_put_byte.
  eapply WRUN_set_strm; [exact W0|reflexivity|rewrite cset_adler_avail_in; reflexivity|rewrite cset_adler_avail_out; reflexivity].
Qed.

Lemma trailer_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (trailer_st s1) (trailer_st s2) /\ ds_pending (trailer_st s1) <= 8.
Proof.
  intros D I1 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as W0. pose proof (DREL_clean _ _ D) as EC.
  unfold trailer_st. cbv zeta. eqc_fields EC.
  destruct (ds_wrap s1 =? 2).
  - split; [|rewrite !put_byte_pending; lia]. repeat apply WRUN_put_byte. exact W0.
  - split; [|rewrite !putShortMSB_pending; lia]. apply WRUN_putShortMSB, WRUN_putShortMSB. exact W0.
Qed.

Lemma INV_zhdr s : INV s -> INV (zhdr_st s).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateTaintCore ()) [] "p%1p%2p'2g0000S10g0032S11f0O1g00=JS12g004jS13g00=hS14f1O1Q13Q11g00?dS15g00ADS16g00BbS17Q10g00CBS18g00C`S19f0g006hS1:O2O1g00D=S1;Q1;Q1;f2g00E[S1<Q17Q13Q18Q19Q14f2O1Q1:O2O1S1=g00F8S1>Q1>g00FUS1?Q1<g00G5S1@Q1?g00HOS1Ag00HlS1Bf2O1g00JKS1Cg00JiS1DQ1DQ1Dg00KNS1EO1O1S1FO1S1GO1S1HO2Q1CQ1FO1S1IO2O2Q1HO2Q1?Q17Q13g00L3S1Jg00LPS1Kg00LmS1Lg00NKS1Mf2O1O2g00OlS1Ng00PIS1Of2O1Q1CQ1DQ1EO1O1S1PO2O2Q1:Q17Q13Q1NQ1Of2O1Q1CQ1Dg00QgS1QQ1EO1O1O1S1RO2Q1CQ1EO1Q17Q13Q19Q1Of2O1Q1RO2Q1PQ1CQ1QQ1EO1O1S1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S1Tg00RLS1UO2S1VQ1Tn0100000020101S1WQ1AQ1CQ1QQ1QQ1QQ1QQ1EO1O1O1O1S1XO1S1Yg00SmS1ZQ1WQ1YO2O2O2O2S1[g00TMS1\g00UcS1]g00VCS1^g00WaS1_Q1[O1O1S1`Q1CQ1DQ1GO1O1S1aO2O1O2g00Y>S1bQ1`Q1CQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1XO1O1O1O1O1O1O1O1O1O1O1O1S1cO2O2Q1[n0100000020101S1dg00Y\S1eQ1_Q1dO1g00[<S1fO2O2g00\[S1gO2O1i201zpB0120Q12g00^WS1hQ1_f1O1Q1hQ11Q15Q16Q17Q10Q1=Q1;Q1;Q1[Q1\Q1]Q1^f0O1Q1aO2O1O2Q1bQ1^f0O1Q1cO2O2Q1[n0100000020101S1iQ1eQ1_Q1iO1Q1fO2O2Q1gO2O1i211cpB0121g01G@Q16Q17Q10Q18Q19Q14f1O1Q1:O2O1S1jQ1;Q1;Q1;f1Q1<Q17Q13Q1jQ1>Q1>Q1?Q1<Q1@Q1?Q1AQ1Bf1O1Q1HO2Q1IO2O2Q1HO2Q1?Q17Q13Q1JQ1KQ1LQ1Mf1O1O2Q1NQ1Of1O1Q1PO2O2Q1:Q17Q13Q1NQ1Of1O1Q1RO2Q1CQ1EO1Q17Q13Q19Q1Of1O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S1kQ1UO2Q1kn0100000020101S1lQ1AQ1YQ1ZQ1lQ1YO2O2O2S1mO2S1nQ1\Q1]Q1^Q1_f1O1O1S1oQ1aO2O1O2Q1bQ1oQ1cO2O2Q1nn0100000020101S1pQ1eQ1_Q1pO1Q1fO2O2Q1gQ1jQ17Q17Q11Q16Q17Q10f0Q1;Q1;Q1;f3Q1<Q17Q13f0Q1>Q1>Q1?Q1<Q1@Q1?Q1AQ1Bf3O1Q1HO2Q1IO2O2Q1HO2Q1?Q17Q13Q1JQ1KQ1LQ1Mf3O1O2Q1NQ1Of3O1Q1PO2O2Q1:Q17Q13Q1NQ1Of3O1Q1RO2Q1CQ1EO1Q17Q13Q19Q1Of3O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S1qQ1UO2S1rQ1qn0100000020101S1sQ1AQ1YQ1ZQ1sQ1YO2O2O2O2S1tQ1\Q1]Q1^Q1_f3O1O1S1uQ1aO2O1S1vO2Q1bQ1uQ1cO2S1wO2Q1tn0100000020101S1xQ1eQ1_Q1xO1Q1fO2O2O1f0Q12Q1hQ1_Q1;Q1;f2Q1<Q1VQ1AQ1YQ1ZQ1VQ1YO2O2O2S1yO2S1zQ1\Q1]Q1^Q1_f2O1O1S1{Q1aO2O1S1|O2S1}O1S1~Q1hQ11Q16Q1;Q1;Q1;f3Q1<Q1rQ1AQ1YQ1ZQ1rQ1YO2O2O2O2Q1vO2Q1wO2Q1ef0Q1fO2S20O2O1pB0121S21Q12Q1hQ1_Q1zO1S22Q21Q12Q1hQ1_f2O1Q21g01HgS23Q1;Q1}Q1bQ1{Q1cO2S24O2S25Q1eQ1_f2O1Q1fO2S26Q12Q13g00iLS27Q1_f2O1O1Q13g00^;Q1:f0O2pB0120S28g01JLf2f1O2Q27Q26O1g01KkQ1_f2O1Q1fO2O6S29Q12Q13g00jmS2:Q1_f2O1O1Q28g01MXf2f1O2Q2:Q26O1g01O8Q1_f2O1Q1fO2O6S2;g01PfS2<Q1}Q24Q2<Q1zQ1|Q2<f2Q1yf1O3O3O3O5Q22g01ASS2=f2Q1yO2O6Q1~Q2=Q1zQ1|O2O6Q1_Q25O1Q2=Q1}Q24O2O6Q12Q1hQ1_f2O1Q1hQ11Q16Q1;f3Q1<Q1qQ1AQ1YQ1ZQ1qQ1YO2O2O2O2Q20O2O1pB0121Q23Q1;f2Q1<Q1TQ1AQ1YQ1ZQ1TQ1YO2O2O2S2>O2S2?Q26Q29Q2;Q2<f2Q2>f1O3O5Q1_Q2?O1Q2=f2Q2>O2O6i221bn0112201020101pB2122O3Q1_Q1nO1S2@Q2=f1Q1mO2O6Q14Q1nO1S2Ag01D6f1Q1mO2O6Q11Q15Q16Q17Q10Q18Q19Q2AQ1:O2O1Q1;Q1;Q1nQ1\Q1]Q1^Q2@O1S2BQ1aO2O1O2Q1bQ2BQ1cO2O2Q1nn0100000020101S2CQ1eQ1_Q2CO1Q1fO2O2Q1gO2O1eQ11g01Edf1O1O1ei231IpB0123i241spB0124o").
Qed.
Lemma INV_gzhdr s : INV s -> INV (gzhdr_st s).
Proof.
  intros I. unfold gzhdr_st. cbv zeta. apply INV_set_status. repeat apply INV_put_byte.
  apply INV_set_strm; [rewrite cset_adler_avail_in; exact (iv_ain s I)|rewrite cset_adler_avail_out; exact (iv_aout s I)|exact I].
Qed.
Lemma INV_trailer s : INV s -> INV (trailer_st s).
Proof. intros I. unfold trailer_st. cbv zeta. destruct (_ =? 2); [repeat apply INV_put_byte | repeat apply INV_putShortMSB]; exact I. Qed.

Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

Ltac eqc_goal EC :=
  lazymatch type of EC with clean ?s1 = clean ?s2 =>
  repeat match goal with
  | |- context [?f s2] =>
        lazymatch f with
        | ds_status => idtac | ds_pending_buf_size => idtac | ds_pending_out => idtac | ds_pending => idtac
        | ds_wrap => idtac | ds_gzhead => idtac | ds_method => idtac | ds_last_flush => idtac
        | ds_w_size => idtac | ds_w_bits => idtac | ds_w_mask => idtac | ds_window_size => idtac
        | ds_ins_h => idtac | ds_hash_size => idtac | ds_hash_bits => idtac | ds_hash_mask => idtac | ds_hash_shift => idtac
        | ds_block_start => idtac | ds_match_length => idtac | ds_match_available => idtac | ds_strstart => idtac
        | ds_lookahead => idtac | ds_prev_length => idtac | ds_max_chain_length => idtac | ds_max_lazy_match => idtac
        | ds_level => idtac | ds_strategy => idtac | ds_good_match => idtac | ds_nice_match => idtac
        | ds_lit_bufsize => idtac | ds_sym_next => idtac | ds_sym_end => idtac | ds_opt_len => idtac | ds_static_len => idtac
        | ds_matches => idtac | ds_insert => idtac | ds_bi_buf => idtac | ds_bi_valid => idtac | ds_high_water => idtac
        | ds_self_blk => idtac | ds_window_blk => idtac | ds_prev_blk => idtac | ds_head_blk => idtac | ds_pending_buf_blk => idtac
        | ds_strm => idtac
        end;
        let H := fresh in
        assert (H : f s2 = f s1) by (symmetry; apply (clean_eq_fieldT f s1 s2 EC); intros; reflexivity);
        rewrite H; clear H
  end end.

Lemma dmode_clean s1 s2 : clean s1 = clean s2 -> dmode s2 = dmode s1.
Proof. intros EC. unfold dmode. eqc_fields EC. reflexivity. Qed.

Section Core.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs01 : ds_strm s01 = c0.
  Hypothesis Hs02 : ds_strm s02 = c0.
  Hypothesis D01 : dwf s01.
  Hypothesis D02 : dwf s02.

  Local Notation ST1 := (ST c0 s01).
  Local Notation ST2 := (ST c0 s02).

  Lemma rcf_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 <> FINISH_STATE -> 0 <= flush <= 5 ->
    snd (run_compress_func s1 flush) = snd (run_compress_func s2 flush)
    /\ DREL (fst (run_compress_func s1 flush)) (fst (run_compress_func s2 flush))
    /\ INV (fst (run_compress_func s1 flush)) /\ INV (fst (run_compress_func s2 flush)).
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hst0 Hfl. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    assert (PRE1 : BFPRE c0 s1 flush) by (split; [exact HC0|]; split; [exact H1|]; split; [exact Hp|]; split; [exact Hst0|exact Hfl]).
    assert (PRE2 : BFPRE c0 s2 flush) by (split; [exact HC0|]; split; [exact H2|]; split; [exact Hp2|]; split; [exact Hst2|exact Hfl]).
    pose proof (dmode_clean _ _ EC) as Em.
    rewrite !run_compress_func_dmode, Em.
    pose proof (dmode_range s1) as Hm. pose proof (iv_strat s1 I1) as Sg.
    assert (NH : dmode s1 <> 1 /\ dmode s1 <> 2).
    { unfold dmode. rewrite Sg. change (0 =? Z_HUFFMAN_ONLY) with false. change (0 =? Z_RLE) with false. cbv iota.
      destruct (ds_level s1 =? 0); [lia|]. destruct (ds_level s1 <=? 3); lia. }
    destruct (Z.eq_dec (dmode s1) 0) as [E0|E0].
    { rewrite E0. pose proof (SI_intro c0 s1 flush PRE1 E0) as G1. pose proof (SI_intro c0 s2 flush PRE2 ltac:(rewrite Em; exact E0)) as G2.
      pose proof (deflate_stored_rel c0 s1 s2 flush HC0 G1 G2 (DREL_FREL0 _ _ D (dmode0_level _ E0)) I1 I2) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL0_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 3) as [E3|E3].
    { rewrite E3.
      assert (G1 : FTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E3|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : FTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E3|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_fast_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode3_level _ E3)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    assert (E4 : dmode s1 = 4) by lia. rewrite E4.
    assert (G1 : STI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E4|]; split; [exact Hst0|apply OUTLE_refl]).
    assert (G2 : STI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E4|]; split; [exact Hst2|apply OUTLE_refl]).
    pose proof (deflate_slow_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode4_level _ E4)) I1 I2 Hfl) as (E & R & J1 & J2).
    split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2].
  Qed.

  Lemma bdone_st_0 s : bdone_st s 0 = tr_stored_block s None 0 0.
  Proof. reflexivity. Qed.

  Lemma tsb0_pending_range s : 0 <= ds_pending s -> ds_pending s <= ds_pending (tr_stored_block s None 0 0) <= ds_pending s + 8.
  Proof.
    intros Hp. rewrite tr_stored_block_pending. pose proof (bi_windup_pending_mono (send_bits s (Z.shiftl STORED_BLOCK 1 + 0) 3)) as A.
    pose proof (send_bits_pending_mono s (Z.shiftl STORED_BLOCK 1 + 0) 3) as B0. lia.
  Qed.

  Lemma WRUN_tsb0 s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
    WRUN s1 (tr_stored_block s1 None 0 0) (tr_stored_block s2 None 0 0).
  Proof.
    intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
    pose proof (tr_stored_block_rel0 W C bnd ms pm B s1 s2 None 0 0 R ltac:(lia) ltac:(intros _; reflexivity) ltac:(intros off HH0; discriminate HH0)) as R1.
    rewrite Hp in R1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L.
    pose proof (k_tr_stored_block ds_sym_next true false keeps_sym_next eq_refl s1 None 0 0) as Esn.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl s1 None 0 0) as Est.
    pose proof (tsb0_pending_range s1 (iv_pend s1 I1)) as PR.
    pose proof (lzv_fields _ _ L) as F. destruct F as (_ & _ & Epo & _).
    exists W, C, B, bnd, ms, pm. split; [exact R1|].
    split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
    split; [exact (lzm_of_lzv _ _ L)|]. split; [exact Esn|]. split; [rewrite Epo; exact Hpo|]. split; [lia|]. rewrite Est. split; reflexivity.
  Qed.

  Lemma bdone0_rel s1 s2 :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (tr_stored_block s1 None 0 0) in let t2 := flush_pending (tr_stored_block s2 None 0 0) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hma. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hma2 : ds_match_available s2 = 0) by (rewrite <- (clean_eq_fieldT ds_match_available _ _ EC ltac:(reflexivity)); exact Hma).
    pose proof (bdone_facts c0 s1 0 H1 Hp Hma) as X1. pose proof (bdone_facts c0 s2 0 H2 Hp2 Hma2) as X2.
    cbv zeta in X1, X2. rewrite !bdone_st_0 in X1, X2.
    destruct X1 as (G1 & _ & _ & P1 & _). destruct X2 as (G2 & _).
    pose proof (WRUN_tsb0 s1 s2 D I1 Hp) as WR.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s2 None 0 0) as L2.
    assert (J1 : INV (tr_stored_block s1 None 0 0)) by (apply (INV_of_DC c0); [exact G1|apply (CFG_lzv s1); [exact L1|exact (CFG_of_INV _ I1)]]).
    assert (J2 : INV (tr_stored_block s2 None 0 0)) by (apply (INV_of_DC c0); [exact G2|apply (CFG_lzv s2); [exact L2|exact (CFG_of_INV _ I2)]]).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR J1 J2 BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Lemma blocks_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    snd (deflate_blocks s1 flush) = snd (deflate_blocks s2 flush)
    /\ DQ (fst (deflate_blocks s1 flush)) (fst (deflate_blocks s2 flush))
    /\ INV (fst (deflate_blocks s1 flush)) /\ INV (fst (deflate_blocks s2 flush)).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof H1 as [[DW1 X1] V1].
    pose proof (DREL_clean _ _ D) as EC.
    unfold deflate_blocks. eqc_fields EC.
    match goal with |- context [if ?c then _ else (s1, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact (DREL_DQ _ _ D)|]. split; [exact I1|exact I2]. }
    assert (Hst0 : ds_status s1 <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X1 Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    pose proof (rcf_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hst0 ltac:(lia)) as (Eb & Dr & J1 & J2).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 s1 flush HS1 Hp Hst0 ltac:(lia)) as [_ P1].
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 s2 flush HS2 Hp2 Hst2 ltac:(lia)) as [_ P2].
    destruct (run_compress_func s1 flush) as [t1 b1]. destruct (run_compress_func s2 flush) as [t2 b2]. cbn [fst snd] in Eb, Dr, J1, J2, P1, P2. subst b2.
    unfold BFPOST in P1, P2. cbn [fst snd] in P1, P2. destruct P1 as (Ht1 & Kt1 & _ & Pbd1 & Pfin1 & Pfd1). destruct P2 as (Ht2 & Kt2 & _ & Pbd2 & Pfin2 & Pfd2).
    cbv zeta.
    set (u1 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t1 FINISH_STATE else t1).
    set (u2 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t2 FINISH_STATE else t2).
    assert (HU : DREL u1 u2 /\ INV u1 /\ INV u2 /\ (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done = false -> u1 = t1 /\ u2 = t2)).
    { subst u1 u2. destruct (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done).
      - split; [apply DREL_set_status; exact Dr|]. split; [apply INV_set_status; exact J1|]. split; [apply INV_set_status; exact J2|]. intros X; discriminate X.
      - split; [exact Dr|]. split; [exact J1|]. split; [exact J2|]. intros _; split; reflexivity. }
    clearbody u1 u2. destruct HU as (Du & Ku1 & Ku2 & Eu). pose proof (DREL_clean _ _ Du) as ECu.
    rewrite <- (clean_eq_fieldT ds_strm _ _ ECu ltac:(reflexivity)).
    destruct (block_state_eqb b1 need_more || block_state_eqb b1 finish_started) eqn:Enm.
    { cbn [fst snd]. split; [reflexivity|]. destruct (cs_avail_out (ds_strm u1) =? 0).
      - split; [apply DREL_DQ, DREL_set_last_flush; exact Du|]. split; apply INV_set_last_flush; assumption.
      - split; [apply DREL_DQ; exact Du|]. split; assumption. }
    destruct (block_state_eqb b1 block_done) eqn:Ebd.
    - assert (E1 : b1 = block_done) by (destruct b1; cbn in Ebd; try discriminate Ebd; reflexivity). subst b1.
      destruct (Pbd1 eq_refl) as (Hpt1 & Hnf & Hma1). cbn in Eu. destruct (Eu eq_refl) as [-> ->].
      assert (F0 : flush = 0) by (unfold Z_FINISH in Hnf; lia). subst flush.
      change (0 =? Z_PARTIAL_FLUSH) with false. change (negb (0 =? Z_BLOCK)) with true. change (0 =? Z_FULL_FLUSH) with false. cbv iota.
      assert (St1 : ST1 t1) by (split; [exact Ht1|rewrite Kt1; exact K1]). assert (St2 : ST2 t2) by (split; [exact Ht2|rewrite Kt2; exact K2]).
      pose proof (bdone0_rel t1 t2 St1 St2 Du Ku1 Ku2 Hpt1 Hma1) as (Df & Kf1 & Kf2). cbv zeta in Df, Kf1, Kf2.
      set (f1 := flush_pending (tr_stored_block t1 None 0 0)) in *. set (f2 := flush_pending (tr_stored_block t2 None 0 0)) in *. clearbody f1 f2.
      rewrite <- (clean_eq_fieldT ds_strm _ _ (DREL_clean _ _ Df) ltac:(reflexivity)).
      destruct (cs_avail_out (ds_strm f1) =? 0); cbn [fst snd].
      + split; [reflexivity|]. split; [apply DREL_DQ, DREL_set_last_flush; exact Df|]. split; apply INV_set_last_flush; assumption.
      + split; [reflexivity|]. split; [apply DREL_DQ; exact Df|]. split; assumption.
    - cbn [fst snd]. split; [reflexivity|]. split; [apply DREL_DQ; exact Du|]. split; assumption.
  Qed.

  Lemma zhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = INIT_STATE ->
    let t1 := flush_pending (zhdr_st s1) in let t2 := flush_pending (zhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (zhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (zhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_zhdr _ I1) (INV_zhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma gzhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = GZIP_STATE ->
    let t1 := flush_pending (gzhdr_st s1) in let t2 := flush_pending (gzhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (gzhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (gzhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_gzhdr _ I1) (INV_gzhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma trailer_rel0 s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    let t1 := flush_pending (trailer_st s1) in let t2 := flush_pending (trailer_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp. pose proof (trailer_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (trailer_facts c0 s1 H1 Hp) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_trailer _ I1) (INV_trailer _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Definition RQ {A} (r1 r2 : deflate_state * A) : Prop := snd r1 = snd r2 /\ DQ (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Lemma RQ_I {A} a1 a2 (x : A) : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (a1, x) (a2, x).
  Proof. intros D I1 I2. split; [reflexivity|]. split; [exact D|]. split; [exact I1|exact I2]. Qed.
  Lemma RQ_err a1 a2 e : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (err_return a1 e) (err_return a2 e).
  Proof.
    intros D I1 I2. destruct (DQ_err_return a1 a2 e D) as [E D']. split; [exact E|]. split; [exact D'|]. split; apply INV_err_return; assumption.
  Qed.

  Lemma trailer_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    RQ (deflate_trailer s1) (deflate_trailer s2).
  Proof.
    intros HS1 D I1 I2 Hp. rewrite !deflate_trailer_eq. cbv zeta.
    pose proof (trailer_rel0 s1 s2 HS1 D I1 I2 Hp) as (Df & J1 & J2). cbv zeta in Df, J1, J2.
    set (f1 := flush_pending (trailer_st s1)) in *. set (f2 := flush_pending (trailer_st s2)) in *. clearbody f1 f2.
    pose proof (DREL_clean _ _ Df) as EC. eqc_fields EC.
    destruct (0 <? ds_wrap f1).
    - pose proof (DREL_set_wrap _ _ (- ds_wrap f1) Df) as Dw. pose proof (DREL_clean _ _ Dw) as ECw.
      split; [cbn [snd]; dsr; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Dw|]. split; apply INV_set_wrap; assumption.
    - split; [cbn [snd]; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Df|]. split; assumption.
  Qed.

  Definition core_fin (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.

  Lemma fin_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    RQ (core_fin s1 flush) (core_fin s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hfin2 : ds_status s2 = FINISH_STATE -> cs_avail_in (ds_strm s2) = 0).
    { rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). exact Hfin. }
    pose proof (blocks_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hfl Hfin) as (Eb & Db & Jb1 & Jb2).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 Hs01 D01 s1 flush HS1 Hp ltac:(lia) Hfin) as (_ & HSr1 & Hr1).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 Hs02 D02 s2 flush HS2 Hp2 ltac:(lia) Hfin2) as (_ & HSr2 & Hr2).
    unfold core_fin.
    destruct (deflate_blocks s1 flush) as [b1 r1]. destruct (deflate_blocks s2 flush) as [b2 r2]. cbn [fst snd] in Eb, Db, Jb1, Jb2, HSr1, Hr1, HSr2, Hr2. subst r2.
    destruct r1 as [rc|]; [apply RQ_I; assumption|].
    destruct (Hr1 eq_refl) as [Hpb1 _].
    pose proof (DQ_clean _ _ Db) as ECb. eqc_fields ECb.
    destruct (negb (flush =? Z_FINISH)); [apply RQ_I; assumption|].
    destruct (ds_wrap b1 <=? 0); [apply RQ_I; assumption|].
    pose proof HSr1 as [[[_ Xb1] _] _].
    apply trailer_rel; [exact HSr1|apply DQ_DREL; [exact Db|exact Hpb1|exact (dx_pout0 _ Xb1 Hpb1)]|exact Jb1|exact Jb2|exact Hpb1].
  Qed.

  Definition core_tail (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    core_fin s flush
    end end.

  Lemma core_tail_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    RQ (core_tail s1 flush) (core_tail s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    unfold core_tail. eqc_fields EC.
    destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Efa; [apply RQ_err; [apply DREL_DQ; exact D|exact I1|exact I2]|].
    assert (Hnf : ~ (ds_status s1 = FINISH_STATE /\ cs_avail_in (ds_strm s1) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0); [exact (A2 ltac:(assumption))|discriminate Efa]. }
    cbv zeta.
    set (v1 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1).
    set (v2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HV : ST1 v1 /\ ST2 v2 /\ DREL v1 v2 /\ INV v1 /\ INV v2 /\ ds_pending v1 = 0
                 /\ cs_avail_in (ds_strm v1) = cs_avail_in (ds_strm s1) /\ (ds_status v1 = FINISH_STATE -> ds_status s1 = FINISH_STATE)).
    { subst v1 v2. destruct ((ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        assert (E1' : ds_status s2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact E1).
        assert (E2' : ds_wrap s2 = 0) by (rewrite <- (clean_eq_fieldT ds_wrap _ _ EC ltac:(reflexivity)); exact E2).
        destruct (DC_set_status c0 s1 BUSY_STATE H1 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        destruct (DC_set_status c0 s2 BUSY_STATE H2 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G2 & KG2 & _).
        split; [split; [exact G1|rewrite KG1; exact K1]|]. split; [split; [exact G2|rewrite KG2; exact K2]|].
        split; [apply DREL_set_status; exact D|]. split; [apply INV_set_status; exact I1|]. split; [apply INV_set_status; exact I2|].
        dsr. split; [exact Hp|]. split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS1|]. split; [exact HS2|]. split; [exact D|]. split; [exact I1|]. split; [exact I2|]. split; [exact Hp|]. split; [reflexivity|]. intros X; exact X. }
    clearbody v1 v2. destruct HV as (HSv1 & HSv2 & Dv & Iv1 & Iv2 & Hpv & Aiv & Finv).
    pose proof (DREL_clean _ _ Dv) as ECv. eqc_fields ECv.
    assert (Hpv2 : ds_pending v2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ ECv ltac:(reflexivity)); exact Hpv).

    destruct (Z.eqb_spec (ds_status v1) INIT_STATE) as [Ei|Ei].
    - assert (Ei2 : ds_status v2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Ei).
      rewrite !deflate_zlib_header_eq. cbv zeta.
      pose proof (zhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Ei) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
      destruct (hdr_zlib c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Ei) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
      destruct (hdr_zlib c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Ei2) as (_ & HSz2 & _).
      set (z1 := flush_pending (zhdr_st v1)) in *. set (z2 := flush_pending (zhdr_st v2)) in *. clearbody z1 z2.
      pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
      destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
      + rewrite Stz1. change (BUSY_STATE =? GZIP_STATE) with false. cbn [negb].
        apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
        rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
    - cbn [negb]. eqc_fields ECv.

      destruct (Z.eqb_spec (ds_status v1) GZIP_STATE) as [Eg|Eg].
      + assert (Eg2 : ds_status v2 = GZIP_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Eg).
        rewrite !deflate_gzip_header_eq. cbv zeta.
        pose proof (gzhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Eg) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
        destruct (hdr_gzip c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Eg) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
        destruct (hdr_gzip c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Eg2) as (_ & HSz2 & _).
        set (z1 := flush_pending (gzhdr_st v1)) in *. set (z2 := flush_pending (gzhdr_st v2)) in *. clearbody z1 z2.
        pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
        destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
        * apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
          rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
      + cbn [negb]. apply fin_rel; [exact HSv1|exact HSv2|exact Dv|exact Iv1|exact Iv2|exact Hpv|exact Hfl|].
        intros Ef. rewrite Aiv. destruct (Z.eq_dec (cs_avail_in (ds_strm s1)) 0) as [A|A]; [exact A|]. exfalso. apply Hnf. split; [exact (Finv Ef)|exact A].
  Qed.

  Lemma core_rel flush :
    ST1 s01 -> ST2 s02 -> DQ s01 s02 -> INV s01 -> INV s02 -> (flush = 0 \/ flush = 4) ->
    RQ (deflate_core s01 flush) (deflate_core s02 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2].
    pose proof (DQ_clean _ _ D) as EC.
    unfold deflate_core. rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)). eqc_goal EC.
    destruct (deflateStateCheck s01 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk; [apply RQ_I; assumption|].
    destruct ((ds_status s01 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply RQ_err; assumption|].
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s01)) 0) as [Hao|Hao]; [apply RQ_err; assumption|].
    cbv zeta.
    pose proof (ST_set_last_flush c0 s01 s01 flush HS1 ltac:(lia)) as HSu1.
    pose proof (ST_set_last_flush c0 s02 s02 flush HS2 ltac:(lia)) as HSu2.
    pose proof (DQ_set_last_flush _ _ flush D) as Du. pose proof (INV_set_last_flush s01 flush I1) as Iu1. pose proof (INV_set_last_flush s02 flush I2) as Iu2.
    set (u1 := set_last_flush s01 flush) in *. set (u2 := set_last_flush s02 flush) in *. clearbody u1 u2.
    pose proof HSu1 as [Hu1 Ku1]. pose proof Hu1 as [[DWu1 Xu1] Vu1].
    pose proof (DQ_clean _ _ Du) as ECu. eqc_fields ECu.
    destruct (Z.eqb_spec (ds_pending u1) 0) as [Ep|Ep]; cbn [negb].
    -
      destruct ((cs_avail_in (ds_strm u1) =? 0) && (RANK flush <=? RANK (ds_last_flush s01)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RQ_err; assumption.
      + apply core_tail_rel; [exact HSu1|exact HSu2|apply DQ_DREL; [exact Du|exact Ep|exact (dx_pout0 _ Xu1 Ep)]|exact Iu1|exact Iu2|exact Ep|exact Hfl].
    -
      destruct Du as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (df_pend _ DWu1) as (PO0 & _ & PLE). rewrite (iv_lbs _ Iu1) in PLE.
      pose proof (bi_flush_noop u1 (dx_biv _ Xu1)) as NB.
      pose proof (flush_pending_DREL W C B bnd ms pm u1 u2 R Iu1 Iu2 HW Hb HS HH PO0 HP (or_intror NB) ltac:(rewrite NB; lia)) as (Df & Jf1 & Jf2 & _).
      destruct (ST_flush_pending c0 s01 HC0 u1 HSu1) as (HSf1 & _ & Hor1 & _).
      destruct (ST_flush_pending c0 s02 HC0 u2 HSu2) as (HSf2 & _).
      set (f1 := flush_pending u1) in *. set (f2 := flush_pending u2) in *. clearbody f1 f2.
      pose proof (DREL_clean _ _ Df) as ECf. eqc_fields ECf.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f1)) 0) as [Ea|Ea]; cbn [negb].
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Df|apply INV_set_last_flush; exact Jf1|apply INV_set_last_flush; exact Jf2].
      + assert (Hpf : ds_pending f1 = 0) by (destruct Hor1 as [X|X]; [exact X|exfalso; exact (Ea X)]).
        apply core_tail_rel; [exact HSf1|exact HSf2|exact Df|exact Jf1|exact Jf2|exact Hpf|exact Hfl].
  Qed.
End Core.

Lemma cstrm_of_call_avail_in zc : cs_avail_in (cstrm_of_call zc) = zlength (zc_input zc).
Proof. reflexivity. Qed.
Lemma cstrm_of_call_avail_out zc : cs_avail_out (cstrm_of_call zc) = zc_avail_out zc.
Proof. reflexivity. Qed.

Theorem deflate_m_rel : DEFLATE_M_REL.
Proof.
  intros s1 s2 zc flush (D & I1 & I2 & R1 & R2) Hzc Hfl.
  assert (Hfl' : flush = 0 \/ flush = 4) by (unfold Z_NO_FLUSH, Z_FINISH in Hfl; exact Hfl).
  pose proof (DR_deflate s1 zc flush (fst (deflate_m s1 zc flush)) (snd (deflate_m s1 zc flush)) R1 Hzc ltac:(lia) (surjective_pairing _)) as R1'.
  pose proof (DR_deflate s2 zc flush (fst (deflate_m s2 zc flush)) (snd (deflate_m s2 zc flush)) R2 Hzc ltac:(lia) (surjective_pairing _)) as R2'.
  revert R1' R2'. unfold deflate_m.
  set (c0 := cstrm_of_call zc).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (dreach_DD _ R1) as DD1. pose proof (dreach_DD _ R2) as DD2.
  assert (G1 : DC c0 (set_strm s1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm s2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm s1 c0) (set_strm s1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm s2 c0) (set_strm s2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm s1 s2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0) by (subst c0; rewrite cstrm_of_call_avail_out; destruct Hzc as (_ & Hao & _); lia).
  pose proof (INV_set_strm s1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm s2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel c0 (set_strm s1 c0) (set_strm s2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2)) flush HS1 HS2 Du Iu1 Iu2 Hfl') as (E & Dq & J1 & J2).
  destruct (deflate_core (set_strm s1 c0) flush) as [t1 rc1]. destruct (deflate_core (set_strm s2 c0) flush) as [t2 rc2].
  cbn [fst snd] in E, Dq, J1, J2 |- *. subst rc2. intros R1' R2'.
  split; [rewrite (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq) ltac:(reflexivity)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact R1'|exact R2'].
Qed.
