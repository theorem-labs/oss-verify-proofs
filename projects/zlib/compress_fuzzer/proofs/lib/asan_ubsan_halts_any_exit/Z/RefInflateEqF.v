(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqF.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeF1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeF2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateEqA1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateEqA2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateEqF () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast3ffs00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD3IEQC47Corelib4Init5Logic6eq_indI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_modeI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_dmaxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wnextI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_bitsI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7codeptr00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lencodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_saneC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_backC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_self_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_lensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_workC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_codesK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_checkI47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD;LIVE_lengthK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD;LIVE_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_offsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD:LIVE_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_extraC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD<LIVE_lenbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:is_lenbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD:LIVE_codesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7LENLENSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ncodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD9LIVE_nlenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_nlenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_ndistC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_haveC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7order_aC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8CODELENSI47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqD6tbl_eqK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState3LENI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fstep00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast9fast_tripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF4ffxoK47Corelib4Init5Logic2eq01I47Corelib4Init5Logic5False00I47Corelib7Numbers7BinNums8positive00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?RefInflateSafeD4COREK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5shl32C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF8okT_lensI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_atC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5zmaskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_opC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8code_valC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF9okT_distsC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib7Numbers7BinNums1N00C47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat3N2Z7inj_iffC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat3N2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF=wrap32_range'C56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF;fast_trip_cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_inputC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;ic_next_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState<ic_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5x_begC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_wsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_whaveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_wnextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_lmaskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_dmaskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6x_saneC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast8x_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateEqF1W".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma land_zmask_any : forall h n, 0 <= n < 32 -> Z.land h (zmask n) = h mod 2 ^ n.
Proof.
  intros h n Hn. rewrite zmask_pow2 by lia.
  replace (2 ^ n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. lia.
Qed.

Lemma land_zmask_range : forall h n, 0 <= n < 32 -> 0 <= Z.land h (zmask n) < 2 ^ n.
Proof. intros h n Hn. rewrite land_zmask_any by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

Lemma code_val_range : forall e, 0 <= code_val e <= 65535.
Proof.
  intros e. unfold code_val. split; [apply Z.land_nonneg; right; lia|].
  replace 65535 with (Z.ones 16) by reflexivity. rewrite Z.land_ones by lia.
  change (Z.ones 16) with (2 ^ 16 - 1). pose proof (Z.mod_pos_bound (Z.shiftr e 16) (2 ^ 16) ltac:(lia)). lia.
Qed.

Lemma wrap32_range' : forall z, 0 <= wrap32 z < 2 ^ 32.
Proof. intros z. apply wrap32_range. Qed.

Section FastCong.
  Variable x1 : ffx.
Variable x2 : ffx.
Variable s1 : inflate_state.
Variable s2 : inflate_state.

  Hypothesis EXin : x_input x2 = x_input x1.
  Hypothesis EXlast : x_last x2 = x_last x1.
  Hypothesis EXbeg : x_beg x2 = x_beg x1.
  Hypothesis EXend : x_end x2 = x_end x1.
  Hypothesis EXws : x_wsize x2 = x_wsize x1.
  Hypothesis EXwh : x_whave x2 = x_whave x1.
  Hypothesis EXwn : x_wnext x2 = x_wnext x1.
  Hypothesis EXlm : x_lmask x2 = x_lmask x1.
  Hypothesis EXdm : x_dmask x2 = x_dmask x1.
  Hypothesis EXsane : x_sane x2 = x_sane x1.
  Definition W (j : Z) : Prop := arr_get (x_window x2) j = arr_get (x_window x1) j.
  Hypothesis EW : forall j, 0 <= j < x_whave x1 -> W j.

  Hypothesis Xwh : 0 <= x_whave x1.
  Hypothesis Xwn : 0 <= x_wnext x1.
  Hypothesis Xws : 0 <= x_wsize x1 < 2 ^ 32.
  Hypothesis Xz : x_wsize x1 = 0 -> x_whave x1 = 0 /\ x_wnext x1 = 0.
  Hypothesis Xnz : x_wsize x1 <> 0 -> x_wnext x1 < x_wsize x1 /\ x_whave x1 <= x_wsize x1.
  Hypothesis Xfill : x_wsize x1 <> 0 -> x_whave x1 < x_wsize x1 -> x_wnext x1 = x_whave x1.
  Hypothesis Xsane : x_sane x1 = 1.

  Hypothesis EL : is_lencode s2 = is_lencode s1.
  Hypothesis ED : is_distcode s2 = is_distcode s1.
  Variable okL : Z -> Prop.
Variable okD : Z -> Prop.
  Hypothesis HL0 : forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i.
  Hypothesis HL1 : forall h, okL (Z.land h (x_lmask x1)).
  Hypothesis HL2 : forall i h, okL i ->
    let e := code_at s1 (is_lencode s1) i in
    code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okL (code_val e + Z.land h (zmask (code_op e))).
  Hypothesis HD0 : forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i.
  Hypothesis HD1 : forall h, okD (Z.land h (x_dmask x1)).
  Hypothesis HD2 : forall i h, okD i ->
    let e := code_at s1 (is_distcode s1) i in
    Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okD (code_val e + Z.land h (zmask (code_op e))).

  Lemma fpull_c : forall f, fpull x2 f = fpull x1 f.
  Proof. intros f. unfold fpull. rewrite EXin. reflexivity. Qed.

  Lemma fpull2_if_c : forall f, fpull2_if x2 f = fpull2_if x1 f.
  Proof. intros f. unfold fpull2_if. rewrite !fpull_c. reflexivity. Qed.

  Lemma cp1_c : forall f, (forall i, f_from f = FWin i -> W i) -> cp1 x2 f = cp1 x1 f.
  Proof.
    intros f Hw. unfold cp1. destruct (f_from f) as [i|i] eqn:Ef; [| reflexivity].
    rewrite (Hw i eq_refl). reflexivity.
  Qed.

  Lemma cp1_fields : forall x f,
    f_in (cp1 x f) = f_in f /\ f_out (cp1 x f) = f_out f + 1 /\ f_hold (cp1 x f) = f_hold f /\ f_bits (cp1 x f) = f_bits f
    /\ f_len (cp1 x f) = f_len f /\ f_dist (cp1 x f) = f_dist f /\ f_op (cp1 x f) = f_op f /\ f_from (cp1 x f) = from_succ (f_from f).
  Proof. intros x f. unfold cp1. destruct f; cbn. repeat split; reflexivity. Qed.

  Definition SRC (n : Z) (f : ffs) : Prop :=
    match f_from f with
    | FOut _ => True
    | FWin i => forall j, i <= j < i + n -> W j
    end.

  Lemma SRC_le : forall n m f, SRC n f -> m <= n -> SRC m f.
  Proof. intros n m f H Hm. unfold SRC in *. destruct (f_from f); [| exact I]. intros j Hj. apply H. lia. Qed.

  Lemma SRC_cp1 : forall n f, SRC n f -> 1 <= n -> cp1 x2 f = cp1 x1 f /\ SRC (n - 1) (cp1 x1 f).
  Proof.
    intros n f H Hn. pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & _ & _ & _ & Efr).
    unfold SRC in *. rewrite Efr. destruct (f_from f) as [i|i] eqn:Ef; cbn [from_succ].
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; injection E as <-; apply H; lia|]. intros j Hj. apply H. lia.
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; discriminate E | exact I].
  Qed.

  Lemma SRC_set_op : forall n f v, SRC n f -> SRC n (fset_op f v). Proof. intros n f v H. exact H. Qed.
  Lemma SRC_set_len : forall n f v, SRC n f -> SRC n (fset_len f v). Proof. intros n f v H. exact H. Qed.

  Lemma loopZ_cong_inv : forall {A} (P : A -> Prop) (b1 b2 : A -> bool * A),
    (forall a, P a -> b2 a = b1 a /\ (fst (b1 a) = true -> P (snd (b1 a)))) ->
    forall n a, P a -> loopZ n b2 a = loopZ n b1 a.
  Proof.
    intros A P b1 b2 H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite !loopZ_le0 by lia. reflexivity.
    - rewrite !(loopZ_step n) by lia. destruct (H a Pa) as [E HP]. rewrite E.
      destruct (b1 a) as [c a']. cbn [fst snd] in HP. destruct c; [| reflexivity]. apply IH; [lia | exact (HP eq_refl)].
  Qed.
  Lemma loopZ_inv : forall {A} (P : A -> Prop) (b : A -> bool * A),
    (forall a, P a -> P (snd (b a))) -> forall n a, P a -> P (loopZ n b a).
  Proof.
    intros A P b H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite loopZ_le0 by lia. exact Pa.
    - rewrite (loopZ_step n) by lia. pose proof (H a Pa) as HP. destruct (b a) as [c a']. cbn [snd] in HP.
      destruct c; [apply IH; [lia | exact HP] | exact HP].
  Qed.

  Lemma copy_op_c : forall f, 1 <= f_op f <= 2 ^ 32 -> SRC (f_op f) f -> copy_op x2 f = copy_op x1 f.
  Proof.
    intros f Hop HS. unfold copy_op.
    apply (loopZ_cong_inv (fun g => 1 <= f_op g <= 2 ^ 32 /\ SRC (f_op g) g)); [| exact (conj Hop HS)].
    intros a [Ha Sa]. destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1].
    pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & _ & _ & Eop & _).
    cbv beta zeta. rewrite E1. facc. rewrite Eop. rewrite wrap32_id by lia.
    split; [reflexivity|]. cbn [fst snd]. intros Hc.
    destruct (Z.eqb_spec (f_op a - 1) 0) as [Z0|Z0]; [discriminate Hc|].
    split; [facc; lia | apply SRC_set_op; facc; exact S1].
  Qed.

  Definition W3 (g : ffs) : Prop := 0 <= f_len g < 2 ^ 32 /\ SRC (f_len g) g.
  Lemma copy_while3_c : forall f, W3 f -> copy_while3 x2 f = copy_while3 x1 f /\ W3 (copy_while3 x1 f).
  Proof.
    intros f Hf. unfold copy_while3.
    assert (STEP : forall a, W3 a ->
      (if 2 <? f_len a then let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      = (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      /\ W3 (snd (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a)))).
    { intros a [Ha Sa]. destruct (Z.ltb_spec 2 (f_len a)) as [L|L]; [| split; [reflexivity | exact (conj Ha Sa)]].
      destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1]. pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & El1 & _).
      destruct (SRC_cp1 _ (cp1 x1 a) S1 ltac:(lia)) as [E2 S2]. pose proof (cp1_fields x1 (cp1 x1 a)) as (_ & _ & _ & _ & El2 & _).
      destruct (SRC_cp1 _ (cp1 x1 (cp1 x1 a)) S2 ltac:(lia)) as [E3 S3]. pose proof (cp1_fields x1 (cp1 x1 (cp1 x1 a))) as (_ & _ & _ & _ & El3 & _).
      cbv beta zeta. rewrite E1, E2, E3. rewrite El3, El2, El1. rewrite wrap32_id by lia.
      split; [reflexivity|]. cbn [snd]. split; [facc; lia | apply SRC_set_len; facc; eapply SRC_le; [exact S3 | lia]]. }
    split.
    - apply (loopZ_cong_inv W3); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv W3); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  Lemma copy_tail_c : forall f, 0 <= f_len f -> SRC (f_len f) f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f Hlen HS. unfold copy_tail.
    destruct (Z.eqb_spec (f_len f) 0) as [Z0|Z0]; cbn [negb]; [reflexivity|].
    destruct (SRC_cp1 _ f HS ltac:(lia)) as [E1 HS1]. rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _). rewrite El1.
    destruct (Z.ltb_spec 1 (f_len f)) as [L|L]; [| reflexivity].
    destruct (SRC_cp1 _ (cp1 x1 f) HS1 ltac:(lia)) as [E2 _]. exact E2.
  Qed.

  Definition OUTSRC (g : ffs) : Prop := exists i, f_from g = FOut i.
  Lemma f_from_set_len : forall g v, f_from (fset_len g v) = f_from g. Proof. intros g v; destruct g; reflexivity. Qed.
  Lemma cp1_out_c : forall g, OUTSRC g -> cp1 x2 g = cp1 x1 g /\ OUTSRC (cp1 x1 g).
  Proof.
    intros g [i Hg]. split; [apply cp1_c; intros i' E; rewrite Hg in E; discriminate E|].
    pose proof (cp1_fields x1 g) as (_ & _ & _ & _ & _ & _ & _ & Efr). exists (i + 1). rewrite Efr, Hg. reflexivity.
  Qed.
  Lemma copy_do3_c : forall f, OUTSRC f -> copy_do3 x2 f = copy_do3 x1 f /\ OUTSRC (copy_do3 x1 f).
  Proof.
    intros f Hf. unfold copy_do3.
    assert (STEP : forall a, OUTSRC a ->
      (let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      = (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      /\ OUTSRC (snd (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a')))).
    { intros a Ha. destruct (cp1_out_c a Ha) as [E1 O1]. destruct (cp1_out_c _ O1) as [E2 O2]. destruct (cp1_out_c _ O2) as [E3 O3].
      cbv beta zeta. rewrite E1, E2, E3. split; [reflexivity|]. cbn [snd]. destruct O3 as [i Hi]. exists i. rewrite f_from_set_len. exact Hi. }
    split.
    - apply (loopZ_cong_inv OUTSRC); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv OUTSRC); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  Lemma copy_tail_out_c : forall f, OUTSRC f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f [i Hi]. unfold copy_tail.
    destruct (negb (f_len f =? 0)); [| reflexivity].
    assert (E1 : cp1 x2 f = cp1 x1 f) by (apply cp1_c; intros i' E; rewrite Hi in E; discriminate E). rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _ & _ & Efr). rewrite El1.
    destruct (1 <? f_len f); [| reflexivity].
    apply cp1_c. intros i' E. rewrite Efr, Hi in E. discriminate E.
  Qed.

  Lemma out_copy_c : forall f, out_copy x2 f = out_copy x1 f.
  Proof.
    intros f. unfold out_copy.
    destruct (copy_do3_c (fset_from f (FOut (f_out f - f_dist f))) ltac:(eexists; reflexivity)) as [E O].
    rewrite E. apply copy_tail_out_c. exact O.
  Qed.

  Lemma dist_tailcopy_c : forall f, 0 <= f_len f < 2 ^ 32 -> SRC (f_len f) f -> dist_tailcopy x2 f = dist_tailcopy x1 f.
  Proof.
    intros f Hlen HS. unfold dist_tailcopy.
    destruct (copy_while3_c f (conj Hlen HS)) as [E [Hl HS']]. rewrite E. apply copy_tail_c; [lia | exact HS'].
  Qed.

  Lemma win_place_c : forall f, 1 <= f_op f <= x_whave x1 -> 0 <= f_len f < 2 ^ 32 ->
    win_place x2 f = win_place x1 f
    /\ 0 <= f_len (win_place x1 f) <= f_len f /\ SRC (f_len (win_place x1 f)) (win_place x1 f).
  Proof.
    intros f Hop Hlen.
    assert (Hnz : x_wsize x1 <> 0) by (intros Z0; destruct (Xz Z0); lia).
    destruct (Xnz Hnz) as [Hwn Hwh].
    assert (CPW : forall g i, f_from g = FWin i -> 1 <= f_op g <= 2 ^ 32 -> 0 <= i -> i + f_op g <= x_whave x1 ->
              copy_op x2 g = copy_op x1 g).
    { intros g i Hg Hog Hi Hiw. apply copy_op_c; [exact Hog|]. unfold SRC. rewrite Hg. intros j Hj. apply EW. lia. }
    assert (KL : forall g, 1 <= f_op g < 2 ^ 32 -> f_len (copy_op x1 g) = f_len g /\ f_dist (copy_op x1 g) = f_dist g).
    { intros g Hg. rewrite copy_op_cpn by exact Hg. facc.
      destruct (cpn_keep x1 (Z.to_nat (f_op g)) g) as (_ & _ & _ & K4 & K5 & _). rewrite K4, K5. split; reflexivity. }
    unfold win_place. rewrite EXwn, EXws.
    destruct (Z.eqb_spec (x_wnext x1) 0) as [W0|W0].
    -
      assert (Hfull : x_whave x1 = x_wsize x1)
        by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
      facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
      + rewrite (wrap32_id (f_len f - f_op f)) by lia.
        set (f1 := fset_len (fset_from f (FWin (x_wsize x1 - f_op f))) (f_len f - f_op f)).
        rewrite (CPW f1 (x_wsize x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
        split; [reflexivity|]. facc.
        destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
        split; [lia|]. unfold SRC. facc. exact I.
      + split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
    - destruct (Z.ltb_spec (x_wnext x1) (f_op f)) as [C1|C1].
      +
        assert (Hfull : x_whave x1 = x_wsize x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. rewrite (wrap32_id (f_op f - x_wnext x1)) by lia.
        destruct (Z.ltb_spec (f_op f - x_wnext x1) (f_len f)) as [C2|C2].
        * rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1))) by lia.
          set (f1 := fset_len (fset_op (fset_from f (FWin (x_wsize x1 + x_wnext x1 - f_op f))) (f_op f - x_wnext x1)) (f_len f - (f_op f - x_wnext x1))).
          rewrite (CPW f1 (x_wsize x1 + x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5].
          set (f2 := copy_op x1 f1) in *. facc. rewrite ?K4, ?K5.
          replace (f_len f1) with (f_len f - (f_op f - x_wnext x1)) by reflexivity.
          destruct (Z.ltb_spec (x_wnext x1) (f_len f - (f_op f - x_wnext x1))) as [C3|C3].
          -- rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1) - x_wnext x1)) by lia.
             set (f3 := fset_len (fset_op (fset_from f2 (FWin 0)) (x_wnext x1)) (f_len f - (f_op f - x_wnext x1) - x_wnext x1)).
             rewrite (CPW f3 0) by (subst f3; facc; first [reflexivity | lia]).
             split; [reflexivity|]. facc.
             destruct (KL f3 ltac:(subst f3; facc; lia)) as [K4' K5']. rewrite K4'. subst f3. facc.
             split; [lia|]. unfold SRC. facc. exact I.
          -- split; [reflexivity|]. facc. rewrite K4. subst f1. facc. split; [lia|].
             unfold SRC. facc. intros j Hj. apply EW. lia.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
      +
        assert (Hwnh : x_wnext x1 <= x_whave x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
        * rewrite (wrap32_id (f_len f - f_op f)) by lia.
          set (f1 := fset_len (fset_from f (FWin (x_wnext x1 - f_op f))) (f_len f - f_op f)).
          rewrite (CPW f1 (x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          split; [reflexivity|]. facc.
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
          split; [lia|]. unfold SRC. facc. exact I.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
  Qed.

  Lemma fdrop_fields : forall f c,
    f_in (fdrop f c) = f_in f /\ f_out (fdrop f c) = f_out f /\ f_len (fdrop f c) = f_len f /\ f_dist (fdrop f c) = f_dist f
    /\ f_op (fdrop f c) = f_op f /\ f_from (fdrop f c) = f_from f /\ f_ob (fdrop f c) = f_ob f.
  Proof. intros f c. unfold fdrop. destruct f; cbn. repeat split; reflexivity. Qed.
  Lemma fpull_fields : forall x f,
    f_out (fpull x f) = f_out f /\ f_len (fpull x f) = f_len f /\ f_dist (fpull x f) = f_dist f
    /\ f_op (fpull x f) = f_op f /\ f_from (fpull x f) = f_from f /\ f_ob (fpull x f) = f_ob f.
  Proof. intros x f. unfold fpull. destruct f; cbn. repeat split; reflexivity. Qed.

  Lemma len_extra_c : forall op f, len_extra x2 op f = len_extra x1 op f.
  Proof. intros op f. unfold len_extra. rewrite !fpull_c. reflexivity. Qed.

  Lemma len_extra_len : forall op f, 0 <= f_len f < 2 ^ 32 -> 0 <= f_len (len_extra x1 op f) < 2 ^ 32.
  Proof.
    intros op f H. unfold len_extra. destruct (negb (op =? 0)); [| exact H]. cbv zeta.
    pose proof (fdrop_fields (fset_len (if f_bits f <? op then fpull x1 f else f)
                 (wrap32 (f_len (if f_bits f <? op then fpull x1 f else f) + Z.land (wrap32 (f_hold (if f_bits f <? op then fpull x1 f else f))) (zmask op)))) op) as (_ & _ & L & _).
    rewrite L. facc. apply wrap32_range'.
  Qed.

  Lemma fpull2_if_len : forall f, f_len (fpull2_if x1 f) = f_len f.
  Proof.
    intros f. unfold fpull2_if. destruct (f_bits f <? 15); [| reflexivity].
    pose proof (fpull_fields x1 f) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 f)) as (_ & L2 & _). rewrite L2. exact L1.
  Qed.

  Lemma refill2_len : forall (c1 c2 : bool) fd,
    f_len (if c1 then if c2 then fpull x1 (fpull x1 fd) else fpull x1 fd else fd) = f_len fd.
  Proof.
    intros c1 c2 fd. destruct c1; [| reflexivity].
    pose proof (fpull_fields x1 fd) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 fd)) as (_ & L2 & _).
    destruct c2; [rewrite L2|]; exact L1.
  Qed.

  Lemma dist_base_c : forall F, 0 <= f_len F < 2 ^ 32 -> 0 <= f_dist F < 2 ^ 32 ->
    (if wrap32 (f_out F - x_beg x1) <? f_dist F
     then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
          then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
          else FCont (dist_tailcopy x2 (win_place x2 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
     else FCont (out_copy x2 F))
    = (if wrap32 (f_out F - x_beg x1) <? f_dist F
       then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
            then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
            else FCont (dist_tailcopy x1 (win_place x1 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
       else FCont (out_copy x1 F)).
  Proof.
    intros F Hlen Hdist.
    pose proof (wrap32_range' (f_out F - x_beg x1)) as Rz. set (z := wrap32 (f_out F - x_beg x1)) in *. clearbody z.
    destruct (Z.ltb_spec z (f_dist F)) as [C|C]; [| rewrite out_copy_c; reflexivity].
    rewrite (wrap32_id (f_dist F - z)) by lia.
    rewrite Xsane. change (negb (1 =? 0)) with true. rewrite andb_true_r.
    destruct (Z.ltb_spec (x_whave x1) (f_dist F - z)) as [D|D]; [reflexivity|]. f_equal.
    set (G := fset_op F (f_dist F - z)).
    destruct (win_place_c G ltac:(subst G; facc; lia) ltac:(subst G; facc; exact Hlen)) as [E [L S]].
    rewrite E. apply dist_tailcopy_c; [| exact S]. subst G. facc. cbn [f_len fset_op] in L. lia.
  Qed.

  Lemma dodist_c : forall k here i f,
    okD i -> here = code_at s1 (is_distcode s1) i -> 0 <= f_len f < 2 ^ 32 ->
    dodist k x2 s2 here f = dodist k x1 s1 here f.
  Proof.
    induction k as [|k IH]; intros here i f Hi Eh Hlen; [reflexivity|].
    rewrite !dodist_S. cbv zeta. rewrite ED, EXbeg, EXwh, EXsane, !fpull_c.
    destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:B16.
    -
      match goal with |- context [out_copy x2 ?F] => apply (dist_base_c F) end.
      + cbn [f_len fdrop fset_dist fset_bits fset_hold]. rewrite refill2_len. cbn [f_len fset_dist fdrop fset_bits fset_hold]. exact Hlen.
      + cbn [f_dist fdrop fset_dist fset_bits fset_hold]. apply wrap32_range'.
    - destruct (Z.land (code_op here) 64 =? 0) eqn:B64; [| reflexivity].
      apply Bool.negb_false_iff in B16. apply Z.eqb_eq in B16. apply Z.eqb_eq in B64.
      assert (Hi' : okD (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))).
      { rewrite Eh. apply (HD2 i); [exact Hi | rewrite <- Eh; exact B16 | rewrite <- Eh; exact B64]. }
      rewrite (HD0 _ Hi'). apply (IH _ _ _ Hi' eq_refl).
      pose proof (fdrop_fields f (code_bits here)) as (_ & _ & L & _). rewrite L. exact Hlen.
  Qed.

  Lemma len_base_c : forall F, 0 <= f_len F < 2 ^ 32 ->
    dodist 4 x2 s2 (code_at s2 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F
    = dodist 4 x1 s1 (code_at s1 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F.
  Proof.
    intros F Hlen. rewrite (HD0 _ (HD1 (f_hold F))). apply (dodist_c 4 _ (Z.land (f_hold F) (x_dmask x1))); [apply HD1 | reflexivity | exact Hlen].
  Qed.

  Lemma dolen_c : forall k here i f,
    okL i -> here = code_at s1 (is_lencode s1) i ->
    dolen k x2 s2 here f = dolen k x1 s1 here f.
  Proof.
    induction k as [|k IH]; intros here i f Hi Eh; [reflexivity|].
    rewrite !dolen_S. cbv zeta. rewrite EL, ED, EXdm, !len_extra_c, !fpull2_if_c.
    destruct (code_op here =? 0) eqn:B0; [reflexivity|].
    destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:B16.
    - apply len_base_c. rewrite fpull2_if_len. apply len_extra_len. facc. apply (conj (proj1 (code_val_range here))). pose proof (code_val_range here). lia.
    - destruct (Z.land (code_op here) 64 =? 0) eqn:B64; [| reflexivity].
      apply Z.eqb_neq in B0. apply Bool.negb_false_iff in B16. apply Z.eqb_eq in B16. apply Z.eqb_eq in B64.
      assert (Hi' : okL (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))).
      { rewrite Eh. apply (HL2 i); [exact Hi | rewrite <- Eh; exact B0 | rewrite <- Eh; exact B16 | rewrite <- Eh; exact B64]. }
      rewrite (HL0 _ Hi'). exact (IH _ _ _ Hi' eq_refl).
  Qed.

  Theorem fast_trip_c : forall f, fast_trip x2 s2 f = fast_trip x1 s1 f.
  Proof.
    intros f. unfold fast_trip. rewrite fpull2_if_c, EL, EXlm.
    rewrite (HL0 _ (HL1 _)). exact (dolen_c 4 _ _ _ (HL1 _) eq_refl).
  Qed.
End FastCong.

Definition ffxo (s : inflate_state) (c : icall) (r : iregs) : ffx :=
  mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
       (ic_next_out c - wrap32 (ir_out r - ic_avail_out c))
       (ic_next_out c + wrap32 (ic_avail_out c - 257))
       (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition ff0o (s : inflate_state) (c : icall) : ffs :=
  mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c).
Definition ff_stepo (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition ff_loopo (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80) (ff_stepo (ffxo s c r) s) (fun f => (f, None)) (ff0o s c).
Definition ff_fino (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition ff_posto (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Lemma inflate_fast_eqo : forall s c r,
  inflate_fast (mkW s c r) = let '(f, mm) := ff_loopo s c r in ff_posto s c r (ffxo s c r) (ff_fino f) mm.
Proof. intros. reflexivity. Qed.

Lemma land64_96 : Z.land 96 64 <> 0. Proof. discriminate. Qed.
Lemma land64_203 : Z.land 203 64 <> 0. Proof. discriminate. Qed.
Lemma land64_77 : Z.land 77 64 <> 0. Proof. discriminate. Qed.

Lemma okT_lens : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) LENS (is_lencode s1) (is_lenbits s1) ->
  exists okL : Z -> Prop,
    (forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i)
    /\ (forall h, okL (Z.land h (zmask (is_lenbits s1))))
    /\ (forall i h, okL i -> let e := code_at s1 (is_lencode s1) i in
          code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okL (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_lencode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_lenbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B0 B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (lens_sym_cases sy Hsy) as SC. destruct (sym_entry LENS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B0, B16, B64. clear Hop Hval.
        destruct SC as [[O1 _]|[[O1 _]|[(O1 & _)|[O1|O1]]]].
        -- exact (B0 O1).
        -- rewrite O1 in B64. exact (land64_96 B64).
        -- destruct (len_op_facts _ O1) as (_ & _ & _ & F4 & _). exact (F4 B16).
        -- rewrite O1 in B64. exact (land64_203 B64).
        -- rewrite O1 in B64. exact (land64_77 B64).
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.

Lemma okT_dists : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) DISTS (is_distcode s1) (is_distbits s1) ->
  exists okD : Z -> Prop,
    (forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i)
    /\ (forall h, okD (Z.land h (zmask (is_distbits s1))))
    /\ (forall i h, okD i -> let e := code_at s1 (is_distcode s1) i in
          Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okD (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_distcode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_distbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (dists_sym_cases sy Hsy) as SC. destruct (sym_entry DISTS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B16, B64. clear Hop Hval.
        destruct SC as [(O1 & _)|[O1 _]]; [destruct (dist_op_facts _ O1) as (_ & _ & _ & F4); exact (F4 B16) | rewrite O1 in B64; discriminate B64].
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.

Section Inst.
  Variable s1 : inflate_state.
Variable s2 : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HC : CORE s1.
  Hypothesis E : is_mode s1 = LEN.
  Hypothesis HQ : IEQ s1 s2.

  Lemma fast_trip_inst : forall f, fast_trip (ffxo s2 c r) s2 f = fast_trip (ffxo s1 c r) s1 f.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateEqF ()) [] "p%1p%2p%3p%4p%5p'2p'3g0000p,2HQg001Jp,2s1p,2s2O2g002dS10g003@S11g003^S12p,2s1O1Q11g005;S13Q13g005VS14Q11Q12p,2s2O1f0O3Q13Q14Q11g0060S15p,2s2O1Q15p,2s1O1O3S16Q13Q14Q11g007MS17p,2s2O1Q17p,2s1O1O3S18Q13Q14Q11g008jS19p,2s2O1Q19p,2s1O1O3S1:Q13Q14Q11g00:KS1;p,2s2O1Q1;p,2s1O1O3S1<Q13Q14Q11g00;iS1=p,2s2O1Q1=p,2s1O1O3S1>Q13Q14Q11g00=FS1?p,2s2O1Q1?p,2s1O1O3S1@Q13Q14Q11g00>dS1Ap,2s2O1Q1Ap,2s1O1O3S1BQ13Q14Q11g00@AS1Cp,2s2O1Q1Cp,2s1O1O3S1DQ13Q14Q11g00A_S1Ep,2s2O1Q1Ep,2s1O1O3S1FQ13Q14Q11g00C=S1Gp,2s2O1Q1Gp,2s1O1O3S1HQ13Q14Q11g00D[S1Ip,2s2O1Q1Ip,2s1O1O3S1JQ13Q14g00F9S1Kg00F[S1LO1g00GmS1Mp,2s2O1Q1Mp,2s1O1O3S1NQ13Q14Q11g00IPS1Op,2s2O1Q1Op,2s1O1O3S1PQ13Q14Q11g00JmS1Qp,2s2O1Q1Qp,2s1O1O3S1RQ13Q14g00LJS1Sg00MiS1Tp,2s2O1Q1Tp,2s1O1O3S1UQ13Q14Q1Sg00OIS1Vp,2s2O1Q1Vp,2s1O1O3S1WQ13Q14Q11g00PjS1Xp,2s2O1Q1Xp,2s1O1O3S1YQ13Q14Q11g00RGS1Zp,2s2O1Q1Zp,2s1O1O3S1[Q13Q14Q11g00SdS1\p,2s2O1Q1\p,2s1O1O3S1]Q13Q14Q1Lg00UAS1^p,2s2O1Q1^p,2s1O1O3S1_Q13Q14Q11g00VbS1`Q11g00X9S1ap,2s2O1O2Q1`Q11Q1ap,2s1O1O2S1bO3S1cQ13Q14Q11Q1`Q11g00YXS1dp,2s2O1O2Q1`Q11Q1dp,2s1O1O2S1eO3S1fQ13Q14Q11Q1`Q11g00[5S1gp,2s2O1O2Q1`Q11Q1gp,2s1O1O2S1hO3S1iQ14Q11Q1`Q11g00\RS1jp,2s2O1O2Q1`Q11Q1jp,2s1O1O2S1kO3S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2Q13Q14Q11Q1;p,2s1O1g00^0S25O3S26Q14Q11g00^NS27p,2s2O1Q27p,2s1O1O3S28pB1000S29Q13Q14g00_lS2:g00`LS2;f0O1g00anS2<O3Q14Q11g00bNS2=p,2s2O1Q2=p,2s1O1O3S2>pB1000Q13Q14Q2:g00cmS2?f0O1Q2<O3Q14Q11g00eOS2@p,2s2O1Q2@p,2s1O1O3S2ApB1000Q13Q14Q2:g00fnS2Bf0O1Q2<O3Q14Q11g00hOS2Cp,2s2O1Q2Cp,2s1O1O3S2DpB1000Q13Q14Q2:g00imS2Ef0O1Q2<O3Q14Q11g00kPS2Fp,2s2O1Q2Fp,2s1O1O3S2GpB1000Q13Q14Q2:g00m0S2Hf0O1Q2<O3S2IQ14Q11g00nQS2Jp,2s2O1Q2Jp,2s1O1O3S2KpB1000Q13Q14Q11f0g0102S2LO3S2MQ14Q11g011OS2Np,2s2O1Q2Np,2s1O1O3S2OpB1000Q13Q14Q2:g012mS2Pf0O1Q2<O3Q13Q14Q11g014MS2Qp,2s2O1Q2Qp,2s1O1O3Q13Q14Q11g015jS2Rp,2s2O1Q2Rp,2s1O1O3Q14Q11g017HS2Sp,2s2O1Q2Sp,2s1O1O3O2O2S2TpB1000Q13Q11Q13g018eS2UQ25f0O2S2Vg019AS2Wf0Q1Gp,2s1O1O2O2S2XQ14Q11g019]S2YQ11Q1ap,2s2O1f1O3Q2YQ11Q1ap,2s1O1f1O3O3pB1000i201ipB1120S2ZQ13Q2MQ11Q13Q2VQ2Wf0Q2Sp,2s1O1O2O2S2[Q14Q11Q2YQ11Q1dp,2s2O1Q2YQ11g01;4f1O3S2\O3Q2YQ11Q1dp,2s1O1Q2\O3O3pB1000i211kpB1121S2]pB1000Q13Q14Q11f0g01<QS2^O3S2_Q11g01=oQ13Q2VQ2Wf0g01>IS2`g01>gS2aQ2ag01?LS2bQ2bg01@1S2cO1O1S2dO1S2eO1O1O2O2Q2[O2Q14Q11Q2YQ11Q1dp,2s2O1f1O3Q2YQ11Q1dp,2s1O1f1O3O3pB1000pB1120S2fpB1000Q13Q2_g01@VS2gQ1jp,2s1O1Q1jp,2s2O1g01B3Q1Tp,2s1O1Q2Fp,2s1O1O5S2hpB1000Q2IQ13Q2gQ1jp,2s1O1Q1jp,2s2O1g01CSQ1Tp,2s1O1Q2Fp,2s1O1O5S2iQ2gQ1jp,2s1O1Q1jp,2s2O1g01E3Q1Vp,2s1O1Q2Jp,2s1O1O5S2jO2S2kpB1000O2O2O2O2O2O2O2O2O2O2O2O2O2i221zpB0122p,2HQg01FSS2lp,1EO6Q13Q13Q14Q11Q12p,2s2O1Q2lO3S2mQ24O2S2nQ13Q29Q13Q14Q2:Q2;Q2lO1Q2<O3Q2>pB1000S2oQ13Q14Q2:Q2?Q2lO1Q2<O3Q2ApB1000S2pQ13Q14Q2:Q2BQ2lO1Q2<O3Q2DpB1000S2qQ13Q14Q2:Q2EQ2lO1Q2<O3Q2GpB1000S2rQ13Q14Q2:Q2HQ2lO1Q2<O3S2sQ2KpB1000S2tQ13Q14Q11Q2lQ2LO3S2uQ2OpB1000S2vQ13Q14Q2:Q2PQ2lO1Q2<O3Q2TpB1000S2wQ13Q2ZQ13Q2uQ2]pB1000S2xQ13Q14Q11Q2lQ2^O3S2yQ2fpB1000S2zQ13Q2yQ2hpB1000S2{Q2sQ2kpB1000S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:f0Q3:Q13Q2nQ39Q14g01GlS3;g01IHS3<g01JfS3=p,2s2p,1cp,1rO3S3>p,2s2f4O3Q3<Q3=p,2s1p,1cp,1rO3S3?p,2s1f4O3O3f0Q2nQ13Q2mQ24Q39Q14Q3;Q3<Q3>p,2s2f8O3Q3<Q3?p,2s1f8O3O3pB1000f0Q2mQ24Q13Q16Q23Q39Q14Q3;Q3<Q3>p,2s2f<O3Q3<Q3?p,2s1f<O3O3pB1000f0Q16Q23Q13Q18Q22Q39Q14Q3;Q3<Q3>p,2s2f@O3Q3<Q3?p,2s1f@O3O3pB1000f0Q18Q22Q13Q1:Q21Q39Q14Q3;Q3<Q3>p,2s2fDO3Q3<Q3?p,2s1fDO3O3pB1000f0Q1:Q21Q13Q1<Q20Q39Q14Q3;Q3<Q3>p,2s2fHO3Q3<Q3?p,2s1fHO3O3pB1000f0Q1<Q20Q13Q1>Q1~Q39Q14Q3;Q3<Q3>p,2s2fLO3Q3<Q3?p,2s1fLO3O3pB1000f0Q1>Q1~Q13Q1@Q1}Q39Q14Q3;Q3<Q3>p,2s2fPO3Q3<Q3?p,2s1fPO3O3pB1000f0Q1@Q1}Q13Q1BQ1|Q39Q14Q3;Q3<Q3>p,2s2fTO3Q3<Q3?p,2s1fTO3O3pB1000f0Q1BQ1|Q13Q1DQ1{Q39Q14Q3;Q3<Q3>p,2s2fXO3Q3<Q3?p,2s1fXO3O3pB1000f0Q1DQ1{Q13Q1FQ1zQ39Q14Q3;Q3<Q3>p,2s2f\O3Q3<Q3?p,2s1f\O3O3pB1000f0Q1FQ1zQ13Q1HQ1yQ39Q14Q3;Q3<Q3>p,2s2f`O3Q3<Q3?p,2s1f`O3O3pB1000f0Q1HQ1yQ13Q1JQ1xQ39Q14Q3;Q3<Q3>p,2s2fdO3Q3<Q3?p,2s1fdO3O3pB1000f0Q1JQ1xQ13Q1NQ1wQ39Q14Q3;Q3<Q3>p,2s2fhO3Q3<Q3?p,2s1fhO3O3pB1000f0Q1NQ1wQ13Q1PQ1vQ39Q14Q3;Q3<Q3>p,2s2flO3Q3<Q3?p,2s1flO3O3pB1000f0Q1PQ1vQ13Q1RQ1uQ39Q14Q3;Q3<Q3>p,2s2fpO3Q3<Q3?p,2s1fpO3O3pB1000f0Q1RQ1uQ13Q1UQ1tQ39Q14Q3;Q3<Q3>p,2s2ftO3Q3<Q3?p,2s1ftO3O3pB1000f0Q1UQ1tQ13Q1WQ1sQ39Q14Q3;Q3<Q3>p,2s2fxO3Q3<Q3?p,2s1fxO3O3pB1000f0Q1WQ1sQ13Q1YQ1rQ39Q14Q3;Q3<Q3>p,2s2f|O3Q3<Q3?p,2s1f|O3O3pB1000f0Q1YQ1rQ13Q1[Q1qQ39Q14Q3;Q3<Q3>p,2s2p+01AO3Q3<Q3?p,2s1p+01AO3O3pB1000f0Q1[Q1qQ13Q1]Q1pQ39Q14Q3;Q3<Q3>p,2s2p+01EO3Q3<Q3?p,2s1p+01EO3O3pB1000f0Q1]Q1pQ13Q1_Q1oQ39Q14Q3;Q3<Q3>p,2s2p+01IO3Q3<Q3?p,2s1p+01IO3O3pB1000f0Q1_Q1oQ13Q1cQ1nQ39Q14Q3;Q3<Q3>p,2s2p+01MO3Q3<Q3?p,2s1p+01MO3O3pB1000f0Q1cQ1nQ13Q1fQ1mQ39Q14Q3;Q3<Q3>p,2s2p+01QO3Q3<Q3?p,2s1p+01QO3O3pB1000f0Q1fQ1mQ13Q1iQ1lQ39Q14Q3;Q3<Q3>p,2s2p+01UO3Q3<Q3?p,2s1p+01UO3O3pB1000f0Q1iQ1lQ39Q13Q29Q38Q14Q3;Q3<Q3>p,2s2p+01YO3Q3<Q3?p,2s1p+01YO3O3f0Q29Q38Q13Q2oQ37Q14Q3;Q3<Q3>p,2s2p+01]O3Q3<Q3?p,2s1p+01]O3O3f0Q2oQ37Q13Q2pQ36Q14Q3;Q3<Q3>p,2s2p+01aO3Q3<Q3?p,2s1p+01aO3O3f0Q2pQ36Q13Q2qQ35Q14Q3;Q3<Q3>p,2s2p+01eO3Q3<Q3?p,2s1p+01eO3O3f0Q2qQ35Q13Q2rQ34Q14Q3;Q3<Q3>p,2s2p+01iO3Q3<Q3?p,2s1p+01iO3O3f0Q2rQ34Q13Q2tQ33Q14Q3;Q3<Q3>p,2s2p+01mO3Q3<Q3?p,2s1p+01mO3O3f0Q2tQ33Q13Q2vQ32Q14Q3;Q3<Q3>p,2s2p+021O3Q3<Q3?p,2s1p+021O3O3f0Q2vQ32Q13Q2wQ31Q14Q3;Q3<Q3>p,2s2p+025O3Q3<Q3?p,2s1p+025O3O3f0Q2wQ31Q13Q2ZQ30Q14Q3;Q3<Q3>p,2s2p+029O3Q3<Q3?p,2s1p+029O3O3f0Q2ZQ30Q13Q2xQ2~Q14Q3;Q3<Q3>p,2s2p+02=O3Q3<Q3?p,2s1p+02=O3O3f0Q2xQ2~Q13Q2zQ2}Q14Q3;Q3<Q3>p,2s2p+02AO3Q3<Q3?p,2s1p+02AO3O3f0Q2zQ2}Q13Q2{Q2|Q14Q3;Q3<Q3>p,2s2p+02EO3Q3<Q3?p,2s1p+02EO3O3f0Q2{Q2|fMg01LAS3@Q2:Q2<O2S3AO1Q2GfJQ3AO1Q2KQ14Q11Q2`Q2bQ2bQ2bQ2aQ2bQ2bQ2aQ2bQ2aQ2aQ2aQ2aQ2aQ2cO1O1O1O1O1O1O1O1O1S3BO1O1O1O1O1S3CQ2`Q2aQ2bQ2aQ2bQ3BO1O1S3DO1O1O1S3EO3S3FQ10Q11Q3CQ11Q11p-0f0g01L[S3Gg01M8S3Hp-0f0Q3Gg01M]S3IQ3Gi231pn011230003100001000000S3JQ3Gn011220003001012310123i241epB0124g01N9S3KQ3Ef0O6Q3Gg01NUQ3Gf0O2S3Li252H0pB2125i261HpB0126g01O4S3MQ3FO1S3NeS3OQ3NQ3OQ3NQ14Q11Q3CQ2`Q2bQ2aQ3DO1O1O1S3PO3S3QQ10Q11Q3CQ11Q11p-0f0Q3GQ3Hp-0f0Q3GQ3JQ3Gn011230003101231012300Q3Gn011220003001012310123pB0124Q3KQ3Pf0O6Q3GQ3LpB2125pB0126Q3MQ3QO1S3ReS3SQ3RQ3SQ3Rf6Q3AO1Q2kQ13Q2iQ2jQ14Q3;Q3<Q3>p,2s2p+02PO3Q3<Q3?p,2s1p+02PO3O3f0Q2iQ2jp,2HCg01OMp,2s1O1Q13Q14Q1KQ1LO1Q1Mp,2s1O1g01PjS3TQ1LO1O3S3UQ14Q11Q1Ep,2s1O1Q25O3S3VpB1000S3WQ13Q3MQ3UO1Q13Q14Q11Q1bg01QLQ2`Q2cO1Q1Cp,2s1O1O2S3XO3Q3MQ14Q11Q1Cp,2s1O1Q25O3S3YO1O2pB1000S3ZQ13Q3MQ3VO1S3[Q14Q11Q1Ep,2s1O1Q3XO3pB1000S3\Q13Q2UQ25Q1Gp,2s1O1O2S3]Q13Q2UQ25Q1Ip,2s1O1O2S3^Q13Q3VQ13Q14Q11Q1Gp,2s1O1Q25O3Q14Q11Q1Ip,2s1O1Q25O3O2pB1000S3_Q13Q3[Q13Q2WQ1Ip,2s1O1Q1Ep,2s1O1O2Q2UQ1Gp,2s1O1Q1Ep,2s1O1O2O2pB1000S3`Q13Q3[Q2WQ1Gp,2s1O1Q1Ep,2s1O1O2Q14Q11Q1Ip,2s1O1Q1Gp,2s1O1O3pB1000pB1000S3aQ13Q3YQ13Q3UQ3MQ14Q11Q17p,2s1O1Q25O3O1O2pB1000S3bQ13Q14Q11Q1eQ2`Q2bQ2bQ2bQ2bQ2bQ2bQ2aQ2bQ2cO1O1S3cO1O1O1O1O1O1O1O3S3dQ13Q14Q11Q1hQ2`Q2bQ2bQ2bQ2bQ2bQ2eO1O1O1O1O1O1O3S3eQ13Q14Q11Q1kQ2`Q2bQ2bQ2aQ2bQ2bQ2aQ2bQ2aQ3cO1O1O1O1O1O1O1O1O1O3S3fQ13Q14Q11Q1Zp,2s1O1Q2`Q2cO1O3S3gQ13Q2UQ25Q2=p,2s1O1O2Q2WQ2=p,2s1O1g01RaQ2`Q2bQ2cO1O1S3hQ2`Q2bQ2bQ2bQ2dO1O1S3iO1S3jO1S3kO2S3lO2O2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yQ14Q3;Q3<Q3>p,2s2p+02UO3Q3<Q3?p,2s1p+02UO3O3f0Q3WQ3yQ13Q3ZQ3xQ14Q3;Q3<Q3>p,2s2p+02YO3Q3<Q3?p,2s1p+02YO3O3f0Q3ZQ3xQ13Q3\Q3wQ14Q3;Q3<Q3>p,2s2p+02]O3Q3<Q3?p,2s1p+02]O3O3f0Q3\Q3wQ13Q3]Q3vQ14Q3;Q3<Q3>p,2s2p+02aO3Q3<Q3?p,2s1p+02aO3O3f0Q3]Q3vQ13Q3^Q3uQ14Q3;Q3<Q3>p,2s2p+02eO3Q3<Q3?p,2s1p+02eO3O3f0Q3^Q3uQ13Q3_Q3tQ14Q3;Q3<Q3>p,2s2p+02iO3Q3<Q3?p,2s1p+02iO3O3f0Q3_Q3tQ13Q3`Q3sQ14Q3;Q3<Q3>p,2s2p+02mO3Q3<Q3?p,2s1p+02mO3O3f0Q3`Q3sQ13Q3aQ3rQ14Q3;Q3<Q3>p,2s2p+031O3Q3<Q3?p,2s1p+031O3O3f0Q3aQ3rQ13Q3bQ3qQ14Q3;Q3<Q3>p,2s2p+035O3Q3<Q3?p,2s1p+035O3O3f0Q3bQ3qQ13Q3dQ3pQ14Q3;Q3<Q3>p,2s2p+039O3Q3<Q3?p,2s1p+039O3O3f0Q3dQ3pQ13Q3eQ3oQ14Q3;Q3<Q3>p,2s2p+03=O3Q3<Q3?p,2s1p+03=O3O3f0Q3eQ3oQ13Q3fQ3nQ14Q3;Q3<Q3>p,2s2p+03AO3Q3<Q3?p,2s1p+03AO3O3f0Q3fQ3nQ13Q3gQ3mQ14Q3;Q3<Q3>p,2s2p+03EO3Q3<Q3?p,2s1p+03EO3O3f0Q3gQ3mg01S>p,2s1p,2s2ffO3g01T]S3zQ11p-0pB1000Q11p-0pB1000Q13Q11f1f0O1Q14Q11g01U7S3{p,2s2Q1Tp,2s1O1f1O3Q3{p,2s1Q1Tp,2s1O1f1O3O3S3|pB1000pB1120Q13Q11f1g01VTS3}f0g01W2S3~Q2Fp,2s1O1O1S40O2S41O1i271hpB1127Q11Q11f2f1O1Q3{p,2s1Q1Tp,2s1O1f2O3S42Q11Q3MQ14Q11g01XLS43f0O1Q25O3O1S44Q14Q11Q3}Q43f1O1Q2`Q3iO1S45O2Q25O3S46Q14Q11Q3}Q43f2O1Q2`Q2bQ3jO1O1S47O2Q25O3S48f7g01YiS49g01ZFS4:f3O1Q3}f5Q3~Q43f3O1O1O2O2S4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2O2S4<i283okLpB0128S4=O2Q3zQ11p-0pB1000Q4=Q14Q3;Q3<Q3>p,2s2p+03JO3Q3<Q3?p,2s1p+03JO3O3f0Q11p-0pB1000Q4<Q13Q11f2f0O1Q3|pB1000pB1120Q13Q11f2Q41O1pB1127Q11Q11f3f1O1Q42Q11Q44Q46Q48f8Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2Q14Q3;Q3<Q3>p,2s2p+03NO3Q3<Q3?p,2s1p+03NO3O3f0Q11f4f0O1Q3|pB1000pB1120Q13Q11f5Q41O1pB1127Q11Q11f6f1O1Q42Q11Q44Q46Q48f;Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2Q13Q11f6Q41O1pB1127Q11Q11f7f1O1Q42Q11Q44Q46Q48f<Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120Q14Q3;Q3<Q3>p,2s2p+03RO3Q3<Q3?p,2s1p+03RO3O3f0Q11f8Q41O1pB1127Q11Q11f:f1O1Q42Q11Q44Q46Q48f?Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120g01[dp,2s1p,2s2frO3Q3zQ11p-0pB1000Q11p-0pB1000Q13Q11f1f0O1Q14Q11Q3{p,2s2Q1Vp,2s1O1f1O3Q3{p,2s1Q1Vp,2s1O1f1O3O3S4>pB1000pB1120Q13Q11f1Q3}f0Q3~Q2Jp,2s1O1O1S4?O2S4@O1pB1127Q11Q11f2f1O1Q3{p,2s1Q1Vp,2s1O1f2O3S4AQ11Q14Q11Q3}Q43f0O1Q45O2Q25O3S4BQ14Q11Q3}Q43f1O1Q47O2Q25O3S4Cf6Q49Q4:f2O1Q3}f4Q3~Q43f2O1O1O2O2S4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2O2S4Ei293okDpB0129S4FO2Q3zQ11p-0pB1000Q4FQ14Q3;Q3<Q3>p,2s2p+03WO3Q3<Q3?p,2s1p+03WO3O3f0Q11p-0pB1000Q4EQ13Q11f2f0O1Q4>pB1000pB1120Q13Q11f2Q4@O1pB1127Q11Q11f3f1O1Q4AQ11Q4BQ4Cf7Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2Q14Q3;Q3<Q3>p,2s2p+03[O3Q3<Q3?p,2s1p+03[O3O3f0Q11f4f0O1Q4>pB1000pB1120Q13Q11f5Q4@O1pB1127Q11Q11f6f1O1Q4AQ11Q4BQ4Cf:Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2Q13Q11f6Q4@O1pB1127Q11Q11f7f1O1Q4AQ11Q4BQ4Cf;Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120Q14Q3;Q3<Q3>p,2s2p+03_O3Q3<Q3?p,2s1p+03_O3O3f0Q11f8Q4@O1pB1127Q11Q11f:f1O1Q4AQ11Q4BQ4Cf>Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120g01]DQ1Ep,2s1O1Q25O2g01]dS4GQ3VQ3[O2Q4GQ3VQ3[Q13Q2UQ25Q1Ep,2s1O1O2Q2WQ1Ep,2s1O1Q3lO2O2S4Hf0Q3Vg01^DS4IQ1_Q14Q11g01^kS4JQ1^p,2s2O1O1S4KQ4JQ1^p,2s1O1O1S4LO3S4Mg01_Ig01_nS4NQ11Q14Q4NO1Q4JQ14Q11O1Q4NQ4Ng01`LQ14Q11Q4Jf1O1Q4Jf0O1O3Q14Q4Nf1f0O3g01`if1f0O2O3i2:1ypB012:i2;1xpB012;Q1^p,2s2O1Q4KQ3@Q11Q4KO2Q1^p,2s1O1Q4LQ3@Q11Q4LO2O<S4Op+02LO4Q4MQ4IQ3:Q13Q13Q2mQ13Q16Q13Q18Q13Q1:Q13Q1<Q13Q1>Q13Q1@Q13Q1BQ13Q1DQ13Q1FQ13Q1HQ13Q1JQ13Q1NQ13Q1PQ13Q1RQ13Q1UQ13Q1WQ13Q1YQ13Q1[Q13Q1]Q13Q4MQ1oO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dQ39O2S4eg01aJS4fQ2nQ39Q4dQ13p-0p-0f1f1pB1000pB012:pB012;Q26Q28O2Q38O2S4gQ4fQ2mQ24Q2mQ4cg01b3S4hQ2mO1Q4fQ16Q23Q16Q4bQ4hQ16O1Q4fQ18Q22Q18Q4aQ4hQ18O1Q4fQ1:Q21Q1:Q4`Q4hQ1:O1Q4fQ1<Q20Q1<Q4_Q4hQ1<O1Q4fQ1>Q1~Q1>Q4^Q4hQ1>O1Q4fQ1@Q1}Q1@Q4]Q4hQ1@O1Q4fQ1BQ1|Q1BQ4\Q4hQ1BO1Q4fQ1DQ1{Q1DQ4[Q4hQ1DO1Q4fQ1FQ1zQ1FQ4ZQ4hQ1FO1Q4fQ1HQ1yQ1HQ4YQ4hQ1HO1Q4fQ1JQ1xQ1JQ4XQ4hQ1JO1Q4fQ1NQ1wQ1NQ4WQ4hQ1NO1Q4fQ1PQ1vQ1PQ4VQ4hQ1PO1Q4fQ1RQ1uQ1RQ4UQ4hQ1RO1Q4fQ1UQ1tQ1UQ4TQ4hQ1UO1Q4fQ1WQ1sQ1WQ4SQ4hQ1WO1Q4fQ1YQ1rQ1YQ4RQ4hQ1YO1Q4fQ1[Q1qQ1[Q4QQ4hQ1[O1Q4fQ1]Q1pQ1]Q4PQ4hQ1]O1Q4fQ1_Q1oQ4MQ1oQ4OQ4hQ1oO1O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6g01bQQ39Q4gQ3@p-0Q4gO2Q14p-0Q39Q4gO3eO3O6p+03dO4Q4eg01c7S4iQ1^p,2s2O1O1Q2UQ25Q4KO2Q4iQ1^p,2s1O1O1Q2UQ25Q4LO2g01cZQ3hQ3kO2Q2WQ25Q3hO2Q2UQ25Q3kO2Q2WQ25Q3lO2pB1000pB1000Q2UQ25Q3hO2S4jQ3Ig01dBQ3hQ3kf1O3pB0000i2<2HapB012<Q4jQ3IQ2UQ25Q3lO2pB1000pB112<Q11g01dfg01eFS4kg01f2g01f^Q11g01gGQ11g01h0Q11g01hQQ2cO1O2g01hoS4lQ11g01iXg01j7S4mO1O2O3Q4lQ11Q4mO2O3g01jVO2g01kBQ4kO1O3g01kbQ4kO1g01lBQ11f1O2g01l`Q11O1g01m>g01mbS4nQ11O1g01nMS4og01nlS4pQ4pg01oLS4qg01olS4rQ4nQ11O1Q4oQ4pQ4pQ4qg020PS4sQ11g021;Q11Q2cO2S4tg021^g022ES4uQ11Q25O2S4vO4g022hS4wO7Q3TQ4pO1g023HQ4nQ11O1Q4oQ4pQ4pQ4qQ4rQ4nQ11O1Q4oQ4pQ4pQ4qQ4sQ11Q4vg023lQ4tO4Q4wO7Q4rQ4nQ11O1Q4oQ4pQ4pQ4qQ4sQ11Q4tg024Sg025:Q11Q4uQ11Q3hO2g025]Q3jO1O3O4Q4wO7O7O8g026;Q4nQ11O1Q4qO2g026]f0f2Q3AQ14Q2:g027Of0f2O2Q2<O3dg028;Q11Q25f1O3O4i2=4__ffpB212=i2>8__varmappB212>i2?5__witpB212?i2@4__x1pB012@Q11Q14Q11f0Q25O3Q13Q2UQ25f1O2Q2Wf1Q3lO2O2pB1000pB112@f0Q1Ep,2s1O1f7O2i2A7__arithpB212Ai2B7__sat15pB212Bi2C7__sat16pB212Ci2D5cstr0pB212Di2E4cstrpB212Ei2F3HQ1pB212Fi2G6Qself0pB212Gi2H2Z0pB012Hf0O1Q3[g028ZS4xQ11Q3XQ11Q13Q2VQ2Wf0Q3lO2O2pB0122g0298g02:\Q2`Q2cO1Q1Cp,2s1O1O2O1Q13Q2UQ25Q3XO2Q2WQ3XQ3lO2O2eQ1Ep,2s1O1fvf0O1O6pB012Hf0O1i2I1si2J1nn200112I0002111241112JpB212IQ4Hg02;<Q3?Q3>p,2s1p,2s2Q3@g02<^S4yg02>1S4zp,1cO1O2Q14Q4yQ4zp,1cO1Q4zp,1cO1O3S4{eQ4{eQ14Q4yg02?OS4|Q3>O1Q4|Q3?O1O3eQ3@Q11g02@kS4}g02AHp,1cO1g02BiQ4}g02D?p,1rO1g02E[p,1cO1O2O1O2S4~O2Q14Q11Q4~Q4~O3S50eQ50eQ14Q11g02G=S51Q3>O1Q51Q3?O1O3ep+036Q1FeQ1FeQ14Q11g02HWS52Q3>O1Q52Q3?O1S53O3ep+032Q1HeQ1HeQ14Q11g02J3S54Q3>O1Q54Q3?O1S55O3ep+02nQ1JeQ1JeQ14Q11g02KOS56Q3>O1Q56Q3?O1S57O3eQ4xQ11Q2Fp,2s1O1Q11Q14Q11Q3~f0O1Q40O3pB0122Q3@Q11Q40O2Q2Fp,2s2O1p+01KO6Q14Q11Q3~Q2Fp,2s2O1O1Q40O3S58eQ58eQ14Q11g02LkS59Q3>O1Q59Q3?O1S5:O3eQ4xQ11Q2Jp,2s1O1Q11Q14Q11Q3~f0O1Q4?O3pB0122Q3@Q11Q4?O2Q2Jp,2s2O1p+01JO6Q14Q11Q3~Q2Jp,2s2O1O1Q4?O3S5;eQ5;eQ14Q11g02NGS5<Q3>O1Q5<Q3?O1S5=O3ep+02RQ1[eQ1[eQ14Q11g02OcS5>Q3>O1Q5>Q3?O1S5?O3ep+01YQ11Q2XQ14Q11Q2YQ11g02Q>S5@Q3>O1f1O3Q2YQ11Q5@Q3?O1f1O3O3pB1000i2K1jpB112KeQ11Q2Xg02R[Q3?Q3>f1O3S5ApB1000pB112KeQ11Q13Q2VQ2Wf0Q55O2O2Q5ApB1000pB112KeflQ3^eQ3^eQ2UQ25Q57O2ef0Q4HeQ4HeQ13Q2UQ25Q53O2Q2WQ53Q3lO2O2efhQ3_eQ3_eQ14Q11Q53Q25O3S5BQ13Q14Q11Q55Q25O3Q14Q11Q57Q25O3O2pB1000efdQ3`eQ3`eQ3MQ5BO1S5CQ13Q2WQ57Q53O2Q2UQ55Q53O2O2pB1000ef`Q3aeQ3aeQ5CQ2WQ55Q53O2Q14Q11Q57Q55O3pB1000pB1000efLQ3geQ3geQ14Q11Q5?Q2`Q2cO1O3ep+02^Q1UeQ1UeQ1Uep+02ZQ1WeQ1WeQ1WefGf:fCQ11fHf0O1Q3|pB1000pB1120S5DeQ5DeQ5Def?Q11fHQ41O1pB1127S5EeQ5EeQ11fHQ3}f0Q5:O2O1pB1127ef>Q11Q11fIf1O1Q3MQ14Q11Q43Q42O1Q25O3O1Q14Q11Q3}Q43Q3{p,2s1Q1Tp,2s1O1f3O3O1Q45O2Q25O3Q14Q11Q3}Q43Q3{p,2s1Q1Tp,2s1O1f4O3O1Q47O2Q25O3fMQ49Q4:Q3{p,2s1Q1Tp,2s1O1f5O3S5FO1Q3}f4Q3~Q43Q5FO1O1O2O2O1pB1000pB1000pB1000pB1000pB1127pB1120S5GeQ5GeQ11Q11fIf1O1Q42Q11Q44Q46Q48fNQ4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120ef6Q11f;f0O1Q4>pB1000pB1120S5HeQ5HeQ5Hef2Q11f;Q4@O1pB1127S5IeQ5IeQ11f;Q3}f0Q5=O2O1pB1127ef1Q11Q11f<f1O1Q14Q11Q3}Q43Q4AO1Q45O2Q25O3Q14Q11Q3}Q43Q3{p,2s1Q1Vp,2s1O1f3O3O1Q47O2Q25O3f?Q49Q4:Q3{p,2s1Q1Vp,2s1O1f4O3S5JO1Q3}f3Q3~Q43Q5JO1O1O2O2O1pB1000pB1000pB1000pB1127pB1120S5KeQ5KeQ11Q11f<f1O1Q4AQ11Q4BQ4Cf@Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120ep+03cONi2L3XwspB212Li2M3HD2pB012Mi2N3HD1pB012Nf1f0O2n2011000000121000000pB0126i2O3HD0pB012Of1f0O2n2011000000121000000pB0126pB0129f1f0O2n201100000012112;000pB2124i2P3HL2pB012Pi2Q3HL1pB012Qf1f0O2n2011000000121000000pB0126i2R3HL0pB012Rf1f0O2n2011000000121000000pB0126pB0128f1f0O2n201100000012112;000pB2124i2S3C14pB012Si2T3C13pB012Tf1f0O2n2001000000121000000pB0126i2U3C12pB012Uf1f0O2n2001000000121000000pB0126i2V3C11pB012Vf1f0O2n2011000000121000000pB0126i2W3C10pB012Wf1f0O2n2011000000121000000pB0126i2X2C9pB012Xf1f0O2n2011000000121000000pB0126i2Y2C8pB012Yf1f0O2n2011000000121000000pB0126i2Z2C7pB012Zf1f0O2n2011000000121000000pB0126i2[2C6pB012[f1f0O2n2011000000121000000pB0126i2\2C5pB012\f1f0O2n2011000000121000000pB0126i2]2C4pB012]f1f0O2n2011000000121000000pB0126i2^2C3pB012^f1f0O2n2011000000121000000pB0126i2_2C2pB012_f1f0O2n2011000000121000000pB0126i2`2C1pB012`f1f0O2n2011000000121000000pB2126i2a5QtblDpB012ai2b5QtblLpB012bf1f0O2n2001000000121000000i2c5QtblspB212cpB2126pB2126pB2126pB2126i2d9QdistbitspB212di2e8QlenbitspB212epB012ci2f5QctblpB012ff1f0O2n2001000000121000000pB0126i2g6Qlens2pB012gf1f0O2n2001000000121000000pB0126i2h6Qlens1pB012hf1f0O2n2011000000121000000pB0126i2i4QwinpB012if1f0O2n2011000000121000000pB0126i2j5QnlenpB012jf1f0O2n2011000000121000000pB0126i2k6QncodepB012kf1f0O2n2011000000121000000pB0126pB012df1f0O2n2011000000121000000pB0126pB012ef1f0O2n2011000000121000000pB0126i2l6QextrapB012lf1f0O2n2011000000121000000pB0126i2m7QoffsetpB012mf1f0O2n2011000000121000000pB0126i2n7QlengthpB012nf1f0O2n2011000000121000000pB0126i2o6QcheckpB012of1f0O2n2011000000121000000pB0126i2p7QLcodespB012pi2q6QLworkpB012qf1f0O2n2001000010121000000pB0126i2r6QLlenspB012rf1f0O2n2001000010121000000pB0126i2s5QLwinpB012sf1f0O2n2001000010121000000pB0126i2t5QselfpB012tf1f0O2n2011000010121000000pB0126i2u5QbackpB012uf1f0O2n2011000010121000000pB0126i2v5QsanepB012vf1f0O2n2011000010121000000pB0126i2w5QnextpB012wf1f0O2n2011000010121000000pB0126i2x9QdistcodepB012xf1f0O2n2011000010121000000pB0126i2y8QlencodepB012yf1f0O2n2011000010121000000pB0126i2z5QbitspB012zf1f0O2n2011000010121000000pB0126i2{5QholdpB012{f1f0O2n2011000010121000000pB0126i2|5QwblkpB012|f1f0O2n2011000010121000000pB0126i2}6QwnextpB012}f1f0O2n2011000010121000000pB0126i2~6QwhavepB012~f1f0O2n2011000010121000000pB0126i306QwsizepB0130f1f0O2n2011000010121000000pB0126i316QwbitspB0131f1f0O2n2011000010121000000pB0126i325QheadpB0132f1f0O2n2011000010121000000pB0126i336QtotalpB0133f1f0O2n2011000010121000000pB0126i345QdmaxpB0134f1f0O2n2011000010121000000pB0126i356QflagspB0135f1f0O2n2011000010121000000pB0126i369QhavedictpB0136f1f0O2n2011000010121000000pB0126i375QwrappB0137f1f0O2n2011000010121000000pB0126i385QlastpB0138f1f0O2n2011000010121000000pB0126i395QmodepB0139f1f0O2n2011000010121000000pB0126f1f0O2n2111000000121000000i3:1apB213:i3;2HQpB213;i3<3HQ0pB213<i3=1fpB013=o").
Qed.

  Lemma ff_loop_inst : ff_loopo s2 c r = ff_loopo s1 c r.
  Proof.
    unfold ff_loopo.
    replace (ff0o s2 c) with (ff0o s1 c).
    2:{ pose proof HQ as HQ0. ieq_open HQ0 E. unfold ff0o. rewrite Qhold, Qbits. reflexivity. }
    replace (ff_stepo (ffxo s2 c r) s2) with (ff_stepo (ffxo s1 c r) s1); [reflexivity|].
    extensionality f. unfold ff_stepo. rewrite fast_trip_inst. cbn [x_last x_end ffxo]. reflexivity.
  Qed.
End Inst.

Definition mode_ok (st : fstep) : Prop := match st with FCont _ => True | FBreak _ m _ => m = TYPE \/ m = BAD end.

Lemma dodist_mode : forall k x s here f, mode_ok (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dodist_S. cbv zeta.
  destruct (negb _); [| destruct (_ =? 0); [apply IH | right; reflexivity]].
  destruct (_ <? _); [| exact I]. destruct (_ && _); [right; reflexivity | exact I].
Qed.
Lemma dolen_mode : forall k x s here f, mode_ok (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dolen_S. cbv zeta.
  destruct (_ =? 0); [exact I|]. destruct (negb _); [apply dodist_mode|].
  destruct (_ =? 0); [apply IH|]. destruct (negb _); [left | right]; reflexivity.
Qed.
Lemma ff_loopo_mode : forall s c r, match snd (ff_loopo s c r) with Some (m, _) => m = TYPE \/ m = BAD | None => True end.
Proof.
  intros s c r. unfold ff_loopo.
  set (n := 8 * ic_avail_in c + ic_avail_out c + 80). clearbody n. set (f := ff0o s c). clearbody f.
  remember (Z.to_nat n) as m eqn:Em. revert n Em f.
  induction m as [|m IH]; intros n Em f.
  - rewrite iterZ_le0 by lia. exact I.
  - rewrite iterZ_step by lia. unfold ff_stepo at 1.
    pose proof (dolen_mode 4 (ffxo s c r) s (code_at s (is_lencode s) (Z.land (f_hold (fpull2_if (ffxo s c r) f)) (x_lmask (ffxo s c r)))) (fpull2_if (ffxo s c r) f)) as M.
    unfold fast_trip. destruct (dolen 4 _ s _ _) as [f'|f' mode msg]; cbn [mode_ok] in M.
    + destruct (_ && _); [apply IH; lia | exact I].
    + exact M.
Qed.

Theorem fastc_proof : FASTC.
Proof.
  intros s1 s2 c r HC E HQ HU Hh Hl. unfold amodify. cbn [RES2]. split; [reflexivity|].
  notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
  pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  unfold RESTORE. cbn [w_s w_c w_r].
  set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)).
  set (sR1 := iset_bits (iset_hold s1 (ir_hold r)) (ir_bits r)).
  set (sR2 := iset_bits (iset_hold s2 (ir_hold r)) (ir_bits r)).
  assert (ER : is_mode sR1 = LEN) by (subst sR1; sacc; exact E).
  assert (HQR : IEQ sR1 sR2) by (subst sR1 sR2; ieq_close E).
  assert (HCR : CORE sR1).
  { apply (CORE_keep s1); [exact HC | subst sR1; sacc; reflexivity .. | subst sR1; sacc; exact C14]. }
  rewrite !inflate_fast_eqo. rewrite (ff_loop_inst sR1 sR2 cR r HCR ER HQR).
  pose proof (ff_loopo_mode sR1 cR r) as HM.
  destruct (ff_loopo sR1 cR r) as [f mm]. cbn [snd] in HM.
  unfold ff_posto, LOAD. cbv zeta.
  destruct mm as [[mode [msg|]]|].
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc.
    apply WMID_mk; [ieq_close E | uw0 W5 F0].
Qed.
