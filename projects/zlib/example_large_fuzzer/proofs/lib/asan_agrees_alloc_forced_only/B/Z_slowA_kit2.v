(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_trees_iface Z_slowA_defs Z_slowA_kit Z_slowA_fillw Z_slowA_hash Z_slowA_lm.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slowA_kit2 () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4lxorC56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib7Numbers7BinNums1Z03K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic9False_indK46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega:ZMicromega;ZArithProof04K46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge<zb_lxor_signC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing3Pol03K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes:comparison00I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_slowA_kit29sub_guardC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z9land_onesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_slowA_kit2=sub_guard_pos".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition bufvA (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change (Z.lxor ?a 9223372036854775808) with (Z.lxor a (2^63)).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  match goal with |- Z.b2z (?a <? ?b) = Z.b2z (?c <? ?d) =>
    destruct (Z.ltb_spec a b); destruct (Z.ltb_spec c d); try reflexivity; exfalso; Z.div_mod_to_equations; lia end.
Qed.

Lemma sub_guardB : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (Z.land bs 18446744073709551615) 9223372036854775808)
  = Z.b2z (Z.lxor (Z.land (ss + - Z.land bs 18446744073709551615) 18446744073709551615) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2^64) with 18446744073709551616.
  replace (ss + - (bs mod 18446744073709551616)) with (ss - bs mod 18446744073709551616) by lia. apply sub_guard; lia.
Qed.
Lemma sub_guardB_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss + - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. replace (ss + - bs) with (ss - bs) by lia. apply sub_guard_pos; lia.
Qed.

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.
Local Notation s := (dl_As L).
Local Notation shr n := (wz (Z.shiftr (dl_As L + n) 3)).
Local Notation shad n := (wz (Z.shiftr (dl_As L + n) 3 + SHB)).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Definition KHQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (shr 144) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (shr 172) x27)
                            F (wz SL_HASHQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KD2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DEC2) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x19 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_LITQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KDI (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DIST) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KTL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (fillRA L sp_ gp (wz TP_A) x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (s + 168)))
                            F (wz SL_TAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) x21 x22 x23 x24 (wz (s + 128)) x26 x27
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_LTAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 (shad 96) x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) (shad 164) (shr 112) (shr 88) (shad 184)
                                 (wz (s + 128)) (shr 96) (shad 176) (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_FBB) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSA (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17 (shr 144) (shr 120) SH96 (shr 112) (shr 88)
                                    (shad 184) (shr 128) (shad 172))
                            F (wz SL_FBA) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x14 x15 x16 x17 x27 x29 x30 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k Y m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz SL_FBC_RA) (wz (sp_ + -368)) gp (wz TP_A)
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz SHB) (wz (s + 172))
                                 (wz s) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) x14 x15 x16 x17
                                 (shad 172) (shad 152) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (wz (s + 128)) (shr 172) x27
                                 (wz (s + 5888)) x29 x30 (wz (s + 168)))
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.
End KIT2.
