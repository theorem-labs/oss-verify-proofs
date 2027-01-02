
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_kit Zlib_iface Z_dimgA Z_iimgA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_zriA () := "C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA5bkmaxK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState6LENEXTI47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState4DISTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7DISTEXTI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA;bkmax_rangeK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA5PATIqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_flagsK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_modeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5PATIqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9is_windowc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA5bk_okK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState4HEADC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState3BADC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState5FLAGSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState4HCRCI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=inflate_state00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA7PATIq_PC47Corelib4Init5Logic5proj2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA;PATIq_introK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z8ZApiInst4iz_zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z7ZTaintI4IRELC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeTY3ATYI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep7ichunksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4il_SI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep5IREPqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4ilay00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z8ZApiInst7istream00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Z_zriA5zr_iAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep3izqI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep3IST00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep7ist_layC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep8ilay_okAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep<ilayA_rangesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AsC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep6ii_topC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep:in_iblocksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep:in_ichunksK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep@iag_blocks_of_pwC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep;IREPq_agreeC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9ZS_SIZEOFC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega=RingMicromega3Op205K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?rw_cells_forgetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep>izs_priv_cellsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface8i_chunksC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01I47Corelib7Numbers7BinNums8positive00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition bkmax (m : Z) : Z :=
  if m =? LENEXT then 510 else if m =? DIST then 525 else if m =? DISTEXT then 1035 else 1050.
Definition bk_ok (s : inflate_state) : Prop := -1 <= is_back s <= bkmax (is_mode s).
Lemma bkmax_range : forall m, 510 <= bkmax m <= 1050.
Proof. intros m. unfold bkmax. destruct (m =? LENEXT); [lia|]. destruct (m =? DIST); [lia|]. destruct (m =? DISTEXT); lia. Qed.
Lemma bkmax_le : forall m, bkmax m <= 1050.
Proof. intros m. pose proof (bkmax_range m). lia. Qed.

Definition PATIq (s : inflate_state) : Prop :=
  is_wrap s = 5 /\ is_wbits s = 15 /\ is_head s = 0
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)))
  /\ ~ (FLAGS <= is_mode s <= HCRC)

  /\ (is_last s = 0 \/ is_last s = 1) /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ bk_ok s.

Lemma PATIq_P : forall s, PATIq s -> Z_irep.PATIq s.
Proof. intros s (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _). exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 H8))))))). Qed.
Lemma PATIq_intro : forall s, Z_irep.PATIq s -> bk_ok s -> PATIq s.
Proof. intros s (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) HB. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 HB)))))))). Qed.

Lemma PATIq_iff : forall s, PATIq s <-> Z_irep.PATIq s /\ bk_ok s.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_zriA ()) [] "h01Hh12H1h22H2h31ih41sp;1p;2p;3p;4g00K6j19Tg00Wbj1;Tg00Z`j1:Tg002QR0j20Tg00hBj2KTg0025j25Tg00Y<j1<Tg00\oj2CTg00^Kj2>Tg00^gj3@Tg0012j13Tg001Wj14Tg00V<j1?Tg007^j32Tg00\Uj27Tg00TZj1JTg00S8j1ITg00`Cj1HTg00Q7j1GTg00RZj1FTg00OUj1ETg00N2j1BTg000Mj16Tg00LPj1DTg00i^j31Tg00\:j4=Tg00j9j3ATg00<VR1f0R2g00FMR332p=8g00fX%92R4f1R5#;R6%:5R7'0[%;2%:2'0R8%95[P6P71K521532f2R9#<,C1,>2'0f3R:#<=@15R;,53g00A[R3#3R<#3#3#3#3#3#3#3#4,>;'0[^31R;%?5R=#8%43R>921='7R=10;7R;%J5R?#8A21?>'7R?10=;R;g00cY%I5R='5g00e9,5='0#HR>10?;R;%G5R?#8%F3921?g00`\921=g00b;921='7'0'7R=10>;R;%E5#8R>10=;R;%B5%63#6#6#4521R310>;R;%D5%6<#4521103;;12313131313131717C=X04P0P6P7%99P2%;:f4#:f5?A52W2W1P5P2O2n2001000000120000000X08C=W4o"). Qed.
Definition zr_iA (m : mem) (S : Z) (ch : list (Z * Z)) (x : istream) : Prop :=
  exists (L : ilay) (sa : inflate_state),
    ch = ichunks L sa /\ il_S L = S /\ IREPq haII bsegs m L sa (iz_z x) /\ IREL sa x /\ ATY sa /\ PATIq sa.

Lemma zr_iA_intro : forall m L sa x, IREPq haII bsegs m L sa (iz_z x) -> IREL sa x -> ATY sa -> PATIq sa ->
  zr_iA m (il_S L) (ichunks L sa) x.
Proof.
  intros m L sa x H1 H2 H3 H4. exists L, sa. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1|]. split; [exact H2|].
  split; [exact H3| exact H4].
Qed.

Lemma zr_iA_frame : forall m m' S ch x, zr_iA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_iA m' S ch x.
Proof.
  intros m m' S ch x (L & sa & -> & <- & IQ & IR & TY & PT) AG. exists L, sa.
  split; [reflexivity|]. split; [reflexivity|]. split; [| split; [exact IR| split; [exact TY| exact PT]]].
  pose proof (ist_lay _ _ _ _ _ (proj2 IQ)) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  apply (IREPq_agree haII bsegs m m' L sa (iz_z x) IQ).
  - apply (iag_blocks_of_pw haII _ m m' L sa LAY AG). intros a Ha. right. exact (in_ichunks L sa a Ha).
  - apply (agree_iv_of_pw _ m m' _ _ AG); [lia| lia|]. intros a Ha. left. unfold ZS_PUB, ZS_SIZEOF. lia.
Qed.

Lemma zr_iA_stream : forall m S ch x, zr_iA m S ch x -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j].
Proof.
  intros m S ch x (L & sa & _ & <- & ((dt & p3 & resv & ZQ) & _) & _).
  destruct (rw_cells_forget bsegs m _ _ ZQ) as (j & H). exists j. unfold ZS_PUB. exact H.
Qed.

Local Transparent the_zapi.
Lemma ichunks_eq_inv : forall L sa (w : option Z) As, ichunks L sa = i_chunks w As ->
  As = il_As L /\ match w with Some Aw => is_window_blk sa <> None /\ Aw = il_Aw L | None => is_window_blk sa = None end.
Proof.
  intros L sa w As E. unfold ichunks, i_chunks in E. cbv [z_wsize z_isize the_zapi zinst] in E.
  destruct (is_window_blk sa) eqn:EW; destruct w as [Aw|]; cbn [app] in E.
  - injection E as E1 E2. split; [symmetry; exact E2| split; [congruence| symmetry; exact E1]].
  - discriminate E.
  - discriminate E.
  - injection E as E2. split; [symmetry; exact E2| reflexivity].
Qed.
