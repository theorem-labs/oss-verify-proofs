(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateSafe ZApiInst ZTaint BoundPat.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface D_kit Zlib_iface ZG_dview ZG_drep Z_dimgA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_zrdA () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ZApiInst4dz_zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZTaint4DRELI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8BoundPat3PAT00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe9zstrm_okPI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep7dchunksI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep4dl_SI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep5DREPqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep4dlay00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ZApiInst7dstream00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Z_zrdA5zr_dAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep3dzqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep3DSTC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep6st_layI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep5dl_AsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep:in_dblocksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep:in_dchunksK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep?ag_blocks_of_pwC56Stdlib6ZArith6BinInt1Z3addC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep;DREPq_agreeC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:Zlib_iface9ZS_SIZEOFK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep3dsBI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac?rw_cells_forgetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<zs_data_typeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7ZG_drep=zs_priv_cellsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition zr_dA (m : mem) (S : Z) (ch : list (Z * Z)) (x : dstream) : Prop :=
  exists (L : dlay) (sa : deflate_state),
    ch = dchunks L /\ dl_S L = S /\ DREPq haI asegs m L sa (dz_z x) /\ DREL sa x /\ PAT sa /\ zstrm_okP (dz_z x).

Lemma zr_dA_intro : forall m L sa x, DREPq haI asegs m L sa (dz_z x) -> DREL sa x -> PAT sa -> zstrm_okP (dz_z x) ->
  zr_dA m (dl_S L) (dchunks L) x.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_zrdA ()) [] "h02sah11Lh22H1h32H2h42H3h52H4h61mh71xp;1p;2p;3p;4p;6g0000j11Tg000Uj1?Tg0013j1<Tg001Vj1ATg0028j14Tg003Mj28Tg004`j1;Tg0066j16Tg007Sj2BTg0083j1@Tg008Sj15Tg009jj32Tg00:Dj1:Tg00;Wj20Tg00<2j2DTg00<Lj2>Tg00<fj43Tg00=Aj4=Tg00=[j6CTg00?0g00@Cf3R0f2R1f1R2f0R3ECp=91023,01p=7g00AY#1#1#1R4#1#1#1#?#<%?4#<#A[g00B>R4g00CSR5g00E7P0P1P2%43C91812%;0%40#6P4g00FQR6/B6#@R7f8R8#5%5232%:2%:8526f9P2P3f6R9#4R:C91839%;3R;%6:'03737X05,D5X14P9P5f7R4#5R:=27:%:4R:=26:P8P4P3f5R8#4R:C91838%6:,0;3737X05P8%59R5=275%:9R;=26;R:P4P9P8f4R9#4R4C9R<1889R9%;8R8%64R4'0R='0R>'0R?'01>75P:P?1>6;P<P>P0P9P=P1P8P4P2P3C3C3C3C3C3C=C=W5W4W3W2W7W0W1W6o"). Qed.

Lemma zr_dA_frame : forall m m' S ch x, zr_dA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_dA m' S ch x.
Proof.
Proof.
  intros m m' S ch x H AG. unfold zr_dA in H.
  destruct H as (L & sa & Hch & HS & DQ & DR & PT & ZP).
  subst ch. subst S.
  assert (LAY : dlay_okA haI L) by exact (st_lay dsB haI asegs m L sa (proj2 DQ)).
  destruct (la_S haI L LAY) as (Hpos & _ & Hb & _).
  pose proof (ag_blocks_of_pw haI (fun a => dl_S L + ZS_PUB <= a < dl_S L + ZS_SIZEOF \/ in_live (dchunks L) a) m m' L LAY AG (fun y Hy => or_intror (in_dchunks L y Hy))) as AB.
  assert (AG2 : agree_iv (dl_S L + 48) (dl_S L + 112) m m').
  { apply (agree_iv_of_pw (fun a => dl_S L + ZS_PUB <= a < dl_S L + ZS_SIZEOF \/ in_live (dchunks L) a) m m' (dl_S L + 48) (dl_S L + 112) AG).
    - lia.
    - lia.
    - intros y Hy. simpl. left. unfold ZS_PUB, ZS_SIZEOF. lia. }
  exists L, sa.
  refine (conj eq_refl (conj eq_refl (conj _ (conj DR (conj PT ZP))))).
  exact (DREPq_agree _ _ _ _ _ _ _ DQ AB AG2).
Qed.

Lemma zr_dA_stream : forall m S ch x, zr_dA m S ch x -> exists j : list byte, rw_cells asegs m (S + ZS_PUB) [CB 64 j].
Proof.
Proof.
  intros m S ch x H. unfold zr_dA in H.
  destruct H as (L & sa & Hch & HS & DQ & DR & PT & ZP).
  subst S.
  unfold DREPq in DQ. destruct DQ as [DZ _].
  unfold dzq in DZ. destruct DZ as (p3 & resv & RW).
  unfold ZS_PUB.
  assert (RW' : rw_cells asegs m (dl_S L + 48) ([] ++ zs_priv_cells haI L (zs_msg (dz_z x)) (zs_data_type (dz_z x)) (zs_adler (dz_z x)) p3 resv ++ [])).
  { rewrite app_nil_l, app_nil_r. exact RW. }
  pose proof (rw_cells_merge asegs m (dl_S L + 48) [] _ [] RW') as M.
  rewrite app_nil_l in M.
  assert (Hs : cells_size (zs_priv_cells haI L (zs_msg (dz_z x)) (zs_data_type (dz_z x)) (zs_adler (dz_z x)) p3 resv) = 64%nat).
  { unfold zs_priv_cells. reflexivity. }
  rewrite Hs in M.
  exists (cells_bytes (zs_priv_cells haI L (zs_msg (dz_z x)) (zs_data_type (dz_z x)) (zs_adler (dz_z x)) p3 resv)).
  exact M.
Qed.
