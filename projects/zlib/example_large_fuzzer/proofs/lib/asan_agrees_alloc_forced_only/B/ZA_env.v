(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface D_clx L_libA Zlib_iface ZA_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZA_env () := "C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:af_sp0_winC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface?af_frames_rangeI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=af_live_rangeC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4prod01C47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dlay00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPK47Corelib4Init9Datatypes3nat01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<af_sp0_rangeK46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:shad_rangeC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9shad_monoC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9shad_add8C47Corelib4Init5Logic6eq_indC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9zsh_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8drv_cellC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx7LIB_imgC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA9LIB_A_lock99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@K_HIGH_SHADOW_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxCclient_static_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_exc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env=LIB_A_pres_ex".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Env.
Variable RT : rt_sig.

Record denvA (Σ : rts RT) (m : mem) (L : dlay) (sp lo : Z) : Prop := mkDenvA {
  de_art : ART RT Σ m;
  de_mi : mem_inv bsegs m;
  de_stk : stk bsegs m lo sp;
  de_low : rt_sp0 RT Σ - STACK_WIN <= lo;
  de_top : sp + 16 <= USTACK_TOP;
  de_al16 : sp mod 16 = 0;
  de_sp0 : sp <= rt_sp0 RT Σ;
  de_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ);
  de_frame : exists f k, In (f, k) (rt_frames RT Σ) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8;
  de_zsh : zsh bsegs m (dl_S L) 14;
  de_frames : (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat;

  de_lib : LIB_A m
}.

Definition dpostA (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (cost : Z) (m : mem) (K : word -> mem -> Prop) : config -> Prop :=
  fun c => exists Σ' : rts RT,
    ASTA RT Σ' PMc (fun ms => exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
         /\ ReturnFrame.post
              (ReturnFrame.shadow (aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp))
                (outside W) m m' (rt_after RT Σ' (bv_unsigned sp) lo m m')
                (rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) W m m') (fun H => H))
              (K v m')) c
    /\ za_same RT Σ Σ' cost.

Hypothesis AF : art_facts RT.

Lemma denvA_geom : forall Σ m L sp lo, denvA Σ m L sp lo ->
  0x7fff7f800000 <= lo /\ dl_S L + 112 <= lo /\ dl_As L + 5968 <= lo /\ dl_Aw L + 65536 <= lo /\ dl_Ap L + 65536 <= lo
  /\ dl_Ah L + 65536 <= lo /\ dl_Ab L + 65536 <= lo /\ sp + 16 <= 2^47.
Proof using AF.
  intros Σ m L sp lo [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR LB].
  pose proof (af_sp0_win RT AF Σ m HA) as W. pose proof (af_frames_range RT AF Σ m f k HA INf) as (_ & R1 & _).
  assert (G : forall p n, In (p, n) (dchunks L) -> p + n <= lo).
  { intros p n Hin. pose proof (af_live_range RT AF Σ m p n HA (LV _ Hin)) as (_ & R & _). lia. }
  unfold STACK_WIN, USTACK_TOP in *.
  split; [lia|]. split; [lia|].
  split; [apply G; do 4 right; left; reflexivity|]. split; [apply G; do 3 right; left; reflexivity|].
  split; [apply G; do 2 right; left; reflexivity|]. split; [apply G; right; left; reflexivity|].
  split; [apply G; left; reflexivity| lia].
Qed.

Lemma denvA_ret : forall Σ Σ' (m m' : mem) L sp lo cost W,
  denvA Σ m L sp lo -> dl_S L mod 8 = 0 -> rt_after RT Σ' sp lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp W m m' -> (forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside W x) ->
  (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvA Σ' m' L sp lo.
Proof using AF.
  intros Σ Σ' m m' L sp lo cost W EN S8 (HA' & MI' & WM & ST') (LV' & FR' & SP' & CR') PR HW HL.
  destruct EN as [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR LB].
  pose proof (af_frames_range RT AF Σ m f k HA INf) as (F0 & FR1 & _). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - rewrite SP'. exact LOW.
  - rewrite SP'. exact SP0.
  - intros c Hc. rewrite LV'. apply LV. exact Hc.
  - exists f, k. rewrite FR'. split; [exact INf| split; [exact F1| exact F2]].
  - apply (zsh_agree bsegs m m' (dl_S L) 14 ZS). intros a Ha. apply PR.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf|].
      pose proof (shad_mono f (dl_S L) F1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
      rewrite (shad_add8 (dl_S L) 14 S8) in M2. lia.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. apply HW. lia.
  - rewrite FR'. exact FR.
  - apply (LIB_A_loc m m' LB). intros a Ha. apply PR; [| apply HL; exact Ha].
    right; left. exact (proj1 (LIB_img _ Ha)).
Qed.

Lemma LIB_FP_range : forall x, in_ranges LIB_FP x -> 0x10000 <= x < SEGTOP_A.
Proof using.
  intros x Hx. exact (client_static_range _ (proj1 (LIB_img _ Hx))).
Qed.

Lemma LIB_A_of_munch : forall (m m' : mem) W, LIB_A m -> munch W m m' -> (forall x, in_ranges LIB_FP x -> outside W x) -> LIB_A m'.
Proof using.
  intros m m' W LB MU HW. apply (LIB_A_loc m m' LB). intros a Ha. apply MU. apply HW. exact Ha.
Qed.

Lemma LIB_A_pres_ex : forall live frames sp d n (m m' : mem), LIB_A m -> rt_pres_ex live frames sp d n m m' ->
  (forall x, in_ranges LIB_FP x -> ~ (d <= x < d + n)) -> LIB_A m'.
Proof using.
  intros live frames sp d n m m' LB PR HD. apply (LIB_A_loc m m' LB). intros a Ha.
  apply PR; [right; left; exact (proj1 (LIB_img _ Ha))| apply HD; exact Ha].
Qed.

Lemma denvA_icpt : forall Σ (m m' : mem) L sp lo d n,
  denvA Σ m L sp lo -> dl_S L mod 8 = 0 -> rt_after RT Σ sp lo m m' ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp d n m m' -> (forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> ~ (d <= x < d + n)) ->
  (forall x, in_ranges LIB_FP x -> ~ (d <= x < d + n)) ->
  denvA Σ m' L sp lo.
Proof using AF.
  intros Σ m m' L sp lo d n EN S8 (HA' & MI' & WM & ST') PR HW HL.
  destruct EN as [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR LB].
  pose proof (af_frames_range RT AF Σ m f k HA INf) as (F0 & FR1 & _). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - exists f, k. split; [exact INf| split; [exact F1| exact F2]].
  - apply (zsh_agree bsegs m m' (dl_S L) 14 ZS). intros a Ha. apply PR.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf|].
      pose proof (shad_mono f (dl_S L) F1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
      rewrite (shad_add8 (dl_S L) 14 S8) in M2. lia.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. apply HW. lia.
  - exact (LIB_A_pres_ex _ _ _ _ _ m m' LB PR HL).
Qed.

End Env.
