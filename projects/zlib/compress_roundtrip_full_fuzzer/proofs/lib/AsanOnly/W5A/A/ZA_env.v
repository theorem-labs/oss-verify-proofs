(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* w5a-carry (            ): A/ZA_env.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Env.
Variable RT : rt_sig.

Record denvA (Σ : rts RT) (m : mem) (L : dlay) (sp lo : Z) : Prop := mkDenvA {
  de_art : ART RT Σ m;
  de_mi : mem_inv asegs m;
  de_stk : stk asegs m lo sp;
  de_low : rt_sp0 RT Σ - STACK_WIN <= lo;
  de_top : sp + 16 <= USTACK_TOP;
  de_al16 : sp mod 16 = 0;
  de_sp0 : sp <= rt_ceil RT Σ;
  de_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ);
  de_frame : shome (rt_live RT Σ) (rt_frames RT Σ) (dchunks L) (dl_S L);
  de_zsh : zsh asegs m (dl_S L) 14;
  de_frames : (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat;

  de_lib : LIB_A m
}.

Definition dpostA (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (cost : Z) (m : mem) (K : word -> mem -> Prop) : config -> Prop :=
  fun c => exists Σ' : rts RT,
    ASTA RT Σ' PMc (fun ms => exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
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
  intros Σ m L sp lo [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB].
  pose proof (af_sp0_win RT AF Σ m HA) as W. pose proof (shome_range RT AF Σ m _ _ HA HOME) as (_ & R1).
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
  destruct EN as [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB].
  pose proof (shome_range RT AF Σ m _ _ HA HOME) as (F0 & FR1). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - rewrite SP'. exact LOW.
  - unfold rt_ceil in *. rewrite (proj1 CR'). exact SP0.
  - intros c Hc. rewrite LV'. apply LV. exact Hc.
  - eapply shome_mono; [exact HOME| intros e He; rewrite LV'; exact He| intros e He; rewrite FR'; exact He].
  - eapply (shome_zsh_keep RT AF _ m m' _ _ _ (dl_S L) HOME S8 ZS HA'); [home_incl|]. intros a Ha Hfs. apply PR.
    + unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exact Hfs.
    + unfold wa. rewrite unsigned_lit by lia. apply HW. lia.
  - rewrite FR'. exact FR.
  - apply (LIB_A_loc m m' LB). intros a Ha. apply PR; [| apply HL; exact Ha].
    right; left. exact (proj1 (LIB_img _ Ha)).
Qed.

Lemma LIB_FP_range : forall x, in_ranges LIB_FP x -> 0x10000 <= x < SEGTOP_A.
Proof. intros x Hx. exact (client_static_range _ (proj1 (LIB_img _ Hx))). Qed.

Lemma LIB_A_of_munch : forall (m m' : mem) W, LIB_A m -> munch W m m' -> (forall x, in_ranges LIB_FP x -> outside W x) -> LIB_A m'.
Proof. intros m m' W LB MU HW. apply (LIB_A_loc m m' LB). intros a Ha. apply MU. apply HW. exact Ha. Qed.

Lemma LIB_A_pres_ex : forall live frames sp d n (m m' : mem), LIB_A m -> rt_pres_ex live frames sp d n m m' ->
  (forall x, in_ranges LIB_FP x -> ~ (d <= x < d + n)) -> LIB_A m'.
Proof.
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
  destruct EN as [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB].
  pose proof (shome_range RT AF Σ m _ _ HA HOME) as (F0 & FR1). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - eapply (shome_zsh_keep RT AF _ m m' _ _ _ (dl_S L) HOME S8 ZS HA'); [home_incl|]. intros a Ha Hfs. apply PR.
    + unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exact Hfs.
    + unfold wa. rewrite unsigned_lit by lia. apply HW. lia.
  - exact (LIB_A_pres_ex _ _ _ _ _ m m' LB PR HL).
Qed.

End Env.
