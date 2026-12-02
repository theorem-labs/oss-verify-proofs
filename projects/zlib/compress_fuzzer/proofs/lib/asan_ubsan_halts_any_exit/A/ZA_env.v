(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (TPRE holds the stack from rt_sp0 - STACK_WOK, the bottom of the stack the launch zero-maps, instead of rt_sp0 - STACK_WIN, and the stack floor lo follows; the atexit, init and checked_src_live premises rt_sp0 - STACK_WIN <= lo are proved from STACK_WOK <= STACK_WIN). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/BgA/D_tr1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 96 of its 103 lines of code are new or changed and 392 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface D_clx L_libA Zlib_iface ZG_dview ZG_drep ZA_kit.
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
  de_sp0 : sp <= rt_sp0 RT Σ;
  de_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ);
  de_frame : exists f k, In (f, k) (rt_frames RT Σ) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8;
  de_zsh : zsh asegs m (dl_S L) 14;
  de_frames : (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat;

  de_lib : LIB_A m
}.

Definition dpostA (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (cost : Z) (m : mem) (K : word -> mem -> Prop) : config -> Prop :=
  fun c => exists Σ' : rts RT,
    ASTA RT Σ' PMc (fun ms => exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) W m m'
         /\ K v m') c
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
  - apply (zsh_agree asegs m m' (dl_S L) 14 ZS). intros a Ha. apply PR.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf|].
      pose proof (shad_mono f (dl_S L) F1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
      rewrite (shad_add8 (dl_S L) 14 S8) in M2. lia.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. apply HW. lia.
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
  destruct EN as [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR LB].
  pose proof (af_frames_range RT AF Σ m f k HA INf) as (F0 & FR1 & _). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (shad_range (dl_S L) ltac:(unfold USTACK_TOP, STACK_WIN in *; lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  constructor; try assumption.
  - exists f, k. split; [exact INf| split; [exact F1| exact F2]].
  - apply (zsh_agree asegs m m' (dl_S L) 14 ZS). intros a Ha. apply PR.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. right; right; right; right. exists f, k. split; [exact INf|].
      pose proof (shad_mono f (dl_S L) F1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
      rewrite (shad_add8 (dl_S L) 14 S8) in M2. lia.
    + unfold wa. change (Z.of_nat 14) with 14 in Ha. rewrite unsigned_lit by lia. apply HW. lia.
  - exact (LIB_A_pres_ex _ _ _ _ _ m m' LB PR HL).
Qed.

End Env.
