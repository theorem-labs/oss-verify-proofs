(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 5 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface D_clx L_libA Zlib_iface ZG_dview ZG_drep ZA_kit.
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

End Env.
