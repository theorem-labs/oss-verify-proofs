(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/ZA_ienv.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Env.
Variable RT : rt_sig.

Record ienvA (Σ : rts RT) (m : mem) (L : ilay) (s : inflate_state) (sp lo : Z) : Prop := mkIenvA {
  ie_art : ART RT Σ m;
  ie_mi : mem_inv asegs m;
  ie_stk : stk asegs m lo sp;
  ie_low : rt_sp0 RT Σ - STACK_WIN <= lo;
  ie_top : sp + 16 <= USTACK_TOP;
  ie_al16 : sp mod 16 = 0;
  ie_sp0 : sp <= rt_sp0 RT Σ;
  ie_live : forall c, In c (ichunks L s) -> In c (rt_live RT Σ);
  ie_frame : exists f k, In (f, k) (rt_frames RT Σ) /\ f <= il_S L /\ il_S L + 112 <= f + fs_size k - 8;
  ie_zsh : zsh asegs m (il_S L) 14;

  ie_frames : (length (rt_frames RT Σ) + 2 <= FRAMES_MAX)%nat
}.

Hypothesis AF : art_facts RT.

Lemma ienvA_state : forall Σ m L s sp lo, ienvA Σ m L s sp lo -> In (il_As L, ZI_SIZE) (rt_live RT Σ).
Proof. intros Σ m L s sp lo EN. apply (ie_live _ _ _ _ _ _ EN). unfold ichunks. apply in_or_app. right. left. reflexivity. Qed.

Lemma ienvA_win : forall Σ m L s sp lo, ienvA Σ m L s sp lo -> is_window_blk s <> None -> In (il_Aw L, ZI_WIN) (rt_live RT Σ).
Proof.
  intros Σ m L s sp lo EN NE. apply (ie_live _ _ _ _ _ _ EN). unfold ichunks.
  destruct (is_window_blk s); [apply in_or_app; left; left; reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma ienvA_geom : forall Σ m L s sp lo, ienvA Σ m L s sp lo ->
  0x7fff7f800000 <= lo /\ il_S L + 112 <= lo /\ il_As L + ZI_SIZE <= lo /\ (is_window_blk s <> None -> il_Aw L + ZI_WIN <= lo) /\ sp + 16 <= 2^47.
Proof using AF.
  intros Σ m L s sp lo EN. pose proof EN as [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR].
  pose proof (af_sp0_win RT AF Σ m HA) as W. pose proof (af_frames_range RT AF Σ m f k HA INf) as (_ & R1 & _).
  pose proof (af_live_range RT AF Σ m (il_As L) ZI_SIZE HA (ienvA_state _ _ _ _ _ _ EN)) as (_ & RS & _).
  unfold STACK_WIN, USTACK_TOP in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [| lia].
  intros NE. pose proof (af_live_range RT AF Σ m (il_Aw L) ZI_WIN HA (ienvA_win _ _ _ _ _ _ EN NE)) as (_ & RW & _). unfold STACK_WIN in RW. lia.
Qed.

End Env.
