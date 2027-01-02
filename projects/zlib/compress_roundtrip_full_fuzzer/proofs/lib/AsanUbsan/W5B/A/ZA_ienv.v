(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [N4a]         P4             W5B twin = r9b                 (md5                                 ;           ) with W5A -> W5B module paths and RtImageA -> RtImageB; the both lineage had left this text equal to c14 W5A (                    ) *)
(* [N4a]                     c14 W5A/A/ZA_ienv.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (1) *)
(* w5a-carry (            ): A/ZA_ienv.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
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

Lemma ienvA_win : forall Σ m L s sp lo, ienvA Σ m L s sp lo -> is_window_blk s <> None -> In (il_Aw L, (iwsz s)) (rt_live RT Σ).
Proof.
  intros Σ m L s sp lo EN NE. apply (ie_live _ _ _ _ _ _ EN). unfold ichunks.
  destruct (is_window_blk s); [apply in_or_app; left; left; reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma ienvA_geom : forall Σ m L s sp lo, ienvA Σ m L s sp lo ->
  0x7fff7f800000 <= lo /\ il_S L + 112 <= lo /\ il_As L + ZI_SIZE <= lo /\ (is_window_blk s <> None -> il_Aw L + (iwsz s) <= lo) /\ sp + 16 <= 2^47.
Proof using AF.
  intros Σ m L s sp lo EN. pose proof EN as [HA MI ST LOW TOP AL SP0 LV (f & k & INf & F1 & F2) ZS FR].
  pose proof (af_sp0_win RT AF Σ m HA) as W. pose proof (af_frames_range RT AF Σ m f k HA INf) as (_ & R1 & _).
  pose proof (af_live_range RT AF Σ m (il_As L) ZI_SIZE HA (ienvA_state _ _ _ _ _ _ EN)) as (_ & RS & _).
  unfold STACK_WIN, USTACK_TOP in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [| lia].
  intros NE. pose proof (af_live_range RT AF Σ m (il_Aw L) (iwsz s) HA (ienvA_win _ _ _ _ _ _ EN NE)) as (_ & RW & _). unfold STACK_WIN in RW. lia.
Qed.

End Env.
