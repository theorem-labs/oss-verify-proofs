(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BR/A/ZAr_envL.v from W5AR/A/ZAr_envL.v, stage md5                                  *)
(** * W5BR.A.ZAr_envL — the deflate environment at every geometry, without the init kits
      (mmap-port,           ; split out of W5AC/A/ZAr_env, which Require-Exports it)

    - [denvAG]: W5A/A/ZA_env's [denvA] with the state's chunk list at the walk's sizes ([dchunksAG L WS HS LB]);
    - [dr_WAG]: deflateReset's footprint (frames, the stream, the state's first 212 bytes, the head array);
    - [ag_blocksAG_of_pw], [denvA_AG], [denvAG_geom].
    Why the split: ZAr_env loads W5AC/A/ZAr_dinit_kit -> P/Z_dinit_kit -> P/Zh_kit -> Malloc/Malloc_iface ->
    Lib/SFModel, and Lib/SFModel globally redefines ZBridge's [zs_wrap_in] to the [Z.land] form.  The deflate-body
    twin (      ) needs only this environment, so it Requires this file and never loads            , like its c13
    source.  The text below is ZAr_env's, moved unchanged.  NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.

Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** W5A/A/ZG_drep.ag_blocks_of_pw at the state's own sizes *)
Lemma ag_blocksAG_of_pw : forall I (P : Z -> Prop) (m m' : mem) L s,
  dlay_okAG I L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) ->
  (forall a : word, P (bv_unsigned a) -> m' a = m a) ->
  (forall x, in_dblocksAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) x -> P x) -> ag_blocksAG m m' L s.
Proof.
  intros I P m m' L s HL H HP a Ha.
  destruct (lag_s _ _ _ _ _ HL) as (s1 & _ & s2 & _). destruct (lag_w _ _ _ _ _ HL) as (w1 & _ & w2 & _).
  destruct (lag_p _ _ _ _ _ HL) as (p1 & _ & p2 & _). destruct (lag_h _ _ _ _ _ HL) as (h1 & _ & h2 & _).
  destruct (lag_b _ _ _ _ _ HL) as (b1 & _ & b2 & _).
  apply H. unfold wa. rewrite unsigned_lit by (unfold in_dblocksAG in Ha; lia). apply HP. exact Ha.
Qed.

Definition dr_WAG (L : dlay) (HS lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ah L, dl_Ah L + 2 * HS)].

Section EnvG.
Variable RT : rt_sig.

Record denvAG (Σ : rts RT) (m : mem) (L : dlay) (WS HS LB : Z) (sp lo : Z) : Prop := mkDenvAG {
  deg_art : ART RT Σ m;
  deg_mi : mem_inv asegs m;
  deg_stk : stk asegs m lo sp;
  deg_low : rt_sp0 RT Σ - STACK_WIN <= lo;
  deg_top : sp + 16 <= USTACK_TOP;
  deg_al16 : sp mod 16 = 0;
  deg_sp0 : sp <= rt_ceil RT Σ;
  deg_live : forall c, In c (dchunksAG L WS HS LB) -> In c (rt_live RT Σ);
  deg_frame : shome (rt_live RT Σ) (rt_frames RT Σ) (dchunksAG L WS HS LB) (dl_S L);
  deg_zsh : zsh asegs m (dl_S L) 14;
  deg_frames : (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat;
  deg_lib : LIB_A m
}.

(** gzio's environment is the 32768 / 32768 / 16384 instance *)
Lemma denvA_AG : forall Σ m L sp lo, denvA RT Σ m L sp lo <-> denvAG Σ m L 32768 32768 16384 sp lo.
Proof. intros Σ m L sp lo. split; intros []; constructor; assumption. Qed.

Hypothesis AF : art_facts RT.

(** W5A/A/ZA_env.denvA_geom at the walk's sizes *)
Lemma denvAG_geom : forall Σ m L WS HS LB sp lo, denvAG Σ m L WS HS LB sp lo ->
  0x7fff7f800000 <= lo /\ dl_S L + 112 <= lo /\ dl_As L + 5968 <= lo /\ dl_Aw L + 2 * WS <= lo /\ dl_Ap L + 2 * WS <= lo
  /\ dl_Ah L + 2 * HS <= lo /\ dl_Ab L + 4 * LB <= lo /\ sp + 16 <= 2^47.
Proof using AF.
  intros Σ m L WS HS LB sp lo [HA MI ST LOW TOP AL SP0 LV HOME ZS FR LB'].
  pose proof (af_sp0_win RT AF Σ m HA) as W. pose proof (shome_range RT AF Σ m _ _ HA HOME) as (_ & R1).
  assert (G : forall p n, In (p, n) (dchunksAG L WS HS LB) -> p + n <= lo).
  { intros p n Hin. pose proof (af_live_range RT AF Σ m p n HA (LV _ Hin)) as (_ & R & _). lia. }
  unfold STACK_WIN, USTACK_TOP in *.
  split; [lia|]. split; [lia|].
  split; [apply G; do 4 right; left; reflexivity|]. split; [apply G; do 3 right; left; reflexivity|].
  split; [apply G; do 2 right; left; reflexivity|]. split; [apply G; right; left; reflexivity|].
  split; [apply G; left; reflexivity| lia].
Qed.

End EnvG.
