(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.P.ZAr_dinit_model — deflateInit2_'s model state at every wrap, window and memory level, and the decoding of
      deflateInit2_'s windowBits argument (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2)

    [dinitAR_of G wrap wb ml lv st] is RefDeflSafeI5b.dFg at all of its arguments: wrap 0 (raw), 1 (zlib) or 2
    (gzip), window bits [wb], memory level [ml].  gzio's [dinitG_of] (wrap 1, 15, 8, strategy 0) is an instance by
    reflexivity ([dinitAR_gzio]); dict's [dinit2G_of] (wrap 1) is [dinitAR_of G 1] by the same definition.

    [arm_wrap] / [arm_wbits] are what deflateInit2_ makes of its windowBits argument [wba] on the ASan round-trip
    image (RtImageB, deflateInit2_ at        ), read from the code:
    - [wba < 0] (        -> the out-of-line raw arm        ): wrap 0, window -wba; [wba < -15] fails (bltu -15);
    - [0 <= wba < 16]: wrap 1, window wba;
    - [wba >= 16] (        ..        ): wrap 2, window wba - 16;
    - then the common checks (        ..        ): the window must be 8..15, and 8 only at wrap 1;
    - after the state's allocation (       ): window 8 is raised to 9.
    [arm_ok] is exactly the accepted set: raw -15..-9, zlib 8..15, gzip 25..31.  Image-free.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_dinit_model Asan.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dinitAR_of (G : N -> Z -> Z) (wrap wb ml lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml lv st 8.

(** gzio's deflateInit_ model is the zlib / 15 / 8 / strategy-0 instance. *)
Lemma dinitAR_gzio : forall G lv, dinitAR_of G 1 15 8 lv 0 = dinitG_of G lv.
Proof. reflexivity. Qed.

(** deflateInit2_'s decoding of its windowBits argument. *)
Definition arm_wrap (wba : Z) : Z := if wba <? 0 then 0 else if wba <? 16 then 1 else 2.

Definition arm_w (wba : Z) : Z := if wba <? 0 then - wba else if wba <? 16 then wba else wba - 16.

Definition arm_wbits (wba : Z) : Z := if arm_w wba =? 8 then 9 else arm_w wba.

Definition arm_ok (wba : Z) : Prop := (-15 <= wba <= -9) \/ (8 <= wba <= 15) \/ (25 <= wba <= 31).

Lemma arm_ok_cases : forall wba, arm_ok wba ->
  (arm_wrap wba = 0 /\ arm_w wba = - wba /\ 9 <= arm_w wba <= 15)
  \/ (arm_wrap wba = 1 /\ arm_w wba = wba /\ 8 <= arm_w wba <= 15)
  \/ (arm_wrap wba = 2 /\ arm_w wba = wba - 16 /\ 9 <= arm_w wba <= 15).
Proof.
  intros wba [H | [H | H]]; unfold arm_wrap, arm_w.
  - left. destruct (Z.ltb_spec wba 0); [| lia]. lia.
  - right; left. destruct (Z.ltb_spec wba 0); [lia |]. destruct (Z.ltb_spec wba 16); [| lia]. lia.
  - right; right. destruct (Z.ltb_spec wba 0); [lia |]. destruct (Z.ltb_spec wba 16); [lia |]. lia.
Qed.

Lemma arm_wbits_range : forall wba, arm_ok wba -> 9 <= arm_wbits wba <= 15.
Proof.
  intros wba H. unfold arm_wbits.
  destruct (arm_ok_cases wba H) as [(_ & _ & R) | [(_ & _ & R) | (_ & _ & R)]];
    destruct (Z.eqb_spec (arm_w wba) 8); lia.
Qed.

Lemma arm_wrap_range : forall wba, 0 <= arm_wrap wba <= 2.
Proof. intros wba. unfold arm_wrap. destruct (wba <? 0); [lia |]. destruct (wba <? 16); lia. Qed.

(** The window is 8 only at wrap 1 (the         ..         check). *)
Lemma arm_w8_zlib : forall wba, arm_ok wba -> arm_w wba = 8 -> arm_wrap wba = 1.
Proof.
  intros wba H E. destruct (arm_ok_cases wba H) as [(W & _ & R) | [(W & _ & R) | (W & X & R)]]; lia.
Qed.
