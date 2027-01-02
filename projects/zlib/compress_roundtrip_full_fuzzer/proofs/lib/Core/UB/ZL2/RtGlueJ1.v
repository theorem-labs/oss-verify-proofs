(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * ZL2.RtGlueJ1 — J1-only facts the glue needs (          ,           ).  J1 is frozen (        , live).
    - [j1_frame_bytes]: a J1 frame is bytes (pc-inflate's J1Probe lemma of the same name, its proof text verbatim, with
      its three helpers; J1Probe is never shipped, so the glue carries its own copy).
    - [j1_flushpoint_app]: a flush point reads only the stream's first n bytes, so it survives appending. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE2.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


Lemma u8_byte : forall v, 0 <= u8 v < 256.
Proof. intros v. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma land255_byte : forall v, 0 <= Z.land v 255 < 256.
Proof.
  intros v. replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma be32_bytes : forall v, j1_bytes (be32 v).
Proof.
  intros v. unfold j1_bytes, be32.
  repeat (apply Forall_cons; [apply u8_byte|]). apply Forall_nil.
Qed.

Lemma le32_bytes : forall v, j1_bytes (zr_le32 v).
Proof.
  intros v. unfold j1_bytes, zr_le32.
  repeat (apply Forall_cons; [apply land255_byte|]). apply Forall_nil.
Qed.

Lemma j1_frame_bytes : forall f w enc X, J1Frame f w enc X -> j1_bytes enc.
Proof.
  intros f w enc X (_ & H). destruct f.
  - destruct H as (Hb & _). exact Hb.
  - destruct H as (b0 & b1 & body & ad & Hf & B0 & B1 & _ & _ & (Hb & _) & _). unfold ZlibFramed in Hf. subst enc.
    unfold j1_bytes in *. apply Forall_app. split.
    + apply Forall_cons; [exact B0|]. apply Forall_cons; [exact B1|]. apply Forall_nil.
    + apply Forall_app. split; [exact Hb | apply be32_bytes].
  - destruct H as (hd & body & E & _ & Hhd & (Hb & _)). subst enc. unfold j1_bytes in *.
    apply Forall_app. split.
    + repeat (apply Forall_cons; [lia|]). apply Forall_nil.
    + apply Forall_app. split; [exact Hhd|]. apply Forall_app. split; [exact Hb|].
      apply Forall_app. split; apply le32_bytes.
Qed.

Lemma j1_window_of_frame : forall f w enc X, J1Frame f w enc X -> j1_window_ok f w.
Proof. intros f w enc X (H & _). exact H. Qed.

Lemma firstn_skipn_app_le : forall (A : Type) (p q : list A) h k, (h + k <= length p)%nat ->
  firstn k (skipn h (p ++ q)) = firstn k (skipn h p).
Proof.
  intros A p q h k Hle. rewrite skipn_app.
  replace (h - length p)%nat with 0%nat by lia. cbn [skipn].
  rewrite firstn_app. rewrite length_skipn. replace (k - (length p - h))%nat with 0%nat by lia.
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Lemma j1_flushpoint_app : forall f p q n Xk, (n <= length p)%nat ->
  J1FlushPoint f p n Xk -> J1FlushPoint f (p ++ q) n Xk.
Proof.
  intros f p q n Xk Hn (Hh & B & T & E & D & HT). split; [exact Hh|].
  exists B, T. split; [|split; assumption].
  rewrite firstn_skipn_app_le by lia. exact E.
Qed.

(** The same for erratum 1's flush point (it reads the same prefix). *)
Lemma j1_flushpoint1_app : forall f p q n Xk, (n <= length p)%nat ->
  J1FlushPoint1 f p n Xk -> J1FlushPoint1 f (p ++ q) n Xk.
Proof.
  intros f p q n Xk Hn (Hh & B & T & E & D & HT). split; [exact Hh|].
  exists B, T. split; [|split; assumption].
  rewrite firstn_skipn_app_le by lia. exact E.
Qed.

(** The same for J1FlushPoint2 (r7): it reads the same prefix. *)
Lemma j1_flushpoint2_app : forall f p q n Xk, (n <= length p)%nat ->
  J1FlushPoint2 f p n Xk -> J1FlushPoint2 f (p ++ q) n Xk.
Proof.
  intros f p q n Xk Hn (Hh & B & T & k & E & D & HT). split; [exact Hh|].
  exists B, T, k. split; [|split; assumption].
  rewrite firstn_skipn_app_le by lia. exact E.
Qed.

End RtBudS.
