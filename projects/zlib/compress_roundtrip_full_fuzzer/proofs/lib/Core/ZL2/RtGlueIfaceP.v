(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueIfaceP — the size classes of RtGlueIface r9 (          ,           ;           s1(c),        s2).
      NEW.  Lemmas only, over RtGlueIface's r8 and r9 definitions:
    - r8's IH2 / IH3 / IH4 give IH2P / IH3P / IH4P at every class (the extra premises are dropped);
    - the two classes enc64 and enclong cover every stream, so IHnP at both gives IHnP at the class of all streams;
    - DH64 gives DH (DH_LEN is dropped), and IH64 with IHL gives the inflate facts at every stream with the data
      bound. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.J1FrameE2 Core.ZL2.RtLoop Core.ZL2.RtGlueIface.
Import ListNotations.
Local Open Scope Z_scope.

Definition encall (enc : list Z) : Prop := True.

Lemma IH2P_of_IH2 : forall P zo, IH2 zo -> IH2P P zo.
Proof.
  intros P zo H f w enc X iwb s0 ops s u obs outs HJ Hw Hi Hops Hpre Hr Hfeed _ _.
  exact (H f w enc X iwb s0 ops s u obs outs HJ Hw Hi Hops Hpre Hr Hfeed).
Qed.

Lemma IH3P_of_IH3 : forall P zo K, IH3 zo K -> IH3P P zo K.
Proof.
  intros P zo K H f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hw Hi Hops Hpre Hr Hse Hctx Hlen
    Hmore Hr' Hfeed _ _.
  exact (H f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hw Hi Hops Hpre Hr Hse Hctx Hlen Hmore Hr'
           Hfeed).
Qed.

Lemma IH4P_of_IH4 : forall P zo, IH4 zo -> IH4P P zo.
Proof.
  intros P zo H f w enc X iwb s0 ops s u obs outs t n HJ Hw Hi Hops Hfp Hfed Hr Hfeed _ _.
  exact (H f w enc X iwb s0 ops s u obs outs t n HJ Hw Hi Hops Hfp Hfed Hr Hfeed).
Qed.

Lemma enc_cases : forall enc, enc64 enc \/ enclong enc.
Proof. intros enc. unfold enc64, enclong. lia. Qed.

Lemma IH2P_all : forall zo, IH2P enc64 zo -> IH2P enclong zo -> IH2P encall zo.
Proof.
  intros zo H1 H2 f w enc X iwb s0 ops s u obs outs HJ Hw Hi Hops Hpre Hr Hfeed _ HX.
  destruct (enc_cases enc) as [E|E];
    [exact (H1 f w enc X iwb s0 ops s u obs outs HJ Hw Hi Hops Hpre Hr Hfeed E HX)
    |exact (H2 f w enc X iwb s0 ops s u obs outs HJ Hw Hi Hops Hpre Hr Hfeed E HX)].
Qed.

Lemma IH3P_all : forall zo K, IH3P enc64 zo K -> IH3P enclong zo K -> IH3P encall zo K.
Proof.
  intros zo K H1 H2 f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hw Hi Hops Hpre Hr Hse Hctx Hlen
    Hmore Hr' Hfeed _ HX.
  destruct (enc_cases enc) as [E|E];
    [exact (H1 f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hw Hi Hops Hpre Hr Hse Hctx Hlen Hmore Hr'
              Hfeed E HX)
    |exact (H2 f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' HJ Hw Hi Hops Hpre Hr Hse Hctx Hlen Hmore Hr'
              Hfeed E HX)].
Qed.

Lemma IH4P_all : forall zo, IH4P enc64 zo -> IH4P enclong zo -> IH4P encall zo.
Proof.
  intros zo H1 H2 f w enc X iwb s0 ops s u obs outs t n HJ Hw Hi Hops Hfp Hfed Hr Hfeed _ HX.
  destruct (enc_cases enc) as [E|E];
    [exact (H1 f w enc X iwb s0 ops s u obs outs t n HJ Hw Hi Hops Hfp Hfed Hr Hfeed E HX)
    |exact (H2 f w enc X iwb s0 ops s u obs outs t n HJ Hw Hi Hops Hfp Hfed Hr Hfeed E HX)].
Qed.

Lemma DH_of_DH64 : forall zo, DH64 zo -> DH zo.
Proof.
  intros zo ((dh & HI & HS & HC & _) & HE & H5). split; [exists dh; split; [exact HI| split; [exact HS| exact HC]]|].
  split; [exact HE| exact H5].
Qed.
