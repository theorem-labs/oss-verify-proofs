(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Side — the walk and side invariants through a fill and through a marker's own writes
      (J2-M2, RT side;             ,           )

    - Through a fill (any [StepPres] move that leaves [d_ts] alone): the slow walk's [ZRSideInv] ([side_fill], the
      inline argument of SwStep's [ds_step_finish]) and the fast walk's three ([m1_side_fill]).
    - Through a marker's own writes: [tr_align] and [tr_stored_block [] 0 0] are [set_bw] of the tree state, which
      no clause of [DsInv] or of the side invariants reads ([dsinv_set_bw], [dsinvP_set_bw], [m1_side_set_bw]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwInv Core.SwPend Core.ZRTreeState Core.DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Pend.
Local Open Scope Z_scope.

(** ** 1. Through a fill *)

Lemma side_fill : forall g toks s sf slid slid',
  StepPres g slid slid' (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) -> d_ts sf = d_ts s ->
  ZRSideInv g toks s -> ZRSideInv g toks sf.
Proof.
  intros g toks s sf slid slid' HP Ets (HTI & Hol & Hsl & Hfar & Hpend & Hsld & Hwok).
  pose proof (sp_ml _ _ _ _ _ _ _ HP) as Eml.
  pose proof (sp_ms _ _ _ _ _ _ _ HP) as Ems.
  pose proof (sp_ss _ _ _ _ _ _ _ HP) as Ess.
  pose proof (sp_bs _ _ _ _ _ _ _ HP) as Ebs.
  pose proof (sp_sslb _ _ _ _ _ _ _ HP) as Esslb.
  refine (conj _ (conj _ (conj _ (conj Hfar (conj _ (conj _ Hwok)))))).
  - rewrite Ets. exact HTI.
  - rewrite Ets. exact Hol.
  - rewrite Ets. exact Hsl.
  - unfold FarPend in *. rewrite Eml. intros H3. specialize (Hpend H3). lia.
  - unfold SldInv in *. intros Hb. destruct Esslb as [E|Hmd].
    + assert (Hb0 : ls_blockstart (d_ls s) < 0) by lia. specialize (Hsld Hb0). lia.
    + lia.
Qed.

Lemma m1_side_fill : forall g toks s sf slid slid',
  StepPres g slid slid' (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) -> d_ts sf = d_ts s ->
  m1_side g toks s -> m1_side g toks sf.
Proof.
  intros g toks s sf slid slid' HP Ets (Hs & Hf & Hwt). split; [|split; [|exact Hwt]].
  - intros E. exact (side_fill g toks s sf slid slid' HP Ets (Hs E)).
  - intros E. destruct (Hf E) as (HB & (Hma & Hpl & Hml) & HD).
    split; [exact (bsfloor_steppres _ _ _ _ _ _ _ HP HB)|].
    split; [unfold DfSide; rewrite (sp_ma _ _ _ _ _ _ _ HP), (sp_pl _ _ _ _ _ _ _ HP), (sp_ml _ _ _ _ _ _ _ HP);
            exact (conj Hma (conj Hpl Hml))|].
    rewrite Ets. exact HD.
Qed.

(** ** 2. Through a marker's own writes *)

Lemma dsinv_set_bw : forall g wrap slid Ins toks s b,
  DsInv g wrap slid Ins toks s -> DsInv g wrap slid Ins toks (setD_ts (set_bw b (d_ts s)) s).
Proof.
  intros g wrap slid Ins toks s b HI.
  destruct HI as [Hc Hw Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  constructor; try assumption.
Qed.

Lemma dsinvP_set_bw : forall g wrap slid Ins toks s b,
  DsInvP g wrap slid Ins toks s -> DsInvP g wrap slid Ins toks (setD_ts (set_bw b (d_ts s)) s).
Proof.
  intros g wrap slid Ins toks s b [HI HP]. split; [|exact HP].
  rewrite ins_view_ts. exact (dsinv_set_bw _ _ _ _ _ (ins_view s) b HI).
Qed.

Lemma m1_side_set_bw : forall g toks s b, m1_side g toks s -> m1_side g toks (setD_ts (set_bw b (d_ts s)) s).
Proof. intros g toks s b H. exact H. Qed.

Lemma tr_align_set_bw : forall ts, tr_align ts = set_bw (ts_bw (tr_align ts)) ts.
Proof. intros ts. reflexivity. Qed.

Lemma tr_stored0_set_bw : forall ts, tr_stored_block [] 0 0 ts = set_bw (ts_bw (tr_stored_block [] 0 0 ts)) ts.
Proof. intros ts. reflexivity. Qed.
