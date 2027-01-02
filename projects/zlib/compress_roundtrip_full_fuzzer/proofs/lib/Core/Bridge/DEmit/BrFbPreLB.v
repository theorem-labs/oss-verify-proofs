(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                        with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrFbPre — pair D22, the tree phase: S5's trees at the branch
    point against RT's.

    S5 builds the literal and distance trees and then the bit-length tree
    ([FlushBlockModel.build_bl_tree_tfb]: [ov_X6], [ov_mb]); RT runs the same
    three steps ([rt_tp]).  The pairs are [BrBuildTreeLB.br_build_tree] twice
    and [BrBlTreeLB.br_build_bl_tree_x3]; their side conditions are the facts
    of S5's [Z.RefDeflSafeE3.tree_phase], which S5 proves from [fb_entry].  The
    tree phase writes no bits and no symbols on either side, so the bit writer
    and the symbol buffer carry over. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.RefDeflSafeE3 ubsan_halts.Z.RefDeflSafeE5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrSendAllLB Core.Bridge.DEmit.BrFbKitLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrBuildTreeLB
  Core.Bridge.DEmit.BrBlTreeLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** RT's tree phase. *)
Definition rt_tp (ts : PngModel.Trees.TSt) : Z * PngModel.Trees.TSt :=
  PngModel.Trees.build_bl_tree (PngModel.Trees.build_tree PngModel.Trees.TK_D (PngModel.Trees.build_tree
    PngModel.Trees.TK_L ts)).

(** Pair projections by rewriting.  A [cbn] leaves a conversion
    [snd (X6, mb) == mb] for the kernel, which unfolds S5's [tfb_mb]
    (declared [Strategy expand]) first and evaluates the tree phase. *)
Lemma fst_pair' : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pair' : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

Theorem br_fb_trees : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  trel (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (snd (rt_tp (RtDeflate14.d_ts t))) /\ ubsan_halts.Z.DeflateOverlay.ov_mb s
    = fst (rt_tp (RtDeflate14.d_ts t))
  /\ ubsan_halts.Z.TreeModel.tree_lens (ubsan_halts.Z.DeflateOverlay.ov_X6 s) /\ bw_rel
    (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (PngModel.Trees.ts_bw (snd (rt_tp (RtDeflate14.d_ts t))))
  /\ PngModel.Trees.ts_symbuf (snd (rt_tp (RtDeflate14.d_ts t))) = PngModel.Trees.ts_symbuf (RtDeflate14.d_ts t)
  /\ PngModel.Trees.ts_symnext (snd (rt_tp (RtDeflate14.d_ts t))) = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast) as FE.
  pose proof (ubsan_halts.Z.RefDeflSafeE3.tree_phase s (ubsan_halts.Z.RefDeflSafeE5.OP s last FE)) as TP.
  destruct Hrel as (_ & _ & Hb & _ & Ht & _).
  (* the trees *)
  assert (HT0 : trel (ubsan_halts.Z.FlushBlockModel.tfb_X0 s) (RtDeflate14.d_ts t)) by (apply (trel_nbw s); [apply
    nbw_X0 | exact Ht]).
  assert (HL0 : ubsan_halts.Z.TreeModel.tree_lens (ubsan_halts.Z.FlushBlockModel.tfb_X0 s)) by (apply (tree_lens_nbw s);
    [apply nbw_X0 | exact (ec_tl _ Hem)]).
  pose proof (BrBuildTreeLB.br_build_tree _ _ ubsan_halts.Z.DeflateState.TL HT0 HL0 (ubsan_halts.Z.RefDeflSafeE3.tp_h1 _
    TP)) as T1.
  pose proof (BrBuildTreeLB.br_build_tree_lens _ _ ubsan_halts.Z.DeflateState.TL HT0 HL0
    (ubsan_halts.Z.RefDeflSafeE3.tp_h1 _ TP)) as L1.
  cbn [tk_of] in T1.
  pose proof (BrBuildTreeLB.br_build_tree _ _ ubsan_halts.Z.DeflateState.TD T1 L1 (ubsan_halts.Z.RefDeflSafeE3.tp_h2 _
    TP)) as T2.
  pose proof (BrBuildTreeLB.br_build_tree_lens _ _ ubsan_halts.Z.DeflateState.TD T1 L1
    (ubsan_halts.Z.RefDeflSafeE3.tp_h2 _ TP)) as L2.
  cbn [tk_of] in T2.
  pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_h3 _ TP) as H3. pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_lmax _ TP) as
    Hlm. pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_h4 _ TP) as H4.
  pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_h7 _ TP) as H7. pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_dmax _ TP) as
    Hdm. pose proof (ubsan_halts.Z.RefDeflSafeE3.tp_h8 _ TP) as H8.
  unfold ubsan_halts.Z.DeflateState.L_CODES in Hlm. unfold ubsan_halts.Z.DeflateState.D_CODES in Hdm.
  assert (HsL : scan_ok (ubsan_halts.Z.DeflateOverlay.ov_X2 s) ubsan_halts.Z.DeflateState.TL
    (ubsan_halts.Z.DeflateState.ds_l_max_code (ubsan_halts.Z.DeflateOverlay.ov_X2 s))).
  { split; [discriminate|]. cbn [ubsan_halts.Z.TreeModel.tsize]. rewrite H3. split; [lia|]. split; [lia|]. rewrite <-
    H3. exact H4. }
  assert (HmcL : ubsan_halts.Z.DeflateState.ds_l_max_code (ubsan_halts.Z.DeflateOverlay.ov_X2 s) <
    ubsan_halts.Z.DeflateState.L_CODES) by (rewrite H3; unfold ubsan_halts.Z.DeflateState.L_CODES; lia).
  assert (HsD1 : scan_ok (ubsan_halts.Z.DeflateOverlay.ov_X3 s) ubsan_halts.Z.DeflateState.TD
    (ubsan_halts.Z.DeflateState.ds_d_max_code (ubsan_halts.Z.DeflateOverlay.ov_X3 s))).
  { split; [discriminate|]. cbn [ubsan_halts.Z.TreeModel.tsize]. rewrite H7. split; [lia|]. split; [lia|]. rewrite <-
    H7. exact H8. }
  pose proof (BrBlTreeLB.br_build_bl_tree_x3 (ubsan_halts.Z.DeflateOverlay.ov_X2 s) _ T2 L2 HsL HmcL HsD1
    (ubsan_halts.Z.RefDeflSafeE3.tp_h11 _ TP)) as (E & T6 & L6).
  change (ubsan_halts.Z.DeflateOverlay.ov_X2 s) with (ubsan_halts.Z.Trees.build_tree (ubsan_halts.Z.Trees.build_tree
    (ubsan_halts.Z.FlushBlockModel.tfb_X0 s) ubsan_halts.Z.DeflateState.TL) ubsan_halts.Z.DeflateState.TD) in E, T6, L6.
  rewrite (ubsan_halts.Z.FlushBlockModel.build_bl_tree_tfb (ubsan_halts.Z.FlushBlockModel.tfb_X0 s)) in E, T6, L6.
  rewrite snd_pair' in E. rewrite fst_pair' in T6, L6.
  (* the frames *)
  destruct (rt_bbl_frame (PngModel.Trees.build_tree PngModel.Trees.TK_D (PngModel.Trees.build_tree PngModel.Trees.TK_L
    (RtDeflate14.d_ts t)))) as (F1 & F2 & F3).
  destruct (BrBuildTreeLB.rt_build_tree_frame PngModel.Trees.TK_L (RtDeflate14.d_ts t)) as (G1 & G2 & _ & G4).
  destruct (BrBuildTreeLB.rt_build_tree_frame PngModel.Trees.TK_D (PngModel.Trees.build_tree PngModel.Trees.TK_L
    (RtDeflate14.d_ts t))) as (K1 & K2 & _ & K4).
  cbv zeta in G1, G2, G4, K1, K2, K4.
  pose proof (ubsan_halts.Z.RefDeflSafeE5.X6n s last FE) as (P1 & P2 & P3 & P4 & _ & _ & P7 & _).
  unfold rt_tp. rewrite F1, F2, F3, K1, K2, K4, G1, G2, G4.
  split; [exact T6|]. split; [exact E|]. split; [exact L6|].
  split; [|split; reflexivity].
  destruct Hb as ((B1 & B2 & B3 & B4) & B5 & B6).
  rewrite (ec_pout _ Hem) in B3, B4. rewrite (ec_pending _ Hem) in B3, B4.
  unfold bw_rel, pend_rel. rewrite P1, P2, P3, P4, P7.
  split; [split; [lia | split; [lia | split; [exact B3 | exact B4]]] | split; assumption].
Qed.

