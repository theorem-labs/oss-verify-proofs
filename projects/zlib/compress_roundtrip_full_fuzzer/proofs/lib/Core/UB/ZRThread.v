(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of ZRThread.v (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * ZRThread — the tree-state invariant and its cash-out at a flush.

    OWNER: q5-emitter (zlib z-repro campaign,           ).  ThreadSeam
    discharge, part 2: [ZRTreeInv] (blcount support, BL freqs zero,
    all three length arrays nonnegative) implies [ZR_DynEntry] at the
    same state, modulo one residual (the [TK_D] maxcode lower bound,
    [ZR_MaxcD]).  Part 3 threads [ZRTreeInv] along the walk. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream
  Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Deflate Core.Spec.PngModel.Trees Core.Spec.PngModel.BuildTree
  Core.Spec.PngModel.BuildChain Core.Spec.PngModel.BtBlSide Core.Spec.PngModel.BtItem6b Core.Spec.PngModel.CresChain
  Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZREmitBody.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRTreeFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRTreeState.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

(** RESOLVED (          ): the     repair train. [bt_loop] writes
    internal-node frequencies at [BL_CODES <=] slots that nothing ever
    clears, so only the in-range form is true at reachable states; the
    keystone premises are weakened to match (g1's ScanR [_r] family +
    [build_bl_tree_mbi3_r]), and this predicate now spells the canon
    [0 <= i < 19] literal.  The historical all-indices spelling is
    recoverable from git; nothing consumes it. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition ZR_BlfAll (ts : TSt) : Prop :=
  forall i, 0 <= i < 19 -> t_freq (ts_trees ts TK_BL) i = 0.

(** The one residual: the distance tree's maxcode after the two builds.
    (zlib's [bt_force2] guarantees it; own derivation pending.) *)
Definition ZR_MaxcD (ts : TSt) : Prop :=
  1 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D.

(* ==========================================================================
   2.  The invariant implies the dynamic arm's entry facts.
   ========================================================================== *)

Local Lemma zrth_ol_trees : forall v s, ts_trees (set_optlen v s) = ts_trees s.
Proof. reflexivity. Qed.
Local Lemma zrth_ol_blcount : forall v s, ts_blcount (set_optlen v s) = ts_blcount s.
Proof. reflexivity. Qed.

Theorem treeinv_dynentry : forall ts,
  ZRTreeInv ts ->
  ZR_BlfAll ts ->
  ZR_MaxcD ts ->
  ZR_DynEntry ts.
Proof.
  intros ts (Hblc & Hblf0 & HdlL & HdlD & HdlBL) Hblf Hmaxc.
  unfold ZR_DynEntry.
  (* the L build *)
  assert (D4 : forall b, b < 0 \/ 15 < b ->
      ts_blcount (build_tree TK_L ts) b = 0).
  { apply build_tree_blc_support; [| |vm_compute; reflexivity..|exact Hblc].
    - vm_compute. split; intro K; discriminate K.
    - vm_compute. split; intro K; discriminate K. }
  assert (D5 : DlNn (ts_trees (build_tree TK_L ts) TK_L))
    by (apply build_tree_dl; exact HdlL).
  (* the D build *)
  assert (D6 : forall b, b < 0 \/ 15 < b ->
      ts_blcount (build_tree TK_D (build_tree TK_L ts)) b = 0).
  { apply build_tree_blc_support; [| |vm_compute; reflexivity..|exact D4].
    - vm_compute. split; intro K; discriminate K.
    - vm_compute. split; intro K; discriminate K. }
  assert (HdlD' : DlNn (ts_trees (build_tree TK_L ts) TK_D)).
  { intro i.
    rewrite build_tree_tree_other by (vm_compute; intro K; discriminate K).
    exact (HdlD i). }
  assert (D7 : DlNn (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D))
    by (apply build_tree_dl; exact HdlD').
  (* the BL build inside [build_bl_tree] *)
  assert (HblBL' : DlNn (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_BL)).
  { intro i.
    rewrite build_tree_tree_other by (vm_compute; intro K; discriminate K).
    rewrite build_tree_tree_other by (vm_compute; intro K; discriminate K).
    exact (HdlBL i). }
  assert (D6' := D6).
  set (s1D := build_tree TK_D (build_tree TK_L ts)) in *.
  assert (D9 : forall b, b < 0 \/ 15 < b ->
      ts_blcount (snd (build_bl_tree s1D)) b = 0).
  { intros b Hb. unfold build_bl_tree. cbv zeta. cbn [snd]. rewrite zrth_ol_blcount.
    match goal with
    | |- ts_blcount (build_tree TK_BL ?X) b = 0 =>
        revert b Hb;
        apply (build_tree_blc_support TK_BL X)
    end.
    - vm_compute. split; intro K; discriminate K.
    - vm_compute. split; intro K; discriminate K.
    - vm_compute. reflexivity.
    - intros b Hb.
      unfold set_tree, set_trees. cbn [ts_blcount].
      apply D6. exact Hb. }
  assert (D10 : forall i, 0 <= t_len
      (ts_trees (snd (build_bl_tree s1D)) TK_BL) i).
  { unfold build_bl_tree. cbv zeta. cbn [snd]. rewrite zrth_ol_trees.
    match goal with
    | |- forall i, 0 <= t_len (ts_trees (build_tree TK_BL ?X) TK_BL) i =>
        apply (build_tree_dl TK_BL X)
    end.
    intro i.
    rewrite set_tree_same.
    unfold scan_tree. cbn [snd].
    rewrite scan_go_len.
    rewrite set_tree_same.
    rewrite scan_go_len.
    exact (HblBL' i). }
  repeat (split; [assumption|]).
  assumption.
Qed.


(** The maxcode residual holds UNCONDITIONALLY: [bt_force2] always
    leaves at least two heap entries, and the census then puts the
    distance tree's maxcode at 1 or higher. *)
Theorem maxcd_all : forall ts, ZR_MaxcD ts.
Proof.
  intro ts. unfold ZR_MaxcD.
  apply build_tree_maxc_ge1.
  vm_compute. split; intro K; discriminate K.
Qed.


(** Per-event: the threaded invariant plus the (repair-pending) BlfAll
    residual give the whole dyn-entry bundle — pack-independent. *)
Lemma dynentries_from_invariants : forall evs,
  Forall (fun ev => ZRTreeInv (d_ts (fe_s ev))) evs ->
  Forall (fun ev => ZR_BlfAll (d_ts (fe_s ev))) evs ->
  Forall (fun ev => ZR_DynEntry (d_ts (fe_s ev))) evs.
Proof.
  induction evs as [|ev evs IH]; intros HTI HBl; [constructor|].
  inversion HTI as [|? ? HTh HTt]; subst.
  inversion HBl as [|? ? HBh HBt]; subst.
  constructor.
  - apply treeinv_dynentry; [exact HTh | exact HBh | apply maxcd_all].
  - apply IH; [exact HTt | exact HBt].
Qed.

End RtBudS.
