(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Fixed Require Import Spec Store.
Local Open Scope Z_scope.

Definition ready L m := holds (Resource.footprint (supply L)) m.
Definition with_frame L m F :=
  holds (Resource.footprint (Resource.sep (supply L) (Resource.own F))) m.
Definition contract L m (trace : heap -> Prop) :=
  forall F, with_frame L m F ->
    let n := write L model m in trace n /\ holds (star (payload L) F) n.

Lemma mapped_after L m :
  holds (payload L) m -> holds (payload L) (write L model m).
Proof.
  intros [D [Table Side]]. split; [exact D|].
  destruct L as [p lf df [last mode|segs sp ra shadow]]; split; intros x X;
    cbn [write state route]; unfold store; repeat apply wbytes_grows;
    first [exact (Table x X)|exact (Side x X)].
Qed.

Theorem lift L m (trace : heap -> Prop) :
  fits L -> (ready L m -> trace (write L model m)) -> contract L m trace.
Proof.
  intros Bounds Run F Own.
  destruct (proj1 (Resource.combine _ _ _) Own) as (D & Ready & Live & _).
  split; [exact (Run Ready)|]. split; [exact D|]. split.
  - exact (mapped_after L m (proj1 Ready)).
  - exact (frame _ _ _ _ D (footprint L model m Bounds) Live).
Qed.

Theorem lower L m trace : contract L m trace -> ready L m -> trace (write L model m).
Proof.
  intros Run Ready. refine (proj1 (Run emp _)).
  apply (proj2 (Resource.combine _ _ _)). exact (conj (fun _ _ H => H) (conj Ready (conj I I))).
Qed.

Theorem call L m trace (C : contract L m trace) F s :
  with_frame L m F ->
  let n := write L (view (fixedtables s)) m in
  trace n /\ holds (star (payload L) F) n.
Proof. rewrite fixed. apply C. Qed.

Lemma arm_ready p lf df last mode (m : heap) :
  (forall x, p + 8 <= bv_unsigned x < p + 16 -> m x <> None) ->
  (forall x, p + 120 <= bv_unsigned x < p + 144 -> m x <> None) ->
  ready (bind p lf df (arm last mode)) m.
Proof.
  intros Side Table. split; [|exact I]. split; [intros x A B; cbn in A,B; lia|].
  split; [exact Table|]. intros x X. apply Side. cbn in X. lia.
Qed.

Lemma callee_ready p lf df segs sp ra (shadow : Z -> Z) (m : heap) :
  (sp <= p + 120 \/ p + 144 <= sp - 8) ->
  (forall x, sp - 8 <= bv_unsigned x < sp -> m x <> None) ->
  (forall x, p + 120 <= bv_unsigned x < p + 144 -> m x <> None) ->
  cell segs m (shadow (p + 120)) 1 0 -> cell segs m (shadow (p + 128)) 1 0 ->
  cell segs m (shadow (p + 136)) 1 0 ->
  ready (bind p lf df (callee segs sp ra shadow)) m.
Proof.
  intros Sep Stack Table A B C. split; [|exact (conj A (conj B C))].
  split; [intros x X Y; cbn in X,Y; lia|].
  split; [exact Table|]. intros x X. apply Stack. cbn in X. lia.
Qed.

Lemma side_disjoint p lf df segs sp ra shadow m :
  fits (bind p lf df (callee segs sp ra shadow)) ->
  ready (bind p lf df (callee segs sp ra shadow)) m ->
  sp <= p + 120 \/ p + 144 <= sp - 8.
Proof.
  intros (P & Bound & Low & High) [[D _] _].
  cbn [state side route] in *.
  destruct (Z_le_gt_dec sp (p + 120)); [now left|].
  destruct (Z_le_gt_dec (p + 144) (sp - 8)); [now right|].
  exfalso. apply (D (SymEx2Expr.zw (Z.max (p + 120) (sp - 8)))); cbn;
    rewrite SymEx2Expr.u_zw_small by lia; lia.
Qed.

Theorem framed L m trace : contract L m trace -> ready L m ->
  let n := write L model m in
  trace n /\ modifies (support (payload L)) m n /\ mem_grows m n.
Proof.
  intros Run Ready.
  pose (F := snapshot (fun x => ~ support (payload L) x) m).
  assert (Own : with_frame L m F).
  { apply (proj2 (Resource.combine _ _ _)). split; [intros x W H; exact (H W)|].
    exact (conj Ready (conj (fun _ _ => eq_refl) I)). }
  destruct (Run F Own) as (Steps & _ & [_ [Table Side]] & Same).
  split; [exact Steps|]. split; [exact Same|].
  intros x X.
  destruct (decide (state L + 120 <= bv_unsigned x < state L + 144)) as [A|A]; [exact (Table x A)|].
  destruct (decide (side L <= bv_unsigned x < side L + 8)) as [B|B]; [exact (Side x B)|].
  rewrite (Same x); [exact X|intros [C|C]; contradiction].
Qed.

Lemma keep_cell L m n segs a w value :
  modifies (support (payload L)) m n ->
  0 <= a < 2 ^ 64 -> a + Z.of_nat w <= 2 ^ 64 ->
  (a + Z.of_nat w <= state L + 120 \/ state L + 144 <= a) ->
  (a + Z.of_nat w <= side L \/ side L + 8 <= a) ->
  cell segs m a w value -> cell segs n a w value.
Proof.
  intros Same Range Bound X Y Cell. unfold cell in *.
  rewrite (PropExec.rdn_ext segs w n m (zw a)); [exact Cell|rewrite u_zw_small by lia; exact Bound|].
  rewrite u_zw_small by lia. intros x R. apply Same. cbn. lia.
Qed.
