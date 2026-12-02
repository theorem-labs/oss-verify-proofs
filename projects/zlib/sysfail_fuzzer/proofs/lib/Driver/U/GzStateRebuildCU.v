(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg GzRepsC GzReadFrameHU GzRepsCFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Definition gz_state_wb (p a : Z) : bool := ((p <=? a) && (a <? p + 152)) || ((p + 160 <=? a) && (a <? p + 176)).

Lemma gz_state_wb_true : forall p a, gz_state_wb p a = true -> gz_state_w p a.
Proof.
  intros p a H. unfold gz_state_wb, gz_state_w in *.
  apply orb_true_iff in H as [H|H]; apply andb_true_iff in H as [H1 H2];
    apply Z.leb_le in H1; apply Z.ltb_lt in H2; [left|right]; lia.
Qed.

Lemma gz_state_wb_false : forall p a, gz_state_wb p a = false -> ~ gz_state_w p a.
Proof.
  intros p a H. unfold gz_state_wb, gz_state_w in *.
  apply orb_false_iff in H as [H1 H2].
  intros [W|W].
  - apply andb_false_iff in H1 as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - apply andb_false_iff in H2 as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
Qed.

Lemma grc_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma gzrepC_rebuild_drop : forall (m m' : mem) L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao
    pad1 pad2 zr1 zr2,
  gzrep DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> GzStateRebuildP.gz_same_blocks g g' ->
  (forall b0, b0 = gz_self g \/ In b0 (gz_owned g') -> L' b0 = L b0) ->
  gzrest DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g' pa ma ia oa ->
  gz_ranges g' -> (gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
  (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells DUSImg.psegsUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzrep DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L' p g'.
Proof.
  intros m m' L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hsb HL Hrest
         Hrg Hbf Hmd L1 L2 L3 L4 Ha Hc.
  pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
  set (m1 := fun x : word => if gz_state_wb p (bv_unsigned x) then m' x else m x).

  assert (WR : forall x : word, p <= bv_unsigned x < p + 248 -> wview DUSImg.psegsUS m' x <> None).
  { intros x Hx. destruct Hc as [_ (W0 & W1 & W2)].
    cbn [gz_cells cells_size csize c4 c8] in W1, W2.
    specialize (W2 (bv_unsigned x - p) ltac:(lia)).
    replace (p + (bv_unsigned x - p)) with (bv_unsigned x) in W2 by lia.
    rewrite grc_wa_bv in W2. exact W2. }
  assert (WM : Frame.wmono DUSImg.psegsUS m m1).
  { intros x Hx. unfold wview in *. subst m1. cbv beta.
    destruct (gz_state_wb p (bv_unsigned x)) eqn:E; [|exact Hx].
    apply gz_state_wb_true in E. unfold gz_state_w in E.
    exact (WR x ltac:(lia)). }
  assert (AG1 : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a ->
                m1 (wa a) = m (wa a)).
  { intros a Hd Hn. subst m1. cbv beta.
    destruct (gz_state_wb p (bv_unsigned (wa a))) eqn:E; [exact (Ha a Hd Hn)| reflexivity]. }

  assert (EQ1 : forall a, p <= a < p + 248 -> m1 (wa a) = m' (wa a)).
  { intros a Hr. subst m1. cbv beta.
    destruct (gz_state_wb p (bv_unsigned (wa a))) eqn:E; [reflexivity|].
    rewrite Mem.wa_unsigned in E by lia. apply gz_state_wb_false in E.
    symmetry. exact (Ha a (or_introl Hr) E). }
  assert (Hc1 : rw_cells DUSImg.psegsUS m1 p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
  { apply (GzRepsCFrame.rw_cells_agree_pw m' m1 p _ Hc). intros a Hr.
    cbn [gz_cells cells_size csize c4 c8] in Hr. exact (EQ1 a ltac:(lia)). }
  pose proof (GzStateRebuildP.gzrep_rebuild_drop DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                m m1 L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
                Hrep Hsb HL Hrest Hrg Hbf Hmd L1 L2 L3 L4 WM AG1 Hc1) as R1.

  assert (Hap : gz_apart L g' p).
  { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap0).
    intros b k Hb Hk. exact (Hap0 b k (GzStateRebuildP.owned_same_blocks g g' Hsb b Hb) Hk). }
  apply (GzRepsCFrame.gzrepC_agree m1 m' L' L' p g' R1); [intros; reflexivity|].
  intros a [Hr|(b & k & Hb & Hns & Hk & Hr)].
  - symmetry. exact (EQ1 a Hr).
  - assert (Ho : In b (gz_owned g')).
    { change (gz_blks g') with (gz_self g' :: gz_owned g') in Hb. destruct Hb as [Hb|Hb]; [congruence| exact Hb]. }
    rewrite (HL b (or_intror Ho)) in Hk.
    assert (Hn : ~ gz_state_w p a) by (pose proof (Hap b k Ho Hk); unfold gz_state_w; lia).
    subst m1. cbv beta.
    destruct (gz_state_wb p (bv_unsigned (wa a))) eqn:E; [reflexivity|].
    exact (Ha a (or_intror (ex_intro _ b (ex_intro _ k (conj Ho (conj Hk Hr))))) Hn).
Qed.
