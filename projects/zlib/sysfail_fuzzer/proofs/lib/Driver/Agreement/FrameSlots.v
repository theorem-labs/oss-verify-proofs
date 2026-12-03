(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzStateS GzReadM.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec LibInvD SpinePure RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Export FrameInput.
Module SArm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.
Open Scope Z_scope.

Definition slot_input {P} (d : dstate P zt zobj) :=
  0 <= d_alloc_n d /\ d_alloc_n d + 9 < 2^31 /\ length (d_h d) = 16%nat /\
  length (d_blocks d) = length (LibInvD.slots_blks (d_h d)) /\
  Forall (fun b => Z.of_N b < d_alloc_n d) (LibInvD.slots_blks (d_h d)).

Definition frame_state {P} (d : dstate P zt zobj) := frame_input d /\ slot_input d.

Lemma frame_state_LI libinv nb d :
  (forall d0, libinv d0 -> Permutation (map fst (d_blocks d0)) (LibInvD.slots_blks (d_h d0))) ->
  SysState.sys_wf (zt_sys (d_t d)) -> SpinePure.LI libinv nb d -> frame_state d.
Proof.
  intros LP HW [D HL NB SM AL OB NC NF]. split; [exact (frame_input_dinv d HW D)|].
  pose proof (SArm.di_wf _ D) as W. pose proof (vw_budget _ W) as B. pose proof (vw_alloc_n _ W) as A.
  pose proof (LP d HL) as P. pose proof (Permutation_length P) as L. rewrite length_map in L.
  unfold slot_input. split; [lia|]. split; [unfold SpinePure.NB_MAX, SArm.ARM_TICKS_MAX in *; lia|].
  split; [exact (vw_h_len _ W)|]. split; [exact L|].
  apply Forall_forall. intros b Hb. apply (Permutation_in _ (Permutation_sym P)) in Hb.
  apply in_map_iff in Hb as [[b' x] [<- Hx]]. exact (proj1 (Forall_forall _ _) (proj1 (SArm.di_ids _ D)) _ Hx).
Qed.

Lemma slot_input_map {P Q} (f : P -> Q) (d : dstate P zt zobj) : slot_input (RSimD.dmap f d) <-> slot_input d.
Proof. unfold slot_input. rewrite RSimD.d_blocks_dmap, length_map. reflexivity. Qed.

Lemma read_gz_blocks g : GzReadM.gz_rhinv g -> (length (GzStateS.gz_blks g) <= 7)%nat.
Proof.
  intro R. unfold GzStateS.gz_blks. rewrite !length_app. cbn [length].
  assert (H : (length (GzStateS.gz_strm_blks (GzStateS.gz_strm g)) <= 2)%nat).
  { destruct (Z.eq_dec (GzStateS.gz_size g) 0) as [Zr|Nz].
    - rewrite (GzReadM.gz_rhinv_nostrm g R Zr). cbn; lia.
    - destruct (GzReadM.gz_rhinv_bufs g R Nz) as [_ [_ [z [st ->]]]]. cbn [GzStateS.gz_strm_blks GzStateS.gz_inf_blks length].
      pose proof (LibInvD.gz_oblk_len (InflateState.is_window_blk st)). lia. }
  destruct (GzStateS.gz_in g) as [[? ?]|]; destruct (GzStateS.gz_out g) as [[? ?]|];
    destruct (GzStateS.gz_msg g); cbn [length]; lia.
Qed.

Lemma slot_members h e : In e h -> (length (LibInvD.slots_blks h) + 10 <= 10 * length h + length (LibInvD.obj_blks (h_p e)))%nat.
Proof.
  intros Hin. apply in_split in Hin as [pre [post ->]].
  unfold LibInvD.slots_blks. rewrite flat_map_app. cbn [flat_map]. rewrite !length_app. cbn [length].
  pose proof (LibInvD.slots_blks_len pre). pose proof (LibInvD.slots_blks_len post).
  unfold LibInvD.slots_blks in *. lia.
Qed.

Lemma read_space {P} (d : dstate P zt zobj) e g : slot_input d -> In e (d_h d) ->
    h_p e = Some (ZO_gz g) -> GzReadM.gz_rhinv g -> Z.of_nat (length (d_blocks d)) <= 157.
Proof.
  intros (_ & _ & HL & HB & _) Hin Hg HR. pose proof (slot_members _ _ Hin) as H.
  rewrite Hg in H. cbn [LibInvD.obj_blks] in H. pose proof (read_gz_blocks g HR). lia.
Qed.

Lemma own_ids {P} (d : dstate P zt zobj) e g : slot_input d -> In e (d_h d) -> h_p e = Some (ZO_gz g) ->
    Forall (fun b => Z.of_N b < d_alloc_n d) (GzStateS.gz_blks g).
Proof.
  intros (_ & _ & _ & _ & HI) He Hg. apply Forall_forall. intros b Hb.
  apply (proj1 (Forall_forall _ _) HI). unfold LibInvD.slots_blks. apply in_flat_map. exists e.
  split; [exact He|rewrite Hg; exact Hb].
Qed.
