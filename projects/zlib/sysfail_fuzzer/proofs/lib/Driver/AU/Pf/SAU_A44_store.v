(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU.
Import ListNotations.
Open Scope Z_scope.

Definition slot_entry44 (e : handle zobj) (g' : g44) : handle zobj :=
  {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}.
Definition slot_store44 (d : ds44) i e g' := sd_h d (set_nthN i (d_h d) (slot_entry44 e g')).

Lemma store_room44 : forall d0 d d5 i e g', SAU_A53_state.room53 d0 0 d -> GzArmCallSAU.zlift_exitA d d5 ->
  d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d+8 -> ids_ok (d_blocks d5) (d_alloc_n d5) ->
  vm_wf (slot_store44 d5 i e g') -> SAU_A53_state.room53 d0 8 (slot_store44 d5 i e g').
Proof.
  intros d0 d d5 i e g' (RM & GR & MF & DI) ZE TICKS IDS WF.
  assert (H5 : d_h d5 = d_h d) by (rewrite ZE; reflexivity).
  assert (H5A : d_arena d5 = d_arena d) by (rewrite ZE; reflexivity).
  assert (H5L : d_live d5 = d_live d) by (rewrite ZE; reflexivity).
  assert (MF46 : ArmKitPA.mfSA 8 d (slot_store44 d5 i e g')).
  { pose proof (vw_cur _ (di_wf _ DI)) as CUR. unfold slot_store44. constructor;
      first [exact TICKS | rewrite ZE; reflexivity | rewrite ZE; cbn; lia | rewrite ZE; exists []; reflexivity]. }
  split; [exact RM|]. split; [exact GR|]. split.
  - apply (ArmKitPA.mf_transA 0 8 d0 d _ MF MF46); lia.
  - constructor; [exact WF| | | | |exact IDS].
    + change (d_live d5 = arena_total (d_arena d5)). rewrite H5L, H5A. exact (di_live _ DI).
    + change (Forall (fun bt => 16 <= snd bt <= 16 + 65536) (d_arena d5)). rewrite H5A. exact (di_arena _ DI).
    + change (Forall (fun h => h_kind h = 0 -> h = h_empty) (set_nthN i (d_h d5) (slot_entry44 e g'))).
      rewrite H5, set_nthN_set_nth.
      apply Forall_forall. intros x HX. destruct (HStoreKitSU.In_set_nth37U _ _ _ _ HX) as [->|H].
      * unfold slot_entry44; cbn [h_kind]. discriminate.
      * exact (proj1 (Forall_forall _ _) (di_h0 _ DI) _ H).
    + change (Forall hbytes_ok (set_nthN i (d_h d5) (slot_entry44 e g'))). rewrite H5, set_nthN_set_nth.
      apply Forall_forall. intros x HX. destruct (HStoreKitSU.In_set_nth37U _ _ _ _ HX) as [->|H].
      * intros bs [E|E]; discriminate.
      * exact (proj1 (Forall_forall _ _) (di_bytes _ DI) _ H).
Qed.
