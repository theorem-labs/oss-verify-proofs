(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateCopiedA MutateReturnFrameA MutatePendingA BufferCopyStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameKitSA ArmSpillKitSA RuntimeRawBufferA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
Import ListNotations. Local Open Scope Z_scope.
Section Payload.
Context {rc:runConstT}.
Lemma file F FB sv R dy s m0 my m c p A k la lb er tab bit n mask bs :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> 0<k ->
  MutateCopiedA.restored F FB R dy s m0 my c p A k la lb er tab ->
  MutateReturnFrameA.locals F FB sv my (A+16) k bit n mask ->
  munch [(A+16,A+16+k)] my m -> wmono psegsAS my m -> mem_inv psegsAS m ->
  zlength bs=k -> bytes_at psegsAS m (A+16) (to_bytes bs) ->
  let dz:=FilingModel.grant dy p (16+k) in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo (RuntimeRawBufferA.keep_viewA (LibRepFullA.librepFullAH tab) bs (A+16)) HP AI (arm_ctxA F FB) R dz s m c ((p,A,16+k)::la) lb er /\
  MutateReturnFrameA.locals F FB sv m (A+16) k bit n mask /\ dfkA FB m /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m.
Proof.
  intros ok top block pos (old & inv & fake & kept) ((lo & mid & df) & pair & mc & bc & kc & sn) mu wm mi size data dz.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  pose proof ok as (_ & low & depth & ceiling & _). unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) R s my p A la lb k pos heap) as (_ & _ & _ & _ & _ & below & _).
  assert (transport:forall addr cs,ac_s1 F<=addr -> rw_cells psegsAS my addr cs -> rw_cells psegsAS m addr cs).
  { intros addr cs high cell. eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    cbn [disjoint_from fst snd]. intuition lia. }
  assert (writes:munch [(A+16,A+16+k);(ac_s1 F-4096,ac_s1 F)] my m).
  { intros x [no _]. apply mu;exact (conj no I). }
  destruct (BufferCopyStateA.keep (arm_ctxA F FB) R s dz dy my m c p A k (ac_s1 F) la lb er tab pos site
    ltac:(change (ac_lo F+4096<=ac_s1 F);lia) ltac:(change (ac_s1 F<=ac_sp F);lia) inv old eq_refl eq_refl eq_refl eq_refl writes wm mi) as (old' & cur & pres).
  pose proof cur as (vat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
  split.
  - eapply (MutatePendingA.pending tab (arm_ctxA F FB) R dy dz dz s m m c c la lb er p A (16+k) [] [] (ac_s1 F) bs site cur old'
      eq_refl eq_refl eq_refl eq_refl (or_introl (conj eq_refl eq_refl)) (Forall_nil _) (Forall_nil _));
      first [exact (munch_refl [] m)|exact (wmono_refl psegsAS m)|exact mi|exact stack|exact vat|exact data|
        change (ac_lo F+4096<=ac_s1 F);lia|change (ac_s1 F<=ac_sp F);lia|lia].
  - split.
    + split;[exists lo,mid;eapply transport;[lia|exact df]|].
      do 4 (split;[apply transport;first [lia|assumption]|]). apply transport;first [lia|assumption].
    + split.
      * eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ block)))|exact fake|].
        -- exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA (LibRepFullA.librepFullAH tab) HP AI F FB R dz s my c ((p,A,16+k)::la) lb er ok inv)).
        -- eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros a [].
      * eapply MutateAllocationA.C.presFA_trans23;[exact kept|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros a [].
Qed.
End Payload.
