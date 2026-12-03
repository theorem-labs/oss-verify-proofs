(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateCopiedA MutateReturnFrameA MutatePendingA BufferCopyStateA SA_A27_cpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameKitSA ArmSpillKitSA RuntimeRawBufferA StreamAreaA ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo.
Section Filled.
Context {rc:runConstT}.
Lemma file F FB sv R dy s m0 my m c p A k la lb er tab bit n mask bs seed :
  let dz:=FilingModel.grant dy p (16+k) in let dx:=sd_rng dz seed in let cx:=set_rng c seed in
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> 0<k -> 0<=seed<2^64 ->
  MutateCopiedA.restored F FB R dy s m0 my c p A k la lb er tab ->
  MutateReturnFrameA.locals F FB sv my (A+16) k bit n mask ->
  munch [(V_A F+168,V_A F+176);(A+16,A+16+k)] my m -> wmono psegsAS my m -> mem_inv psegsAS m ->
  VAT psegsAS m (V_A F) cx -> zlength bs=k -> bytes_at psegsAS m (A+16) (to_bytes bs) ->
  Inv (RuntimeRawBufferA.keep_viewA (LibRepFullA.librepFullAH tab) bs (A+16)) HP AI (arm_ctxA F FB) R dx s m cx ((p,A,16+k)::la) lb er /\
  MutateReturnFrameA.locals F FB sv m (A+16) k bit n mask /\ dfkA FB m /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m.
Proof.
  intros dz dx cx ok top block pos rng (old & inv & fake & kept) ((lo & mid & df) & pair & mc & bc & kc & sn) mu wm mi vat size data.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  pose proof ok as (_ & low & depth & ceiling & limit & _). unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi0 & stack & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) R s my p A la lb k pos heap) as (_ & _ & _ & _ & _ & below & _).
  pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as vm_below.
  set (heapw:=[(A+16,A+16+k)]). set (vmw:=[(V_A F+168,V_A F+176)]).
  assert (writes:munch (heapw++vmw) my m).
  { intros x [one [two _]]. apply mu. exact (conj two (conj one I)). }
  destruct (SA_A27_cpy.munch_split27 psegsAS heapw vmw my m writes wm mi0 mi) as (payload & vmwrite & wm1 & wm2 & mid_ok).
  set (intermediate:=SA_A27_cpy.msplit27 heapw my m) in *.
  assert (payload_only:munch [(A+16,A+16+k);(ac_s1 F-4096,ac_s1 F)] my intermediate).
  { intros x [out _]. apply payload;exact (conj out I). }
  destruct (BufferCopyStateA.keep (arm_ctxA F FB) R s dz dy my intermediate c p A k (ac_s1 F) la lb er tab pos site
    ltac:(change (ac_lo F+4096<=ac_s1 F);clear -depth top;lia) ltac:(change (ac_s1 F<=ac_sp F);clear -top;lia)
    inv old eq_refl eq_refl eq_refl eq_refl payload_only wm1 mid_ok) as (_ & inv1 & pres1).
  pose proof inv1 as (_ & _ & _ & _ & _ & heap1 & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.presF_armA AI (arm_ctxA F FB) R s ((p,A,16+k)::la) lb intermediate m vmw [] heap1 site vmwrite wm2) as pres2.
  assert (warm:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warmA (arm_ctxA F FB) vmw []).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warmA_cons_V;[change (V_A F<=V_A F+168);lia|change (V_A F+176<=V_A F+SA_V_SIZE);unfold SA_V_SIZE;lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.warmA_nil]. }
  specialize (pres2 warm ltac:(intros iv [])).
  assert (pres:presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) my m).
  { eapply MutateAllocationA.C.presFA_trans23;[|exact pres2]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres1]. intros a []. }
  assert (real:forall addr cs,ac_s1 F<=addr -> rw_cells psegsAS my addr cs -> rw_cells psegsAS m addr cs).
  { intros addr cs above cell. eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    cbn [disjoint_from fst snd]. unfold SA_V_SIZE in vm_below. intuition lia. }
  split.
  - eapply (MutatePendingA.pending tab (arm_ctxA F FB) R dy dz dx s my m c cx la lb er p A (16+k) heapw vmw (ac_s1 F) bs site inv old
      eq_refl eq_refl eq_refl eq_refl (or_intror (ex_intro _ seed (conj rng (conj eq_refl eq_refl)))));
    first [exact writes|exact wm|exact mi|exact vat|exact data|change (ac_lo F+4096<=ac_s1 F);clear -top depth;lia|change (ac_s1 F<=ac_sp F);clear -top;lia|clear -size pos;lia|idtac].
    + constructor;[cbn;lia|constructor].
    + constructor;[left;change (V_A F<=V_A F+168 /\ V_A F+176<=V_A F+SA_V_SIZE);unfold SA_V_SIZE;lia|constructor].
    + eapply A_dkitF.stk_wmonoA;[exact stack|change (AddrAS.img_hi<=ac_lo F);pose proof (@ATOP_lo rc);assert (AddrAS.img_hi<=ATOP_MIN) by (apply Z.leb_le;vm_compute;reflexivity);lia|exact wm].
  - split.
    + split;[exists lo,mid;apply real;[lia|exact df]|].
      do 4 (split;[apply real;first [lia|assumption]|]). apply real;first [lia|assumption].
    + split.
      * eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ block)))|exact fake|exact pres].
        exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA (LibRepFullA.librepFullAH tab) HP AI F FB R dz s my c ((p,A,16+k)::la) lb er ok inv)).
      * eapply MutateAllocationA.C.presFA_trans23;[exact kept|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros x h;now right.
Qed.
End Filled.
