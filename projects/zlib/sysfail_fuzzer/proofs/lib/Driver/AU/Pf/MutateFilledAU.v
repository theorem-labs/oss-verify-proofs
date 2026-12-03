(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateCopiedAU MutateReturnFrameAU MutatePayloadAU
   DriverAstrRetainedPendingAU DriverAstrCallsAU CoreCallsAU MutatePrintSitesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameKitSA LocalCursorA QueryStackAU StreamAreaA ASpPresSAU RuntimeInsertionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_cpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Ins := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.
Section Filled.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Lemma file F FB sv R dy s m0 my m c p A k la lb er tab bit mode n out seed :
  let dz:=FilingModel.grant dy p (16+k) in let dx:=sd_rng dz seed in let cx:=set_rng c seed in let sp:=ac_s1 F in let q:=A+16 in
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> 0<k -> 0<=seed<2^64 ->
  MutateCopiedAU.restored F FB R dy s m0 my c p A k la lb er tab ->
  MutateReturnFrameAU.locals F FB sv my bit mode n -> rw_cells psegsAUS my (sp+40) [C8 (wz q)] ->
  munch [(V_A F+168,V_A F+176);(q,q+k);(sp-16,sp)] my m -> wmono psegsAUS my m -> mem_inv psegsAUS m ->
  VAT psegsAUS m (V_A F) cx -> zlength out=k -> bytes_at psegsAUS m q (to_bytes out) ->
  Inv.MemInvAo (DriverAstrRetainedPendingAU.view out q) HP AI (arm_ctxA F FB) R dx s m cx ((p,A,16+k)::la) lb er /\
  MutateReturnFrameAU.locals F FB sv m bit mode n /\ rw_cells psegsAUS m (sp+40) [C8 (wz q)] /\ dfkA FB m /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m.
Proof.
  intros dz dx cx sp q ok top block positive rng restored locals slot writes mono mi vat size data.
  pose proof ok as (_ & low & depth & ceiling & _). unfold ARM_STACK_A in depth.
  pose proof restored as (_ & initial & _).
  pose proof initial as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi0 & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) R s my p A la lb k positive heap)
    as (_ & ptr & _ & _ & _ & below & _). fold q in ptr,below.
  pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_low.
  set (heapw:=[(q,q+k)]). set (rest:=[(V_A F+168,V_A F+176);(sp-16,sp)]).
  assert (whole:munch (heapw++rest) my m) by (intros a [h [v st]];apply writes;exact (conj v (conj h st))).
  destruct (SA_A27_cpy.munch_split27 psegsAUS heapw rest my m whole mono mi0 mi) as (written & rest_written & wm1 & wm2 & mi1).
  set (mid:=SA_A27_cpy.msplit27 heapw my m) in *.
  assert (bytes:bytes_at psegsAUS mid q (to_bytes out)).
  { destruct data as (l & h & read). split;[exact l|]. split;[exact h|]. intros i idx. rewrite <-(read i idx).
    unfold mrd,mid,SA_A27_cpy.msplit27. rewrite wa_unsigned by lia.
    assert (inside:SA_A27_cpy.outsideb27 heapw (q+Z.of_nat i)=false).
    { apply Bool.not_true_is_false. rewrite SA_A27_cpy.outsideb27_spec. unfold heapw;cbn [outside fst snd].
      rewrite length_map in idx. unfold zlength in size. intuition lia. }
    now rewrite inside. }
  destruct (MutatePayloadAU.file F FB sv R dy s m0 my mid c p A k la lb er tab bit mode n out
      ok top block positive restored locals slot written wm1 mi1 size bytes) as (pending & locals1 & slot1 & fk & keep1).
  set (view:=DriverAstrRetainedPendingAU.view out q) in *.
  pose proof pending as (_ & rel & wf & _).
  assert (relation:vm_rel HP (ac_pay F) (ac_cfg F) dx cx).
  { unfold vm_rel in *. cbv beta in rel. repeat lazymatch type of rel with _ /\ _ => destruct rel as [? rel] end.
    repeat apply conj;first [exact eq_refl|assumption]. }
  assert (valid:vm_wf dx) by (unfold dx;destruct wf;constructor;assumption).
  pose proof (MutatePrintSitesAU.laws resv close out q ptr) as laws.
  assert (broad:munch (Cursor.operand_writes_to F 16 sp) mid m).
  { eapply munch_weaken;[|exact rest_written]. intros a ow. cbn [Cursor.operand_writes_to rest outside fst snd] in *;unfold SAU_V_SIZE in *;intuition lia. }
  destruct (Cursor.operand_open_to view HP AI (Ins.pla_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ laws)
      (Ins.pla_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ laws)
      ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
      F FB R dz dx s mid m c cx 16 sp ((p,A,16+k)::la) lb er ok top block pending fk ltac:(lia) ltac:(unfold sp,SAU_DS_FRAME in *;lia)
      vat relation valid eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl broad wm2 mi)
    as (current & fake & keep2).
  pose proof current as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
  split;[exact current|]. split.
  - eapply (MutateReturnFrameAU.preserve F FB sv mid m bit mode n rest ok top locals1 rest_written wm2 stack).
    intros a z above. cbn [rest disjoint_from fst snd];unfold sp,SAU_DS_FRAME,SAU_V_SIZE in *;intuition lia.
  - split.
    + eapply rw_cells_transport;[exact slot1|exact rest_written|exact wm2|].
      cbn [rest disjoint_from fst snd]. unfold sp,SAU_DS_FRAME,SAU_V_SIZE in *;intuition lia.
    + split;[exact fake|]. eapply MutateAllocationAU.C.presFA_trans23;[exact keep1|exact keep2].
Qed.
End Filled.
