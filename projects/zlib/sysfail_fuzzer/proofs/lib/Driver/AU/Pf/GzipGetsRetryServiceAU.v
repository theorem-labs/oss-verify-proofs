(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRetryModel GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRetryActionAU GzipGetsServiceAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFiledAU GzipGetsOneInputsAU DriverAstrRepAU DriverAstrGetsContextAU GzipGetsPublicEntryAU.
Module Filed := GzipGetsFetchFiledAU.
Module Service := GzipGetsServiceAU.
Module Action := GzipGetsRetryActionAU.
Module Site := DriverAstrGetsAU.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation returned := Site.call_return.

Definition reached (d:DS) g := GzipGetsCases.remaining d /\ gz_mode g=GZ_READ /\
  GzipGetcInvokeAU.conditions g /\ 0<gz_want g /\ Service.files d.
Definition seek {rc:runConstT} resv := Site.call_for resv (fun d g=>reached d g /\ gz_again g=0 /\ gz_skip g<>0).

Definition resumed_for {rc:runConstT} resv D (include:gzst->Prop) := forall F FB R d0 d s m c sv i e g p b fc h dx sx Rx final,
  include h -> reached d0 g -> gz_again g<>0 -> GzipGetsOneModelA.Input.length_arg d0=(b,d) ->
  fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d0)=Some (i,e) -> h_p e=Some (ZO_gz g) -> h_kind e=K_GZ ->
  SA_A43_proof.room43 d0 0 d -> SA_A43_proof.hslot43 d c i e p -> GzBoundS.gz_runU (d_steps d-1) g ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv ->
  0<Z.of_N b<=32768 -> frm0 fc -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) -> Action.Trace.result d g dx h -> Action.returned resv D F FB R d s m c p g (Z.of_N b) fc (h,dx) sx Rx final ->
  impl Rx (lift resv (GzipGetsRetryModel.tail (Z.of_N b) g h) dx) sx
    (Filed.witness F FB R d m p (Z.of_N b) g D s c) final.

Definition resumed {rc:runConstT} resv D := resumed_for resv D (fun _=>True).

Theorem pending {rc:runConstT} resv D :
  32768+144<=D<=ARM_STACK_A-SAU_DS_FRAME -> seek resv -> resumed resv D -> Service.pending resv.
Proof.
  intros depth seek_call finish F FB R d0 d s m c sv i e g p b fc ms
    (outside & mode & conditions & want & file & active).
  assert (selected:reached d0 g) by exact (conj outside (conj mode (conj conditions (conj want file)))).
  destruct (Z.eq_dec (gz_again g) 0) as [cleared|retry].
  - apply (seek_call F FB R d0 d s m c sv i e g p b fc ms).
    split;[exact selected|split;[exact cleared|destruct active;congruence]].
  - intros args chosen payload kind ctx state room slot bound width form runtime entry.
    pose proof room as (arm & previous & effect & dinv). destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 state))) as [ordinary format].
    destruct (GzipGetsOneInputsAU.selected_handle F FB R d s m c i e g p ordinary dinv slot payload)
      as (la & lib & er & opened & hand).
    assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened; repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
    set (n:=Z.of_N b) in *.
    eapply (GzipGetsFetchFiledAU.join_witness F FB R d m p n g resv D d0 s c sv i e la lib ms);
      first [eassumption|lia|idtac].
    eapply (Action.sequence resv D F FB R d0 d s m c sv i e g p n fc ms);try solve [eassumption|lia|exact (proj1 bound)|exact (proj2 conditions)].
    intros h dx sx Rx final [trace cleared]. exact (finish F FB R d0 d s m c sv i e g p b fc h dx sx Rx final
      I selected retry args chosen payload kind room slot bound ctx state width form runtime trace cleared).
Qed.

Definition remaining {rc:runConstT} resv := seek resv /\ resumed resv (ARM_STACK_A-SAU_DS_FRAME).

Lemma from_remaining {rc:runConstT} resv : remaining resv -> Service.pending resv.
Proof.
  intros [seeking retry]. apply (pending resv (ARM_STACK_A-SAU_DS_FRAME));[|exact seeking|exact retry].
  unfold ARM_STACK_A,SAU_DS_FRAME;cbn;lia.
Qed.
