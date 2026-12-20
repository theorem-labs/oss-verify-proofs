(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrGetcIndexedSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipGetcIndexedInvokeAU DriverAstrGetcIndexedDispatchAU DriverAstrGetcIndexedEffectSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcCallerAU DriverAstrGetcDispatchAU DriverAstrGetcEffectSiteAU DriverAstrGetcOperationAU DriverAstrRepAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvWQ OIdef RSimD ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcCallerAU DriverAstrGetcDispatchAU
  DriverAstrGetcEffectSiteAU GzipGetcInvokeAU DriverAstrGetcOperationAU GzWriteIdlePfAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Open Scope Z_scope.
Definition request g := gz_have g=0 /\ GzReadM.gz_serious g=false.
Definition read_handle g := if gz_again g=?0 then g else gz_error_m g 0 None None.
Definition slots (hs:list (DslState.handle zobj)) := forall idx g,
  (idx<16)%N -> DslState.h_p (DslBytes.nthN idx hs DslState.h_empty)=Some (ZO_gz g) ->
  gz_mode g=GZ_READ -> gz_have g=0 -> (gz_again g<>0 \/ GzReadM.gz_serious g=false) ->
  GzipGetcInvokeAU.conditions g.

Definition model_table hs := exists d, ZArmsModelS.libinvS d /\ DState.d_h d = hs.
Lemma model_table_paired {ptr:Type} (w:DState.dstate (_ * ptr) zt zobj) :
  ZArmsModelS.libinvS (RSimD.dmap fst w) -> model_table (DState.d_h (RSimD.dmap snd w)).
Proof. intros valid. exists (RSimD.dmap fst w). split;[exact valid|reflexivity]. Qed.

Lemma read_of_model hs idx g : model_table hs ->
  DslState.h_p (DslBytes.nthN idx hs DslState.h_empty)=Some (ZO_gz g) ->
  gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g.
Proof.
  intros (d & (_ & objects & _) & <-) payload mode.
  pose proof (DinvWQ.slot_in_range_W _ _ _ payload) as inside.
  rewrite KitFacts.nthN_nth in payload.
  assert (entry:In (nth (N.to_nat idx) (DState.d_h d) DslState.h_empty) (DState.d_h d))
    by (apply nth_In; exact inside).
  pose proof (proj1 (Forall_forall _ _) objects _ entry _ payload eq_refl) as object.
  pose proof (OIdef.OI_DEB_DE _ object) as valid.
  destruct (proj1 (OIdef.OI_DE_gz g) valid) as [base eof].
  destruct (proj1 (OIdef.OI_D_gz g) base) as (_ & [(_ & _ & _ & _ & _ & _ & fresh)|(write & _)] & _).
  - exact (conj (eof mode) fresh).
  - unfold GZ_READ,GZ_WRITE in mode,write;lia.
Qed.
Lemma slots_of_model hs : model_table hs -> slots hs.
Proof. intros model idx g _ payload mode _ _. exact (read_of_model hs idx g model payload mode). Qed.
Lemma conditions_cases g : GzipGetcInvokeAU.conditions g \/ ~GzipGetcInvokeAU.conditions g.
Proof.
  unfold GzipGetcInvokeAU.conditions. destruct (Z.eq_dec (gz_how g) COPY), (Z.eq_dec (gz_eof g) 0),
    (Z.eq_dec (gz_again g) 0), (Z.eq_dec (gz_avail_in g) 0), (Z.eq_dec (gz_size g) 0), (Z.eq_dec (gz_how g) LOOK);tauto.
Qed.
Section Registry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation boundary D := (GzStackDepthsSA.GZERROR_STACK_SA<=D<=DriverCloseDepthA.depth-112).
Theorem call_with (scope:SysState.sysS->list (DslState.handle zobj)->Prop) eligible child_depth :
  GzipGetcIndexedInvokeAU.service resv child_depth eligible -> boundary child_depth ->
  (forall sys hs,scope sys hs -> DriverAstrGetcSiteAU.read_file sys) ->
  (forall sys hs idx g,scope sys hs -> (idx<16)%N -> DslState.h_p (DslBytes.nthN idx hs DslState.h_empty)=Some (ZO_gz g) ->
    gz_mode g=GZ_READ -> gz_have g=0 -> (gz_again g<>0 \/ GzReadM.gz_serious g=false) -> eligible (read_handle g)) ->
  DriverAstrGetcIndexedSiteAU.call_with resv scope.
Proof.
  intros native fits file available. apply DriverAstrGetcIndexedDispatchAU.call_with.
  intros F FB R d s m c sv idx e g p bit t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ok slots stack block len fp mem frame fake inv cursor room frm choice src steps run context reserved kit macro [mode slow].
  pose proof src as (pos & slot & count & kind & payload & selected & word_at).
  pose proof (file _ _ context) as cap. rewrite <- selected in payload.
  destruct (Z.eq_dec (gz_have g) 0) as [empty|pending].
  - assert (request_case:gz_again g<>0 \/ GzReadM.gz_serious g=false) by tauto.
    pose proof (available _ _ idx g context slot payload mode empty request_case) as permitted.
    unfold read_handle in permitted. destruct (Z.eqb_spec (gz_again g) 0) as [again|retry].
    + eapply DriverAstrGetcIndexedEffectSiteAU.refill_from with (eligible:=eligible) (child_depth:=child_depth);
        try solve [eassumption|tauto|unfold GzStackDepthsSA.GZERROR_STACK_SA in fits;lia].
    + eapply DriverAstrGetcIndexedEffectSiteAU.retry_empty_from with (eligible:=eligible) (child_depth:=child_depth);eassumption.
  - destruct slow as [retry|[none _]];[|contradiction].
    destruct (DriverAstrGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
    pose proof (GzWriteIdlePfAU.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 hand))) as (_ & _ & _ & ranges & _).
    pose proof (proj1 ranges) as have. unfold gz_u32 in have.
    eapply DriverAstrGetcEffectSiteAU.retry_pending;try solve [eassumption|lia|congruence].
Qed.
End Registry.
