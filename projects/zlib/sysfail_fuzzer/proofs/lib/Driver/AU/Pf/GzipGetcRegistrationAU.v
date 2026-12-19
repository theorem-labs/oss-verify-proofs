(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcDispatchAU
  GzipGetcEffectSiteAU GzipGetcInvokeAU GzipGetcOperationAU GzWriteIdlePfAU.
Module Site := GzipGetcSiteAU.
Module Dispatch := GzipGetcDispatchAU.
Module Invoke := GzipGetcInvokeAU.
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
  gz_mode g=GZ_READ -> Invoke.conditions g.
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
Lemma conditions_cases g : Invoke.conditions g \/ ~Invoke.conditions g.
Proof.
  unfold Invoke.conditions. destruct (Z.eq_dec (gz_how g) COPY), (Z.eq_dec (gz_eof g) 0),
    (Z.eq_dec (gz_again g) 0), (Z.eq_dec (gz_avail_in g) 0), (Z.eq_dec (gz_size g) 0), (Z.eq_dec (gz_how g) LOOK);tauto.
Qed.
Section Registry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation boundary D := (GzStackDepthsSA.GZERROR_STACK_SA<=D<=DriverCloseDepthA.depth-112).
Theorem call_with (scope:SysState.sysS->list (DslState.handle zobj)->Prop) eligible child_depth :
  GzipGetcInvokeAU.service resv child_depth eligible -> boundary child_depth ->
  (forall sys hs,scope sys hs -> Site.read_file sys) ->
  (forall sys hs idx g,scope sys hs -> (idx<16)%N -> DslState.h_p (DslBytes.nthN idx hs DslState.h_empty)=Some (ZO_gz g) ->
    gz_mode g=GZ_READ -> gz_have g=0 -> (gz_again g<>0 \/ GzReadM.gz_serious g=false) -> eligible (read_handle g)) ->
  Site.call_with resv scope.
Proof.
  intros native fits file available. apply Dispatch.call_with.
  intros F FB R d s m c sv idx e g p bit t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ok stack block len fp mem frame fake inv cursor room frm choice src steps run context reserved kit macro [mode slow].
  pose proof src as (pos & slot & count & kind & payload & selected & word_at).
  pose proof (file _ _ context) as cap. rewrite <- selected in payload.
  destruct (Z.eq_dec (gz_have g) 0) as [empty|pending].
  - assert (request_case:gz_again g<>0 \/ GzReadM.gz_serious g=false) by tauto.
    pose proof (available _ _ idx g context slot payload mode empty request_case) as permitted.
    unfold read_handle in permitted. destruct (Z.eqb_spec (gz_again g) 0) as [again|retry].
    + eapply GzipGetcEffectSiteAU.refill_from with (eligible:=eligible) (child_depth:=child_depth);
        try solve [eassumption|tauto|unfold GzStackDepthsSA.GZERROR_STACK_SA in fits;lia].
    + eapply GzipGetcEffectSiteAU.retry_empty_from with (eligible:=eligible) (child_depth:=child_depth);eassumption.
  - destruct slow as [retry|[none _]];[|contradiction].
    destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
    pose proof (GzWriteIdlePfAU.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 hand))) as (_ & _ & _ & ranges & _).
    pose proof (proj1 ranges) as have. unfold gz_u32 in have.
    eapply GzipGetcEffectSiteAU.retry_pending;try solve [eassumption|lia|congruence].
Qed.
Theorem getc child_depth :
  GzipGetcInvokeAU.service resv child_depth request -> boundary child_depth -> DriverStackOperationA.at_dispatch resv 41%N.
Proof.
  intros native fits. apply GzipGetcOperationAU.getc_at_dispatch.
  eapply (call_with (fun sys _=>Site.read_file sys) request child_depth native fits);[auto|].
  intros sys hs idx g context slot payload mode empty cause. unfold request,read_handle.
  destruct (Z.eqb_spec (gz_again g) 0) as [again|retry];[tauto|split;[exact empty|reflexivity]].
Qed.
Theorem at_table guard child_depth :
  (forall hs,guard hs -> slots hs) -> Invoke.at_one resv child_depth -> boundary child_depth ->
  GzipGetcOperationAU.at_handles resv guard.
Proof.
  intros slot_condition native fits. apply GzipGetcOperationAU.getc_at_handles.
  eapply (call_with _ Invoke.conditions child_depth (Invoke.from_one resv child_depth native) fits);[tauto|].
  intros sys hs idx g [_ valid] slot payload mode empty cause.
  pose proof (slot_condition hs valid idx g slot payload mode empty cause) as allowed. unfold read_handle.
  destruct (gz_again g=?0);[exact allowed|apply Invoke.clear;exact allowed].
Qed.

Theorem reachable child_depth :
  Invoke.specification resv child_depth -> boundary child_depth ->
  GzipGetcOperationAU.at_handles resv slots.
Proof.
  intros native fits. apply (at_table slots child_depth);[auto|exact (fun p g a1 a2 b=>native p g a1 a2 b 1)|exact fits].
Qed.

Theorem at_model child_depth :
  Invoke.at_one resv child_depth -> boundary child_depth ->
  GzipGetcOperationAU.at_handles resv model_table.
Proof. apply at_table,slots_of_model. Qed.


Theorem unrestricted child_depth :
  Invoke.at_one resv child_depth -> boundary child_depth ->
  Invoke.service resv child_depth (fun g=>request g /\ ~Invoke.conditions g) ->
  DriverStackOperationA.at_dispatch resv 41%N.
Proof.
  intros native fits outside. apply (getc child_depth);[|exact fits].
  pose proof (Invoke.from_one resv child_depth native) as inside.
  intros L R mm st d lb lib fk lo bound fb q tp fc p g fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q dest ret entered pin present live aligned geo shadow
    safe limit unsigned pos mode asked bounds f2 fuel_ok skip_ok next.
  destruct (conditions_cases g) as [good|bad].
  - eapply inside;eassumption.
  - eapply outside;eassumption || exact (conj asked bad).
Qed.
End Registry.
