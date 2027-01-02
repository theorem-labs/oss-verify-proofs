(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunNoWf GzCloseRunNoWf GzOpenM GzOpenRunNoWf GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepGz DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepZ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepGzA DinvKeepWA DinvKeepZA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep35.

Section DinvKeep35A_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Lemma cstr255_JA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz 255)
  (fun o => forall l, o = Some l -> (length l <= 256)%nat).
Proof.
  unfold dsl_cstr. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA 255)|]. intros p [_ Hp].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV ) p 1)| lia|]. intros q Hq l E. rewrite (Hq l E), length_app, length_map.
  assert (E1 : length (repeatN 1 (0 : Z)) = 1%nat) by reflexivity. rewrite E1.
  change (N.to_nat 255) with 255%nat in Hp. lia.
Qed.


Lemma gz_extrasD_JA : forall k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) k) (fun _ => True).
Proof.
  induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD]; unfold DslPrimD.ret; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; exact I|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 21)|]. intros c _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact IH|]. intros t _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. exact I.
Qed.


Lemma gz_modeD_JA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr))
  (fun mr => snd mr = 0 \/ snd mr = GZ_R \/ snd mr = GZ_W).
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD, DslPrimD.ret.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 5)|]. intros b _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 7)|]. intros nx _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (gz_extrasD_JA (N.to_nat nx))|]. intros xs _. cbv zeta.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. cbn [snd]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35.gz_rw_vals.
Qed.


Lemma gzopen_lift_JA : forall (d1 : DSA) path mode, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 ->
  Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> d_alloc_n d1 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31 ->
  dT (fun d => d = d1) (ZHooksS.zliftS ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode))
     (fun r d => (forall g, r = Some g -> GzCloseRunS.gzclose_ok g) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA GzOpenRunNoWf.GZOPEN_TICKS d1 d).
Proof.
  intros d1 path mode Hd Ho HP Hr.
  pose proof (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ (GzOpenRunNoWf.gzopen_runL ZHooksD.G0 path mode HP)) as RUN.
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_alloc_n _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d1 Hd) as Hpc.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & HR).
  cbv beta in Erun. rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  unfold GzOpenRunNoWf.GZOPEN_TICKS in Hn, Hr |- *.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev; lia)) as [F ND]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev in F.
  assert (Hids : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  assert (HG : forall g, a = Some g -> GzCloseRunS.gzclose_ok g).
  { intros g Eg. destruct (HR g Eg) as [Ek Hok]. apply GzOpenRunNoWf.gzclose_ok_of_open; [exact Hok|].
    rewrite <- Ek. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35.gz_kept_nodup. exact ND. }
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  split; [exact HG|].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_zapply_idsA d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_eqhA; [exact Ho| destruct d1; reflexivity]|].
  destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma zliftS_val_JA : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (R : A -> list N -> Prop)
    (d1 : DSA), 0 <= n -> GzRunNoWf.gz_runL_nowf n j garb m [] R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> d_alloc_n d1 + n < 2^31 ->
  dT (fun d => d = d1) (ZHooksS.zliftS ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD garb m)
     (fun r d => (exists kept, R r kept /\ List.NoDup kept) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA n d1 d).
Proof.
  intros A n j garb m R d1 Hn0 RL Hd Ho Hr.
  pose proof (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RL) as RUN.
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_alloc_n _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d1 Hd) as Hpc.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & HR).
  rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev; lia)) as [F ND]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev in F.
  assert (Hids : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  assert (HV : exists kept, R a kept /\ List.NoDup kept)
    by (exists (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh'))); split; [exact HR| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35.gz_kept_nodup; exact ND]).
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  split; [exact HV|].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_zapply_idsA d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_eqhA; [exact Ho| destruct d1; reflexivity]|].
  destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Theorem ad_step35A : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (GzOpenArmS.op_gz_open ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Proof.
  intros RUN d s (Hd & Hr & Hp).
  pose proof (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN) as KG.
  assert (H : dT (fun x => x = d) (GzOpenArmS.op_gz_open ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv x)).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d Hd (proj1 (proj2 Hp)) Hr) as W0.
    unfold GzOpenArmS.op_gz_open.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d d _ _ W0 ltac:(lia) cstr255_JA). intros pc d2 Vc W2.
    destruct pc as [l|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d d2 W2)].
    cbv beta iota zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepWA _ _ 0 _ d d2 _ _ W2 ltac:(lia) gz_modeD_JA). intros [mode rw] d3 Vm W3. cbv beta iota.
    cbn [snd] in Vm.
    pose proof W3 as ((D3 & O3 & F3) & (_ & Han & _) & Hk3).
    assert (R3 : d_alloc_n d3 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31)
      by (destruct F3; unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; lia).
    assert (HL : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX)
      by (rewrite length_firstn; specialize (Vc l eq_refl); unfold GzPathS.GZ_PATH_MAX; lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ GzOpenRunNoWf.GZOPEN_TICKS _ d d3 _ _ W3 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              (gzopen_lift_JA d3 _ mode D3 O3 HL R3)).
    intros r d4 Vr W4.
    pose proof W4 as ((D4 & O4 & _) & _ & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ _ 0 _ d d4 (fun t => t = d_t d4) _ W4 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d4 D4 O4)). intros t d5 _ W5.
    unfold DslZlibDS.znote.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.noteWSA _ _ _ d d5 _ W5 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)). intros d6 W6.
    destruct r as [g|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d d6 W6)].
    eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.hputWA RESV ) K_GZ (Some (ZO_gz g)) _ _ _ d d6 _ KG W6).
    - unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX. lia.
    - unfold K_GZ. lia.
    - destruct Vm as [ -> | [ -> | -> ] ]; cbn; unfold GZ_R, GZ_W; lia.
    - intros bs [E|E]; cbn in E; discriminate E.
    - intros g' E. injection E as <-. exact (Vr g eq_refl).
    - intros slot d7 W7. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA _ _ d d7 W7). }
  exact (H d s eq_refl).
Qed.

End DinvKeep35A_R.
