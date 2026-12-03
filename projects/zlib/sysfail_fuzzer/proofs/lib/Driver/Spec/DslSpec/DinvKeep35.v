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

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 

 
Lemma cstr255_J : JAt 0 (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz 255)
  (fun o => forall l, o = Some l -> (length l <= 256)%nat).
Proof.
  unfold dsl_cstr. eapply JAt_bind0; [exact (take_J 255)|]. intros p [_ Hp].
  eapply JAt_conseq; [exact (dup_J p 1)| lia|]. intros q Hq l E. rewrite (Hq l E), length_app, length_map.
  assert (E1 : length (repeatN 1 (0 : Z)) = 1%nat) by reflexivity. rewrite E1.
  change (N.to_nat 255) with 255%nat in Hp. lia.
Qed.

 
Lemma gz_rw_vals : forall s, gz_rw s = 0 \/ gz_rw s = GZ_R \/ gz_rw s = GZ_W.
Proof.
  intros s. unfold gz_rw.
  assert (H : forall l a, (a = 0 \/ a = GZ_R \/ a = GZ_W) ->
            let r := fold_left (fun rw ch => if ch =? 114 then GZ_R else if (ch =? 119) || (ch =? 97) then GZ_W else rw) l a in
            r = 0 \/ r = GZ_R \/ r = GZ_W).
  { induction l as [|c l IH]; intros a Ha; cbn [fold_left]; [exact Ha|]. apply IH.
    destruct (c =? 114); [tauto|]. destruct ((c =? 119) || (c =? 97)); tauto. }
  apply H. left; reflexivity.
Qed.

Lemma gz_extrasD_J : forall k, JAt 0 (gz_extrasD (St:=PState) (ptr:=bptr) k) (fun _ => True).
Proof.
  induction k as [|k IH]; cbn [gz_extrasD]; unfold DslPrimD.ret; [apply JAt_ret; exact I|].
  eapply JAt_bind0; [exact (choice_J 21)|]. intros c _.
  eapply JAt_bind0; [exact IH|]. intros t _. apply JAt_ret. exact I.
Qed.

Lemma gz_modeD_J : JAt 0 (gz_modeD (St:=PState) (ptr:=bptr))
  (fun mr => snd mr = 0 \/ snd mr = GZ_R \/ snd mr = GZ_W).
Proof.
  unfold gz_modeD, DslPrimD.ret.
  eapply JAt_bind0; [exact (choice_J 5)|]. intros b _.
  eapply JAt_bind0; [exact (choice_J 7)|]. intros nx _.
  eapply JAt_bind0; [exact (gz_extrasD_J (N.to_nat nx))|]. intros xs _. cbv zeta.
  apply JAt_ret. cbn [snd]. apply gz_rw_vals.
Qed.

 
 
 

Lemma gz_rem1_in : forall b l x, In x (GzRunS.gz_rem1 b l) -> In x l.
Proof.
  intros b. induction l as [|y l IH]; intros x H; cbn [GzRunS.gz_rem1] in H; [exact H|].
  destruct (N.eqb y b); [right; exact H|]. destruct H as [E|H]; [left; exact E| right; exact (IH x H)].
Qed.

Lemma gz_rem1_nodup_app : forall b l r, List.NoDup (l ++ r) -> List.NoDup (GzRunS.gz_rem1 b l ++ r).
Proof.
  intros b. induction l as [|y l IH]; intros r H; cbn [GzRunS.gz_rem1]; [exact H|].
  destruct (N.eqb y b); [cbn [app] in H; inversion H; assumption|].
  cbn [app] in *. inversion H as [|? ? Hy Hd]; subst. constructor; [| exact (IH r Hd)].
  intros Hin. apply Hy. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact (gz_rem1_in b l y Hin)| right; exact Hin].
Qed.

 
Lemma gz_kept_nodup : forall es own, List.NoDup (own ++ za_list es) -> List.NoDup (GzRunS.gz_kept own es).
Proof.
  unfold GzRunS.gz_kept. induction es as [|[b r|t|b] es IH]; intros own H; cbn [fold_left za_list] in *.
  - rewrite app_nil_r in H. exact H.
  - apply IH. rewrite <- app_assoc. exact H.
  - apply IH. exact H.
  - apply IH. apply gz_rem1_nodup_app. exact H.
Qed.

 
Lemma gzopen_lift_J : forall (d1 : DS) path mode, dinv d1 -> OKG d1 ->
  Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> d_alloc_n d1 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31 ->
  dT (fun d => d = d1) (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode))
     (fun r d => (forall g, r = Some g -> GzCloseRunS.gzclose_ok g) /\ MJ GzOpenRunNoWf.GZOPEN_TICKS d1 d).
Proof.
  intros d1 path mode Hd Ho HP Hr.
  pose proof (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ (GzOpenRunNoWf.gzopen_runL ZHooksD.G0 path mode HP)) as RUN.
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d1 Hd) as Hpc.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & HR).
  cbv beta in Erun. rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  unfold GzOpenRunNoWf.GZOPEN_TICKS in Hn, Hr |- *.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite gz_ntick_rev; lia)) as [F ND]. rewrite gz_ntick_rev in F.
  assert (Hids : logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  assert (HG : forall g, a = Some g -> GzCloseRunS.gzclose_ok g).
  { intros g Eg. destruct (HR g Eg) as [Ek Hok]. apply GzOpenRunNoWf.gzclose_ok_of_open; [exact Hok|].
    rewrite <- Ek. apply gz_kept_nodup. exact ND. }
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  split; [exact HG|].
  pose proof (dinv_zapply_ids d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d1; reflexivity]|].
  destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma gzopen_logD : forall path mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  DinvKeepZ.gzlogD GzOpenRunNoWf.GZOPEN_TICKS ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode).
Proof.
  intros path mode HP. eapply DinvKeepZ.gzlogD_of_runL_nowf;
    [unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| exact (GzOpenRunNoWf.gzopen_runL ZHooksD.G0 path mode HP)].
Qed.

 
Lemma zliftS_val_J : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (R : A -> list N -> Prop)
    (d1 : DS), 0 <= n -> GzRunNoWf.gz_runL_nowf n j garb m [] R -> dinv d1 -> OKG d1 -> d_alloc_n d1 + n < 2^31 ->
  dT (fun d => d = d1) (ZHooksS.zliftS raw_malloc raw_free garb m)
     (fun r d => (exists kept, R r kept /\ List.NoDup kept) /\ MJ n d1 d).
Proof.
  intros A n j garb m R d1 Hn0 RL Hd Ho Hr.
  pose proof (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RL) as RUN.
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d1 Hd) as Hpc.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & HR).
  rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite gz_ntick_rev; lia)) as [F ND]. rewrite gz_ntick_rev in F.
  assert (Hids : logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  assert (HV : exists kept, R a kept /\ List.NoDup kept)
    by (exists (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh'))); split; [exact HR| apply gz_kept_nodup; exact ND]).
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  split; [exact HV|].
  pose proof (dinv_zapply_ids d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d1; reflexivity]|].
  destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
Theorem ad_step35 : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (GzOpenArmS.op_gz_open raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros RUN d s (Hd & Hr & Hp).
  pose proof (KGZ_J_of_run RUN) as KG.
  assert (H : dT (fun x => x = d) (GzOpenArmS.op_gz_open raw_malloc raw_free ps_so set_so_ps) (fun _ x => dinv x)).
  { pose proof (W_start d Hd (proj1 (proj2 Hp)) Hr) as W0.    
    unfold GzOpenArmS.op_gz_open.
     
    eapply (stepW _ _ 0 _ d d _ _ W0 ltac:(lia) cstr255_J). intros pc d2 Vc W2.
    destruct pc as [l|]; [| exact (retW _ _ d d2 W2)].
    cbv beta iota zeta.
     
    eapply (stepW _ _ 0 _ d d2 _ _ W2 ltac:(lia) gz_modeD_J). intros [mode rw] d3 Vm W3. cbv beta iota.
    cbn [snd] in Vm.
     
    pose proof W3 as ((D3 & O3 & F3) & (_ & Han & _) & Hk3).
    assert (R3 : d_alloc_n d3 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31)
      by (destruct F3; unfold GzOpenRunNoWf.GZOPEN_TICKS, ARM_TICKS_MAX in *; lia).
    assert (HL : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX)
      by (rewrite length_firstn; specialize (Vc l eq_refl); unfold GzPathS.GZ_PATH_MAX; lia).
    eapply (stepW_at _ _ GzOpenRunNoWf.GZOPEN_TICKS _ d d3 _ _ W3 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              (gzopen_lift_J d3 _ mode D3 O3 HL R3)).
    intros r d4 Vr W4.
    pose proof W4 as ((D4 & O4 & _) & _ & _).
     
    eapply (stepW_at _ _ 0 _ d d4 (fun t => t = d_t d4) _ W4 ltac:(lia) (tget_J d4 D4 O4)). intros t d5 _ W5.
     
    unfold DslZlibDS.znote.
    eapply (noteW _ _ _ d d5 _ W5 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS, ARM_TICKS_MAX; lia)). intros d6 W6.
     
    destruct r as [g|]; [| exact (retW _ _ d d6 W6)].
    eapply (hputW K_GZ (Some (ZO_gz g)) _ _ _ d d6 _ KG W6).
    - unfold GzOpenRunNoWf.GZOPEN_TICKS, GZCLOSE_TICKS_S, ARM_TICKS_MAX. lia.
    - unfold K_GZ. lia.
    - destruct Vm as [ -> | [ -> | -> ] ]; cbn; unfold GZ_R, GZ_W; lia.
    - intros bs [E|E]; cbn in E; discriminate E.
    - intros g' E. injection E as <-. exact (Vr g eq_refl).
    - intros slot d7 W7. exact (retW _ _ d d7 W7). }
  exact (H d s eq_refl).
Qed.
