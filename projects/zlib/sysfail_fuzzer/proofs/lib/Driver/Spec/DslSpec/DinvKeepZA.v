(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts GzRunNoWf SysState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepGzA DinvKeepSA DinvKeepWA ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepZ.

Section DinvKeepZA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
Ltac kb_step :=
  first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [| intros] | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_getA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_liftPA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_unrA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_ifA
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_modifyA; kh_side | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_pureA; kh_side
        | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (match ?x with _ => _ end) => destruct x end ].
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Definition gzlogDA (n : Z) {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', ZHooksS.gs_log gh = [] -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + n < 2^31 ->
    m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    ZHooksS.gs_tick gh <= ZHooksS.gs_tick gh' <= ZHooksS.gs_tick gh + n /\
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK (ZHooksS.gs_tick gh) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh')) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.balancedA (ZHooksS.gs_log gh')).


Lemma gzlogD_of_eventsA : forall {A} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own gr,
  0 <= n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.gzrunE n garb m own gr -> gzlogDA n garb m.
Proof.
  intros A n garb m own gr Hn H gh a gh' Hlog Hwf Ht0 Hr E.
  destruct (H gh Hlog Hwf) as (a0 & g0 & E0 & Ev & Tk & Nt). rewrite E in E0. injection E0 as -> ->.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev; lia)) as [F ND].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev in F.
  split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.


Lemma gzlogD_of_runLA : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
  0 <= n -> GzRunFacts.gz_runL n j garb m own R -> gzlogDA n garb m.
Proof.
  intros A n j garb m own R Hn H gh a gh' Hlog Hwf Ht0 Hr E.
  destruct (H gh Hwf) as (a0 & g0 & es & E0 & Hl & _ & _ & Ev & Tk & Nt & _). rewrite E in E0. injection E0 as -> ->.
  rewrite Hlog, app_nil_r in Hl. unfold GzRunFacts.gz_tick_end in Tk.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(lia)) as [F ND].
  rewrite Hl, rev_involutive. split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.


Lemma gzlogD_of_runL_nowfA : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
  0 <= n -> GzRunNoWf.gz_runL_nowf n j garb m own R -> gzlogDA n garb m.
Proof.
  intros A n j garb m own R Hn H gh a gh' Hlog _ Ht0 Hr E.
  destruct (H gh) as (a0 & g0 & es & E0 & Hl & _ & _ & Ev & Tk & Nt & _). rewrite E in E0. injection E0 as -> ->.
  rewrite Hlog, app_nil_r in Hl. unfold GzRunFacts.gz_tick_end in Tk.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(lia)) as [F ND].
  rewrite Hl, rev_involutive. split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.


Lemma zliftS_JA : forall {A} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (d0 : DSA), 0 <= n -> gzlogDA n garb m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> SysState.sys_wf (zt_sys (d_t d0)) -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD A garb m) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA n d0 d).
Proof.
  intros A n garb m d0 Hn LOG Hd Ho Hwf Hroom. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_alloc_n _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d0 Hd) as Hpc.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (ZHooksS.gs0 d0) a g eq_refl Hwf ltac:(cbn; lia) ltac:(cbn; lia) Em) as [Ht Hids]. cbn [ZHooksS.gs0 ZHooksS.gs_tick] in Ht, Hids.
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_liftA d0 (ZHooksS.gs_log g) ps (ZHooksS.gs_tick g) Hd ltac:(lia) Hl Hids) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_eqhA; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma zliftSWA : forall {A B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (g : A -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d1 -> SysState.sys_wf (zt_sys (d_t d1)) -> 0 <= n -> k + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX -> gzlogDA n garb m ->
  (forall a d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD A garb m) g) Q.
Proof.
  intros A B n garb m g k d0 d1 Q W1 Hwf Hn Hk LOG Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.stepW_atA _ g n k d0 d1 (fun _ => True) Q W1 Hn).
  - eapply dT_conseq; [apply zliftS_JA; [exact Hn| exact LOG| exact D1| exact O1| exact Hwf|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
  - intros a d2 _ W2. exact (Hg a d2 W2).
Qed.


Lemma KB_u32A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (@dsl_u32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Proof. unfold dsl_u32, DslPrimD.ret. repeat first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_u16A | kb_step]. Qed.

Lemma KB_boundedA : forall cap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (@dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. repeat first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_u16A | kb_step]. Qed.

Lemma KB_takeA : forall cap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (@dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_take. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [apply KB_boundedA| intros want]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_pureA. intros d. reflexivity. Qed.

Lemma KB_cstrA : forall cap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz cap).
Proof. intros cap. unfold dsl_cstr. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [apply KB_takeA| intros p; apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_dupA RESV )]. Qed.

Lemma KB_stageA : forall cap kind, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr cap kind).
Proof.
  intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD, DslPrimD.ret.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA| intros pick].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA.
  - destruct (_ && _)%bool; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA| intros g]. destruct g as [[s e]|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA].
    destruct (h_p e); cbv zeta; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA.
  - intros r. destruct r as [bs|]; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA|].
    destruct (pick =? 1)%N; [apply KB_takeA|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_bindA; [apply KB_boundedA| intros n]. destruct (n =? 0)%N; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_retA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_fillA].
Qed.


Lemma stage_JA : forall cap kind, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr cap kind) (fun bs => Forall (fun b => 0 <= b < 256) bs).
Proof.
  intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD, DslPrimD.ret. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 3)|]. intros pick _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs).
  - destruct (_ && _)%bool.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; discriminate]. cbv zeta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA.
      intros bs E. injection E as <-. unfold zfirstn. apply bytes_ok_firstn. exact (proj2 (Hg s e eq_refl) o Ep).
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA cap)| lia| intros a [Ha _]; exact Ha]|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA cap)|]. intros n _. destruct (n =? 0)%N; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; constructor|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.fill_JA n)| lia| intros a [Ha _]; exact Ha].
Qed.


Definition WKA (k : Z) (d0 d : DSA) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d /\ (d_blocks d, d_t d) = (d_blocks d0, d_t d0).


Lemma WK_startA : forall (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d0 -> WKA 0 d0 d0.
Proof. intros d0 D O R. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R)| reflexivity]. Qed.


Lemma WK_sysA : forall k (d0 d : DSA), WKA k d0 d -> SysState.sys_wf (zt_sys (d_t d0)) -> SysState.sys_wf (zt_sys (d_t d)).
Proof. intros k d0 d (_ & E) H. injection E as _ Et. rewrite Et. exact H. Qed.


Lemma stepWKA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  WKA k d0 d1 -> 0 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA j m V -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA m ->
  (forall a d2, V a -> WKA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (W1 & E1) Hj Hm HB Hg. pose proof W1 as ((D1 & O1 & F1) & R & Hk).
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.dT_andA; [exact (Hm d1 D1 O1)| eapply dT_conseq; [exact (HB (d_blocks d1, d_t d1))| intros d ->; reflexivity| intros a d E; exact E]]|].
  intros a. apply dT_at. intros d [[Va M2] E2].
  apply Hg; [exact Va|]. split; [split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k j d0 d1 d (proj1 W1) M2 Hk Hj)| split; [exact R| lia]]| congruence].
Qed.


Lemma hstore_JA : forall slot kind p n, 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} -> (forall g, p = ZO_gz g -> GzCloseRunS.gzclose_ok g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot kind p n) (fun _ => True).
Proof.
  intros slot kind p n Hk Hn Hb Hg d0 D O. unfold hstore, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  split; [| split].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_set_h; [exact D| rewrite length_set_nthN; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| | |].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| cbn; lia].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ D)| cbn; intros; lia].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D)| exact Hb].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_setA; [exact O|]. cbn. intros g E. injection E as E. exact (Hg g E).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.mf_set_hA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA; [lia| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d0 D)]| lia].
Qed.


Definition TJA (k : Z) (d0 d : DSA) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d0 /\ 0 <= k.


Lemma TJ_of_WA : forall k (d0 d : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d -> TJA k d0 d.
Proof. intros k d0 d ((D & _ & F) & R & Hk). split; [exact D| split; [exact F| split; [exact R| exact Hk]]]. Qed.


Lemma note_upd_TA : forall line (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> d_out_bytes d0 + 239 < 2^63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA Lz true line d0) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 1 d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA Lz true line d0).
Proof.
  intros line d0 Hd Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Lz_line_239 as H239.
  assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
  pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_digest _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd))) as HF.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d0 Hd) as Hpc.
  split.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA. destruct Hd as [W L A H00 HBY HID]. destruct W.
    destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
    all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
    destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
      constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity.
Qed.


Lemma noteTA : forall {B} line (g : unit -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
  TJA k d0 d1 -> k + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
  (forall d2, TJA (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (dsl_note OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line) g) Q.
Proof.
  intros B line g k d0 d1 Q (D1 & F1 & R & Hk0) Hk Hg. destruct R as (Hpc0 & Han & Hob).
  assert (Hob1 : d_out_bytes d1 + 239 < 2^63) by (destruct F1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in *; lia).
  pose proof (note_upd_TA line d1 D1 Hob1) as [D2 F2]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA in D2, F2. cbv zeta in D2, F2.
  assert (T2 : forall d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 1 d1 d2 -> TJA (k + 1) d0 d2).
  { intros d2 Dd Fd. split; [exact Dd| split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact F1| exact Fd| lia| lia]| split; [split; [exact Hpc0| split; [exact Han| exact Hob]]| lia]]]. }
  unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  eapply dT_bind with (R := fun _ d => TJA (k + 1) d0 d).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    destruct (d_terse d1) eqn:Et.
    + apply dT_ret. intros d ->. exact (T2 _ D2 F2).
    + destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d1 + zlength (note_clip Lz line)) eqn:Ec.
      * apply dT_ret. intros d ->. exact (T2 _ D2 F2).
      * apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_liftP. intros [] d ->. exact (T2 _ D2 F2).
  - intros []. apply dT_at. intros d2 T2'. exact (Hg d2 T2').
Qed.


Lemma retTA : forall {A} (a : A) k (d0 d1 : DSA), TJA k d0 d1 -> dT (fun d => d = d1) (retD a : MDA A) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d).
Proof. intros A a k d0 d1 (D & _). apply dT_ret. intros d ->. exact D. Qed.


Lemma hstoreTA : forall {B} slot kind p n (g : unit -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
  TJA k d0 d1 -> 1 <= kind <= 64 -> 0 <= n < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} ->
  (forall d2, TJA k d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot kind p n) g) Q.
Proof.
  intros B slot kind p n g k d0 d1 Q (D & F & R & Hk) Hkind Hn Hb Hg. unfold hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply Hg.
  split; [| split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.mf_set_hA; [exact F| lia]| split; [exact R| exact Hk]]].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_set_h; [exact D| rewrite length_set_nthN; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| | |].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D)| exact Hb].
Qed.

End DinvKeepZA_R.
