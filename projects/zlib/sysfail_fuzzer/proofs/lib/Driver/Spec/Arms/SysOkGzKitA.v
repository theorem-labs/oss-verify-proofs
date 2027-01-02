(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts GzCloseM ZHooksS GzCloseEndP GzCompRunPf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepDA DinvKeepWA DinvKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysWfSysSA SysOkGzKit.

Section GzKitAS.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation KILLPA := (@z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).
#[local] Abbreviation GHKA := (ZHooksS.gzhooks ZHooksS.zgS).

Lemma TK_of_KBA : forall {X} (m : MDA X), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KBA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m.
Proof.
  intros X m H t. apply dT_at. intros d0 E0.
  eapply dT_conseq; [exact (H (d_blocks d0, d_t d0))| intros d ->; reflexivity|].
  intros a d E. injection E as _ E. rewrite E. exact E0.
Qed.

Section Kit.
  Variable A : SysState.sysS -> Prop.
  Definition sokAA (s : SysState.sysS) : Prop := SysState.sys_wf s /\ A s.

  Hypothesis KGZ_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Lemma zliftS_sokAA : forall {X} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (d1 : DSA),
    (forall gh a gh', ZHooksS.gs_log gh = [] -> sokAA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
       sokAA (ZHooksS.gs_sys gh')) ->
    sokAA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) (fun _ d => sokAA (zt_sys (d_t d))).
  Proof.
    intros X garb m d1 Hm S1. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh']|bs k|code|k] eqn:Erun; try apply dT_unr.
    pose proof (Hm (ZHooksS.gs0 d1) a gh' eq_refl S1 Erun) as S'.
    eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
    destruct d1. exact S'.
  Qed.

  Lemma run_sokA_SA : forall {X} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R,
    GzRunS.gz_runS n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokAA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
      sokAA (ZHooksS.gs_sys gh').
  Proof.
    intros X n j garb m own R RUN HA gh a gh' L0 [W0 A0] E.
    destruct (RUN gh L0 W0) as (a1 & gh1 & E1 & _ & _ & _ & _ & _ & _ & _ & W1 & _).
    rewrite E in E1. injection E1 as <- <-. split; [exact W1| exact (HA gh a gh' A0 E)].
  Qed.

  Lemma run_sokA_LA : forall {X} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R,
    GzRunFacts.gz_runL n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokAA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
      sokAA (ZHooksS.gs_sys gh').
  Proof.
    intros X n j garb m own R RUN HA gh a gh' _ [W0 A0] E.
    destruct (RUN gh W0) as (a1 & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & _).
    rewrite E in E1. injection E1 as <- <-. split; [exact W1| exact (HA gh a gh' A0 E)].
  Qed.

  Lemma run_sokA_WA : forall {X} garb (m : GHKA -> SM ZHooksS.zgS X),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKit.gz_wfk garb m ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokAA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
      sokAA (ZHooksS.gs_sys gh').
  Proof. intros X garb m HW HA gh a gh' _ [W0 A0] E. split; [exact (HW gh a gh' W0 E)| exact (HA gh a gh' A0 E)]. Qed.

  Lemma kill_gz_sokAA : forall g (d1 : DSA), GzCloseRunS.gzclose_ok g -> sokAA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) g) (fun _ d => sokAA (zt_sys (d_t d))).
  Proof.
    intros g d1 Hok S1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokAA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    apply (zliftS_sokAA _ _ d1); [| exact S1].
    apply (run_sokA_SA _ _ _ _ _ _
             (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine g Hok)).
    intros gh a gh' A0 E. exact (KGZ_A g gh a gh' Hok A0 E).
  Qed.

  Lemma kill_def_sokAA : forall z ds (d1 : DSA), sokAA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) z ds) (fun _ d => sokAA (zt_sys (d_t d))).
  Proof.
    intros z ds d1 S1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokAA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
    lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
    eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
    destruct d1. exact S1.
  Qed.

  Lemma kill_inf_sokAA : forall z st (d1 : DSA), sokAA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) z st) (fun _ d => sokAA (zt_sys (d_t d))).
  Proof.
    intros z st d1 S1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokAA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
    lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
    eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
    destruct d1. exact S1.
  Qed.

  Lemma hput_sokAA : forall kind p n (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> sokAA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n)
       (fun _ d => sokAA (zt_sys (d_t d))).
  Proof.
    intros kind p n d1 D1 O1 S1. unfold dsl_hput.
    eapply dT_bind with (R := fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d /\ sokAA (zt_sys (d_t d))).
    { eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.dT_andSA _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _ d1 D1 O1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)))| intros d E; exact E|].
      intros a d [[_ (_ & O2 & _)] E]. split; [exact O2| rewrite E; exact S1]. }
    intros slot. apply dT_at. intros d2 [O2 S2].
    eapply dT_bind with (R := fun _ d => sokAA (zt_sys (d_t d))).
    { unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
      eapply dT_bind with (R := fun e d => e = nthN slot (d_h d2) h_empty /\ d = d2); [apply dT_pure; intros d ->; split; reflexivity|].
      intros e. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_propA. intros ->.
      destruct (h_kind (nthN slot (d_h d2) h_empty) =? 0); [apply dT_ret; intros d ->; exact S2|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
      assert (S3 : sokAA (zt_sys (d_t (sd_h d2 (set_nthN slot (d_h d2) h_empty))))) by (destruct d2; exact S2).
      unfold z_killS. destruct (h_p (nthN slot (d_h d2) h_empty)) as [o|] eqn:Ep; [destruct o|].
      all: first [ exact (kill_def_sokAA _ _ _ S3)
                 | exact (kill_inf_sokAA _ _ _ S3)
                 | exact (kill_gz_sokAA _ _ (O2 slot _ Ep) S3)
                 | (apply dT_ret; intros d ->; exact S3) ]. }
    intros []. apply dT_at. intros d3 S4. unfold DslPrimD.modify, DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->. destruct d3. exact S4.
  Qed.

  Definition SOKA (k : Z) (d0 d : DSA) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d /\ sokAA (zt_sys (d_t d)).

  Lemma SOK_startA : forall (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d0 -> A (zt_sys (d_t d0)) -> SOKA 0 d0 d0.
  Proof. intros d0 D R P HA. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) R)| split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 P)| exact HA]]. Qed.

  Lemma stepSOK_genA : forall {X B} (m : MDA X) (g : X -> MDA B) j k (d0 d1 : DSA) (V : X -> Prop) (Q : B -> DSA -> Prop),
    SOKA k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA j d1 d) ->
    dT (fun d => d = d1) m (fun _ d => sokAA (zt_sys (d_t d))) ->
    (forall a d2, V a -> SOKA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q [W1 S1] Hj Hm Hs Hg. pose proof W1 as (M1 & R & Hk).
    eapply dT_bind with (R := fun a d => (V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA j d1 d) /\ sokAA (zt_sys (d_t d))); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.dT_andSA _ _ _ _ Hm Hs)|].
    intros a. apply dT_at. intros d2 [[Va M2] S2]. apply (Hg a d2 Va). split; [| exact S2].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k j d0 d1 d2 M1 M2 Hk Hj)| split; [exact R| lia]].
  Qed.

  Lemma stepSOK_atA : forall {X B} (m : MDA X) (g : X -> MDA B) j k (d0 d1 : DSA) (V : X -> Prop) (Q : B -> DSA -> Prop),
    SOKA k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA j d1 d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m ->
    (forall a d2, V a -> SOKA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q S1 Hj Hm T Hg. apply (stepSOK_genA m g j k d0 d1 V Q S1 Hj Hm); [| exact Hg].
    eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA m d1 T)| intros d E; exact E| intros a d E; rewrite E; exact (proj2 S1)].
  Qed.

  Lemma stepSOKA : forall {X B} (m : MDA X) (g : X -> MDA B) j k (d0 d1 : DSA) (V : X -> Prop) (Q : B -> DSA -> Prop),
    SOKA k d0 d1 -> 0 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA j m V -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m ->
    (forall a d2, V a -> SOKA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q S1 Hj J T Hg. pose proof S1 as (((D1 & O1 & _) & _) & _).
    exact (stepSOK_atA m g j k d0 d1 V Q S1 Hj (J d1 D1 O1) T Hg).
  Qed.

  Lemma noteSOKA : forall {B} line (g : unit -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    SOKA k d0 d1 -> k + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    (forall d2, SOKA (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
    dT (fun d => d = d1) (bindD (dsl_note OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line) g) Q.
  Proof.
    intros B line g k d0 d1 Q S1 Hk Hg. pose proof S1 as (((D1 & O1 & F1) & (_ & _ & Hob) & Hk0) & _).
    eapply (stepSOK_atA _ g 1 k d0 d1 (fun _ => True) Q S1 ltac:(lia)).
    - eapply dT_conseq; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.note_JA; [exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in *. lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA.
    - intros [] d2 _ S2. exact (Hg d2 S2).
  Qed.

  Lemma retSOKA : forall {X} (a : X) k (d0 d1 : DSA), SOKA k d0 d1 ->
    dT (fun d => d = d1) (retD a : MDA X) (fun _ d => sokAA (zt_sys (d_t d))).
  Proof. intros X a k d0 d1 [_ S1]. apply dT_ret. intros d ->. exact S1. Qed.

  Lemma zliftSOKA : forall {X B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (g : X -> MDA B) k (d0 d1 : DSA)
      (V : X -> Prop) (Q : B -> DSA -> Prop),
    SOKA k d0 d1 -> 0 <= n ->
    dT (fun d => d = d1) (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) (fun a d => V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA n d1 d) ->
    (forall gh a gh', ZHooksS.gs_log gh = [] -> sokAA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
       sokAA (ZHooksS.gs_sys gh')) ->
    (forall a d2, V a -> SOKA (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) g) Q.
  Proof.
    intros X B n garb m g k d0 d1 V Q S1 Hn Hm Hrun Hg.
    exact (stepSOK_genA _ g n k d0 d1 V Q S1 Hn Hm (zliftS_sokAA garb m d1 Hrun (proj2 S1)) Hg).
  Qed.

  Lemma hput_lastSOKA : forall {B} kind p n (g : N -> MDA B) (d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> sokAA (zt_sys (d_t d1)) ->
    (forall slot d2, sokAA (zt_sys (d_t d2)) -> dT (fun d => d = d2) (g slot) Q) ->
    dT (fun d => d = d1) (bindD (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n) g) Q.
  Proof.
    intros B kind p n g d1 Q D1 O1 S1 Hg.
    eapply dT_bind; [exact (hput_sokAA kind p n d1 D1 O1 S1)|]. intros slot. apply dT_at. intros d2 S2. exact (Hg slot d2 S2).
  Qed.

  Definition keeps_sokAA {X} (P : DSA -> Prop) (m : MDA X) : Prop :=
    forall (d : DSA) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), P d -> tall (fun p : (X * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => sokAA (zt_sys (d_t (snd (fst p))))) (m d s).

  Lemma keeps_sokA_of_dTA : forall {X} (P : DSA -> Prop) (m : MDA X), dT P m (fun _ d => sokAA (zt_sys (d_t d))) -> keeps_sokAA P m.
  Proof. intros X P m H. exact H. Qed.

  Lemma keeps_sokA_TKA : forall {X} (m : MDA X), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m ->
    keeps_sokAA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ A (zt_sys (d_t d))) m.
  Proof.
    intros X m T. apply keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & P) & HA).
    eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA m d0 T)| intros d E; exact E|].
    intros a d E. rewrite E. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 P)| exact HA].
  Qed.
End Kit.

End GzKitAS.
