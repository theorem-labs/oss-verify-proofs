(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk GzBoundS GzBoundS_proof GzGrowS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzGrowW_proof GzqS GzqM GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzGrowArmsW_proof GzGrowArmsPf_proof
     ArmsGzqS ArmsGz4951S GzCloseArmS GzPutArmsS GzWriteArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintfRunPf GzSeekM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD BudKeepD EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD GzRunsKeepRd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Section Logic.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation DS := (dstate aptr zt zobj).
  #[local] Abbreviation MDP := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Abbreviation KHT := GzEaOpsD.KH.
  #[local] Abbreviation KH0 := BudKeepD.KH.
  #[local] Abbreviation KHQ := EaKeepD.KHQ.
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation KILLP := (z_killS (zkillD_def (St:=PStateA) dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  #[local] Abbreviation runU := GzBoundS.gz_runU.
  #[local] Abbreviation RUN := GzRunsKeepD.RUN.
  #[local] Abbreviation QRU := GzRunsKeepD.QRU.
Lemma dT_pre_constR : forall {A} (m : MDP A) (P : DS -> Prop) (C : Prop) Q, (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
Proof. intros A m P C Q H d s [HP HC]. exact (H HC d s HP). Qed.

Lemma KQ_of_KHS : forall s {A} (m : MDP A), KHS m -> KHQ (QRU s) m.
Proof. intros s A m H. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KHQ_of_KHS (QRU s) m H). Qed.

Lemma RU_hget : forall s (L : dsl_limits) kind,
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind)
     (fun w d => QRU s (d_h d) (zt_sys (d_t d)) /\
        forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
          runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s L kind. unfold dsl_hget.
  eapply dT_bind with (R := fun _ (d : DS) => QRU s (d_h d) (zt_sys (d_t d))); [apply KQ_of_KHS, KHS_choice| intros start].
  apply dT_pure. intros d H.
  destruct (hscan _ _ _ _ _ _) as [slot|]; cbn [fst snd]; split; try exact H.
  - intros slot' e g E He. injection E as <- <-. destruct H as (HR & HO & _). exact (conj (HR slot g He) (HO slot g He)).
  - intros slot' e g E. discriminate E.
Qed.

Lemma RU_lift_grow : forall {A} s b g (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (out : A -> GzStateS.gzst),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
     GzGrowS.grow b g (out a)) ->
  b <= GzBoundS.GZ_STEP -> 1 <= s -> runU (s - 1) g ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (ZHooksS.zliftS (St:=PStateA) (ptr:=aptr) dm afreeD ZHooksD.G0 m)
     (fun a d => RUN (s - 1) (d_h d) /\ runU s (out a)).
Proof.
  intros A s b g m out Hm Hb Hs Hg. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
  apply dT_at. intros d0 E0.
  eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
  intros d. apply dT_at. intros d1 [-> ->].
  destruct (m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
  destruct E0 as (HR & _ & HW).
  pose proof (Hm (ZHooksS.gs0 d0) a gh' HW Erun) as Ga.
  assert (Ea : runU s (out a)).
  { destruct Hg as [Hl Hsum]. destruct (Ga Hl) as [Hl' Hs'].
    replace s with ((s - 1) + 1) by lia.
    apply (GzBoundS_proof.gz_runU_step (s - 1) g (out a)); [lia| exact (conj Hl Hsum)| exact Hl'| lia]. }
  eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
  - eapply dT_conseq; [exact (BudKeepD.KH_replay dm afreeD _ (d_h d0))
                      | intros d ->; reflexivity| auto].
  - intros _. eapply dT_bind with (R := fun _ (d' : DS) => RUN (s - 1) (d_h d')).
    + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact HR.
    + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Ea].
Qed.

Lemma RUN_sd_h_set : forall s (d : DS) slot e, RUN s (set_nthN slot (d_h d) e) -> RUN s (d_h (sd_h d (set_nthN slot (d_h d) e))).
Proof. intros s d slot e H. destruct d. exact H. Qed.

Lemma RU_hstore : forall s slot kind g n, runU s g ->
  dT (fun d : DS => RUN (s - 1) (d_h d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore (St:=PStateA) (ptr:=aptr) slot kind (ZO_gz g) n) (fun _ d => RUN s (d_h d)).
Proof.
  intros s slot kind g n Hg. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore, DslPrimD.modify. apply dT_modify. intros d H.
  apply RUN_sd_h_set. apply GzRunsKeepD.RUN_set; [exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) H)|].
  intros g' E. cbn in E. injection E as <-. exact Hg.
Qed.

Lemma RU_set_gz : forall s slot kind g n, runU s g ->
  dT (fun d : DS => RUN (s - 1) (d_h d))
     (modifyD (St:=PStateA) (fun d : DS => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some (ZO_gz g); h_n := n |})))
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s slot kind g n Hg. apply dT_modify. intros d H.
  apply RUN_sd_h_set. apply GzRunsKeepD.RUN_set; [exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) H)|].
  intros g' E. cbn in E. injection E as <-. exact Hg.
Qed.

Lemma RU_of_KHT : forall s {A} (m : MDP A), KHT (RUN (s - 1)) m ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) m (fun _ d => RUN s (d_h d)).
Proof.
  intros s A m H. eapply dT_conseq; [exact H| intros d (HR & _ & _); exact HR|].
  intros a d HR. exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) HR).
Qed.
Lemma RU_tail : forall s {A} (m : MDP A), KHT (RUN s) m -> dT (fun d : DS => RUN s (d_h d)) m (fun _ d => RUN s (d_h d)).
Proof. intros s A m H. exact H. Qed.


Lemma RU_gzq_handle : forall s,
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.gzq_handle PStateA aptr)
     (fun h d => QRU s (d_h d) (zt_sys (d_t d)) /\
        forall slot n g, h = Some (slot, n, g) -> runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s. unfold ArmsGzqS.gzq_handle, DslPrimD.ret.
  eapply dT_bind; [apply RU_hget| intros w].
  apply dT_pre_constR. intros Fw.
  destruct w as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:He; [destruct o|];
      apply dT_ret; intros d Hd; (split; [exact Hd|]); intros slot' n' g' E; try discriminate E.
    injection E as <- <- <-. exact (Fw slot e _ eq_refl He).
  - apply dT_ret. intros d Hd. split; [exact Hd| intros slot' n' g' E; discriminate E].
Qed.


End Logic.
