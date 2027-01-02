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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import GzipPositionLogic.
Section Inputs.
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
Definition QS (s : Z) (d : DS) : Prop :=
  QRU s (d_h d) (zt_sys (d_t d)) /\ BudKeepC.SB d.

Lemma tri_QS : forall s, BudKeepC.tri (QS s).
Proof.
  intros s d d' [H S] E1 E2 E3. split; [rewrite E1, E2; exact H|].
  unfold BudKeepC.SB in *. rewrite E1, E3. exact S.
Qed.
Lemma tri_QRU : forall s, BudKeepC.tri (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))).
Proof. intros s d d' H E1 E2 E3. rewrite E1, E2. exact H. Qed.

Lemma RS_frame : forall s {A} (m : MDP A), BudKeepC.KT m ->
  dT (QS s) m (fun _ d => QS s d).
Proof. intros s A m H. exact (BudKeepC.dT_KT m (QS s) (tri_QS s) H). Qed.

Lemma RS_of_KHT : forall s {A} (m : MDP A), KHT (RUN (s - 1)) m -> dT (QS s) m (fun _ d => RUN s (d_h d)).
Proof. intros s A m H. eapply dT_conseq; [exact (RU_of_KHT s m H)| intros d [Hd _]; exact Hd| auto]. Qed.

Lemma RS_lift_grow : forall {A} s b g (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (out : A -> GzStateS.gzst),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
     GzGrowS.grow b g (out a)) ->
  b <= GzBoundS.GZ_STEP -> 1 <= s -> runU (s - 1) g ->
  dT (QS s) (ZHooksS.zliftS (St:=PStateA) (ptr:=aptr) dm afreeD ZHooksD.G0 m)
     (fun a d => RUN (s - 1) (d_h d) /\ runU s (out a)).
Proof.
  intros A s b g m out Hm Hb Hs Hg.
  eapply dT_conseq; [exact (RU_lift_grow resv s b g m out Hm Hb Hs Hg)| intros d [Hd _]; exact Hd| auto].
Qed.

Lemma RS_hget : forall s kind,
  dT (QS s) (dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) Lz kind)
     (fun w d => QS s d /\ forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
        runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s kind.
  eapply dT_conseq; [apply (BudKeepC.dT_hget_e (QS s) kind (tri_QS s))
                    | intros d H; exact H|].
  intros w d [HQ Hw]. split; [exact HQ|]. intros slot e g Ew He. subst w. cbv beta iota in Hw. rewrite <- Hw in He.
  destruct HQ as ((HR & HO & _) & _). exact (conj (HR slot g He) (HO slot g He)).
Qed.

Lemma RS_stage : forall s cap kind,
  dT (QS s) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptr cap kind)
     (fun bs d => QS s d /\ Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros s cap kind.
  eapply dT_conseq; [apply (BudKeepC.dT_stage_val cap kind
                             (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (tri_QRU s))| intros d H; exact H|].
  intros bs d [HQ [Hb Hl]]. exact (conj HQ (conj Hb Hl)).
Qed.

Lemma KT_take_ru : forall cap,
  BudKeepC.KT (dsl_take (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) Lz cap).
Proof.
  intros cap. unfold dsl_take.
  apply BudKeepC.KT_bind;
    [apply BudKeepC.KT_bounded| intros want].
  apply BudKeepC.KT_pure. intros d. destruct d. repeat split; reflexivity.
Qed.

Lemma KT_u32_ru : BudKeepC.KT (dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
Proof.
  unfold dsl_u32, DslPrimD.ret.
  apply BudKeepC.KT_bind;
    [apply BudKeepC.KT_u16| intros a].
  apply BudKeepC.KT_bind;
    [apply BudKeepC.KT_u16| intros b].
  apply BudKeepC.KT_ret.
Qed.

Lemma RS_cstr : forall s cap,
  dT (QS s) (dsl_cstr (T:=zt) (H:=zobj) dm Lz cap)
     (fun so d => QS s d /\ forall cs, so = Some cs ->
        exists p, cs = map DslPrimD.byte_of p ++ repeatN 1 0 /\ (length p <= N.to_nat cap)%nat).
Proof.
  intros s cap. unfold dsl_cstr.
  eapply dT_bind with (R := fun p d => QS s d /\ (length p <= N.to_nat cap)%nat).
  { eapply dT_conseq;
      [apply (BudKeepC.dT_and
                (dsl_take (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) Lz cap) (QS s));
         [apply RS_frame, KT_take_ru|
          eapply dT_conseq; [apply BudKeepC.dT_take_val
                            | intros d (_ & _ & HP); exact HP| intros p d H; exact H]]
      | intros d H; exact H| intros p d [HQ [_ Hl]]; exact (conj HQ Hl)]. }
  intros p. apply dT_pre_constR. intros Hl. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  destruct (_ || _)%bool.
  - apply dT_ret. intros d Hd. split; [exact Hd| intros cs E; discriminate E].
  - eapply dT_bind; [apply RS_frame, BudKeepC.KT_zalloc| intros ok].
    apply dT_ret. intros d Hd. split; [exact Hd|].
    intros cs E. destruct ok; cbv beta iota in E; [| discriminate E]. injection E as <-. exists p. split; [reflexivity| exact Hl].
Qed.

Lemma RS_u8 : forall s, dT (QS s) (dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) (fun v d => QS s d /\ 0 <= v < 256).
Proof.
  intros s. unfold dsl_u8. apply dT_pure. intros d Hd.
  destruct (d_fe d <=? d_pc d); cbn [fst snd].
  - split; [exact Hd| lia].
  - split.
    + apply (tri_QS s d); [exact Hd| destruct d; reflexivity| destruct d; reflexivity| destruct d; reflexivity].
    + destruct Hd as [_ [_ Hp]]. apply GzRunsKeepD.znth_byte_ru. exact Hp.
Qed.
Lemma RS_u16 : forall s, dT (QS s) (dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) (fun v d => QS s d /\ 0 <= v < 65536).
Proof.
  intros s. unfold dsl_u16, DslPrimD.ret.
  eapply dT_bind; [apply RS_u8| intros a]. apply dT_pre_constR. intros Ha.
  eapply dT_bind; [apply RS_u8| intros b]. apply dT_pre_constR. intros Hb.
  apply dT_ret. intros d Hd. split; [exact Hd| lia].
Qed.

End Inputs.
