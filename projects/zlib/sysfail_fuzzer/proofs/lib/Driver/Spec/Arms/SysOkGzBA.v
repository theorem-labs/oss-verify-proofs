(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzqRun GzCloseRunS GzRunFacts ZHooksS GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysStateBody GzErrorS GzSeekM GzFlushM GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzCloseEndP GzCompRunPf GzCloseRunNoWf GzRunS GzPut_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintf_m GzPrintfRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS DinvGzqD ArmsGz4951S DinvGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPutDinvS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS SysOkGzKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvKeepDA DinvKeepHA DinvKeepZA DinvKeepSA DinvKeep58A DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkGzB SysWfSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysOkGzKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutDinvSA DinvGz4951SA.

Section SysOkGzBA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

Lemma TK_gzq_handleA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (@ArmsGzqS.gzq_handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr).
Proof.
  unfold ArmsGzqS.gzq_handle, DslPrimD.ret.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA| intros w].
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]; [destruct o|]|]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
Qed.

Section GzB.
  Variable A : SysState.sysS -> Prop.

  #[local] Abbreviation PSOKA := (fun d : DSA => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ A (zt_sys (d_t d))).

  Lemma TK_52A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (@ArmsGzqS.op_gz_tell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
  Proof.
    unfold ArmsGzqS.op_gz_tell, DslPrimD.ret, DslZlibDS.znote.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply TK_gzq_handleA| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Definition keeps_sysok_52_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_tell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_52A : keeps_sysok_52_stmtA.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_TKA A _ TK_52A). Qed.

  Lemma TK_54A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (@ArmsGzqS.op_gz_eof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
  Proof.
    unfold ArmsGzqS.op_gz_eof, DslPrimD.ret, DslZlibDS.znote.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply TK_gzq_handleA| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Definition keeps_sysok_54_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_eof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_54A : keeps_sysok_54_stmtA.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_TKA A _ TK_54A). Qed.

  Lemma TK_57A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (@ArmsGzqS.op_gz_error OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
  Proof.
    unfold ArmsGzqS.op_gz_error, DslPrimD.ret, DslZlibDS.znote.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply TK_gzq_handleA| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [| intros _; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    destruct (GzqS.gz_msgstr g) as [bs|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    unfold DslZlibDS.zreport, dsl_report. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA.
  Qed.

  Definition keeps_sysok_57_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_error OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_57A : keeps_sysok_57_stmtA.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_TKA A _ TK_57A). Qed.

  Lemma gzq_handle_SOKA : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 -> (forall h d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
    dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) g) Q.
  Proof.
    intros B g k d0 d1 Q S1 Hg. unfold ArmsGzqS.gzq_handle.
    eapply (dT_bind _ g _ (fun _ d2 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d2)).
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA K_GZ)).
      intros w d2 _ S2. rewrite Z.add_0_r in S2.
      destruct w as [[slot e]|]; [destruct (h_p e) as [o|]; [destruct o|]|];
        apply dT_ret; intros d E; subst d; exact S2.
    - intros h. apply dT_at. intros d2 S2. exact (Hg h d2 S2).
  Qed.

  Lemma gzq_handle_SOKokA : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 ->
    (forall h d2, (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
    dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) g) Q.
  Proof.
    intros B g k d0 d1 Q S1 Hg. unfold ArmsGzqS.gzq_handle.
    eapply (dT_bind _ g _ (fun h d2 => (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg)
                                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d2)).
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA K_GZ)).
      intros w d2 Vw S2. rewrite Z.add_0_r in S2.
      destruct w as [[slot e]|].
      + destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
        destruct (h_p e) as [o|] eqn:Ep; [destruct o|].
        all: apply dT_ret; intros d E; subst d; split; [| exact S2]; intros slot' n' gg' E'.
        all: try discriminate E'.
        all: inversion E'; subst; split; [exact Hn| apply Hok; first [exact Ep| reflexivity]].
      + apply dT_ret. intros d E; subst d. split; [intros slot' n' gg' E'; discriminate E'| exact S2].
    - intros h. apply dT_at. intros d2 [Vh S2]. exact (Hg h d2 Vh S2).
  Qed.

  Lemma zliftSOK_LA : forall {X B} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R (g : X -> MDA B)
      k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 -> 0 <= n -> k + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX -> GzRunFacts.gz_runL n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) g) Q.
  Proof.
    intros X B n j garb m own R g k d0 d1 Q S1 Hn Hk RUN HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftS_JA RESV ); [exact Hn| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_runLA n j garb m own R Hn RUN)| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A n j garb m own R RUN HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

  Lemma tail_TK_SOKA : forall {B} (m : MDA B) k (d0 d2 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m ->
    dT (fun d => d = d2) m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d))).
  Proof.
    intros B m k d0 d2 [_ S2] T.
    eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA m d2 T)| intros d E; exact E| intros a d E; rewrite E; exact S2].
  Qed.

  Hypothesis K53_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    ZIface.sbind (ZHooksS.gh_lseek (ZHooksS.hooksS ZHooksD.G0) (GzStateS.gz_fd g) 0 1)
                 (fun o => ZIface.sret (GzqS.gzoffset_m g o)) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
    A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_53_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_offset OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_53A : keeps_sysok_53_stmtA.
  Proof.
    unfold keeps_sysok_53_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_offset.
    apply (gzq_handle_SOKA _ 0 d0 d0 _ S0).
    intros h d2 S2. destruct h as [[[slot n] g]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    destruct (GzqS.gz_valid g).
    - eapply (zliftSOK_LA 0 0 ZHooksD.G0 _ [] (fun _ _ => True) _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzB.offset_lift_runW ZHooksD.G0 g []) (K53_A g)).
      intros r d3 S3. apply (tail_TK_SOKA _ _ d0 d3 S3).
      unfold DslZlibDS.znote, DslPrimD.ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
    - apply (tail_TK_SOKA _ _ d0 d2 S2).
      unfold DslZlibDS.znote, DslPrimD.ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA| intros r].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Hypothesis K56_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzqM.gzclearerr_hm (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_56_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_clearerr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_56A : keeps_sysok_56_stmtA.
  Proof.
    unfold keeps_sysok_56_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_clearerr.
    apply (gzq_handle_SOKokA _ 0 d0 d0 _ S0).
    intros h d2 Vh S2. destruct h as [[[slot n] g]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    destruct (Vh slot n g eq_refl) as (Hn & Hok).
    assert (HA : GzStateS.gz_err g = GzStateS.Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg)
      by (destruct Hok as (_ & _ & _ & X); exact X).
    eapply (zliftSOK_LA 0 0 ZHooksD.G0 _ (GzStateS.gz_blks g) _ _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (GzqRun.gzclearerr_run ZHooksD.G0 g (GzStateS.gz_blks g) HA (Permutation_refl _)) (K56_A g)).
    intros g1 d3 S3. apply (tail_TK_SOKA _ _ d0 d3 S3).
    unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.ret, DslPrimD.modify.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity| intros _].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Hypothesis K55_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzqM.gzdirect_hm (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_55_stmtA : Prop :=
    GzReadRun.gz_look_runB_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@ArmsGzqS.op_gz_direct OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_55A : keeps_sysok_55_stmtA.
  Proof.
    unfold keeps_sysok_55_stmtA. intros LOOK. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_direct.
    apply (gzq_handle_SOKokA _ 0 d0 d0 _ S0).
    intros h d2 Vh S2. destruct h as [[[slot n] g]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    destruct (Vh slot n g eq_refl) as (Hn & Hok).
    eapply (zliftSOK_LA 4 4 ZHooksD.G0 _ (GzStateS.gz_blks g) _ _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (DinvGzqD.gzdirect_run LOOK g Hok) (K55_A g)).
    intros rg d3 S3. destruct rg as [r g1]. apply (tail_TK_SOKA _ _ d0 d3 S3). cbv beta iota zeta.
    unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.ret, DslPrimD.modify.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity| intros _].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Lemma zliftSOK_WA : forall {X B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (g : X -> MDA B)
      k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 -> 0 <= n -> k + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogDA n garb m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKit.gz_wfk garb m ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) g) Q.
  Proof.
    intros X B n garb m g k d0 d1 Q S1 Hn Hk LOG HW HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftS_JA RESV ); [exact Hn| exact LOG| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_WA A garb m HW HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

  Lemma TK_refile_noteA : forall slot g1 n line (r : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (bindD (ZArmsGen.hstore (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) slot K_GZ (ZO_gz g1) n)
          (fun _ => bindD (DslZlibDS.znote (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa line) (fun _ => retD r))).
  Proof.
    intros slot g1 n line r. unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.modify.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity| intros _].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Hypothesis K49_A : forall (g : GzStateS.gzst) fl gh a gh', A (ZHooksS.gs_sys gh) ->
    GzFlushM.gzflush_m (ZHooksS.hooksS ZHooksD.G0) g fl gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_49_stmtA : Prop :=
    GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (ArmsGz4951S.op_gz_flush ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_49A : keeps_sysok_49_stmtA.
  Proof.
    unfold keeps_sysok_49_stmtA. intros COMP ZERO. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_flush.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA _)). intros w d1 Vw S1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 9) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)). intros c d2 _ S2. cbv zeta.
    destruct w as [[slot e]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    destruct (Vw slot e eq_refl) as [Hne [_ Hgz]].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2).
    assert (HW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
    { intros HM. destruct (Hgz g eq_refl) as (_ & [[HR _]|[_ HWk]] & _ & _); [| exact HWk].
      exfalso. rewrite HM in HR. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HR. lia. }
    eapply (zliftSOK_LA 16 16 ZHooksD.G0 _ (GzStateS.gz_blks g) (fun _ _ => True) _ _ d0 d2 _ S2 ltac:(lia)
              ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia) (DinvGz4951S.run_flushL COMP ZERO g _ HW) (K49_A g _)).
    intros [r g'] d3 S3. apply (tail_TK_SOKA _ _ d0 d3 S3). cbv beta iota zeta. apply TK_refile_noteA.
  Qed.

  Hypothesis K50_A : forall (g : GzStateS.gzst) off wh gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSeekM.gzseek_m (ZHooksS.hooksS ZHooksD.G0) g off wh gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_50_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (ArmsGz4951S.op_gz_seek ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_50A : keeps_sysok_50_stmtA.
  Proof.
    unfold keeps_sysok_50_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_seek.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA _)). intros w d1 _ S1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)). intros wh d2 _ S2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 6) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)). intros offsel d3 _ S3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d3 _ _ S3 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u16_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_u16A). intros mag d4 _ S4. cbv zeta.
    destruct w as [[slot e]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d4 S4)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d4 S4).
    eapply (zliftSOK_WA 0 ZHooksD.G0 _ _ _ d0 d4 _ S4 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvGz4951SA.gzlogD_of_runFA _ (DinvGz4951S.run_seekF _ _ _)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzB.seek_wfk _ _ _) (K50_A _ _ _)).
    intros [r g'] d5 S5. apply (tail_TK_SOKA _ _ d0 d5 S5). cbv beta iota zeta. apply TK_refile_noteA.
  Qed.

  Hypothesis K51_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSeekM.gzrewind_m (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_51_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (ArmsGz4951S.op_gz_rewind ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_51A : keeps_sysok_51_stmtA.
  Proof.
    unfold keeps_sysok_51_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_rewind.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA _)). intros w d1 _ S1.
    destruct w as [[slot e]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d1 S1)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d1 S1).
    eapply (zliftSOK_WA 0 ZHooksD.G0 _ _ _ d0 d1 _ S1 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvGz4951SA.gzlogD_of_runFA _ (DinvGz4951S.run_rewindF _)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzB.rewind_wfk _) (K51_A _)).
    intros [r g'] d2 S2. apply (tail_TK_SOKA _ _ d0 d2 S2). cbv beta iota zeta. apply TK_refile_noteA.
  Qed.

  Hypothesis K58_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Lemma gzc_call_sokAA : forall v (d1 : DSA) g, GzCloseRunS.gzclose_ok g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (GzCloseArmS.gzc_call ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD v g) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d))).
  Proof.
    intros v d1 g Hok S1.
    assert (RUN : forall gh a gh', ZHooksS.gs_log gh = [] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (ZHooksS.gs_sys gh) ->
                    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (ZHooksS.gs_sys gh')).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_SA A _ _ _ _ _ _
               (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine g Hok)).
      intros gh a gh' A0 E. exact (K58_A g gh a gh' Hok A0 E). }
    assert (L : dT (fun d => d = d1) (ZHooksS.zliftS ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g))
                  (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d)))) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A ZHooksD.G0 _ d1 RUN S1).
    unfold GzCloseArmS.gzc_call.
    destruct (v =? 0)%N; [exact L|].
    unfold GzCloseM.gzclose_m in L.
    destruct (v =? 1)%N.
    - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MR].
      + first [exact L | (rewrite MR in L; exact L)].
      + apply dT_ret. intros d ->. exact S1.
    - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [MW|MW].
      + first [exact L | (rewrite MW in L; exact L)].
      + apply dT_ret. intros d ->. exact S1.
  Qed.

  Definition keeps_sysok_58_stmtA : Prop :=
    GzCloseRunNoWf.gzclose_run_nowf_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (GzCloseArmS.op_gz_close ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_58A : keeps_sysok_58_stmtA.
  Proof.
    unfold keeps_sysok_58_stmtA. intros RUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold GzCloseArmS.op_gz_close.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep58A.hget_gz_JA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA _)). intros w d2 Vw S2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)). intros v d3 _ S3.
    destruct w as [[slot e]|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d3 S3)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d3 S3).
    cbv zeta.
    pose proof S3 as (((D3 & O3 & F3) & (Hx3 & Han3 & Hy3) & Hk3) & SA3).
    assert (R3 : d_alloc_n d3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31) by (destruct F3; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; lia).
    pose proof (Vw slot e g eq_refl Ep) as Hok.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOK_genA A _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S _ d0 d3 (fun _ => True) _ S3 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep58A.gzc_call_JA RESV RUN v d3 g D3 O3 Hok R3) (gzc_call_sokAA v d3 g Hok SA3)).
    intros r d4 _ S4. apply (tail_TK_SOKA _ _ d0 d4 S4).
    unfold DslPrimD.ret, DslZlibDS.znote.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA.
    - destruct (GzCloseArmS.gzc_closes v (h_n e)); [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
      unfold DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA. intros d. destruct d. reflexivity.
    - intros _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_tgetA| intros t]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Lemma zliftSOK_SA : forall {X B} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R (g : X -> MDA B)
      k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 -> 0 <= n -> k + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogDA n garb m -> GzRunS.gz_runS n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD X garb m) g) Q.
  Proof.
    intros X B n j garb m own R g k d0 d1 Q S1 Hn Hk LOG RUN HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftS_JA RESV ); [exact Hn| exact LOG| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_SA A n j garb m own R RUN HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

  Lemma TK_cstrA : forall cap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz cap).
  Proof. intros cap. unfold dsl_cstr. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_takeA| intros p; apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_dupA RESV )]. Qed.

  Hypothesis K47_A : forall (g : GzStateS.gzst) addr cs gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g addr cs gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_47_stmtA : Prop :=
    GzPutRun.gzputs_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@GzPutArmsS.op_gz_puts OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_47A : keeps_sysok_47_stmtA.
  Proof.
    unfold keeps_sysok_47_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA K_GZ)). intros w d1 Hw S1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 (0 + 0) d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvSA.cstr_bytes_JA RESV 4096) (TK_cstrA 4096)). intros so d2 Hso S2.
    destruct w as [[slot e]|]; cbv beta iota; [| destruct so; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (destruct so; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)).
    destruct so as [cs|]; cbv beta iota; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d2 S2)].
    pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs) (GzPutDinvS.wok_of_ok g (HOK g eq_refl))
                  (GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
    eapply (zliftSOK_SA 8 _ ZHooksD.G0 _ _ _ _ _ d0 d2 _ S2 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_eventsA 8 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)) RUN (K47_A g _ _)).
    intros [r g'] d3 S3. apply (tail_TK_SOKA _ _ d0 d3 S3). cbv beta iota.
    change (@GzPutArmsS.gz_hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e))
      with (@ZArmsGen.hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)).
    apply TK_refile_noteA.
  Qed.

  Hypothesis K48_A : forall (g : GzStateS.gzst) fmt args gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPrintf_m.gzprintf_x (ZHooksS.hooksS ZHooksD.G0) g fmt args gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_48_stmtA : Prop :=
    GzPrintfRun.gzprintf_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@GzPrintfArmS.op_gz_printf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_48A : keeps_sysok_48_stmtA.
  Proof.
    unfold keeps_sysok_48_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d0 D R Hp HA0) as S0.
    unfold GzPrintfArmS.op_gz_printf.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA K_GZ)). intros w d1 Hw S1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 9) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA _)). intros fmt d2 _ S2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u32_JA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.TK_of_KBA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_u32A)). intros a d3 _ S3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d3 _ _ S3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvSA.cstr_bytes_JA RESV 255) (TK_cstrA 255)). intros so d4 Hso S4.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d4 _ _ S4 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u16_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_u16A). intros wv d5 _ S5.
    unfold GzPrintfArmS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| destruct so; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d5 S5)].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (destruct so; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d5 S5)).
    destruct so as [cs|]; cbv beta iota zeta; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d0 d5 S5)].
    pose proof (HRUN g fmt a (GzPutArmsS.cstr_before_nul cs)
                  (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv)
                  (GzPutDinvS.wok_of_ok g (HOK g eq_refl)) (GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
    eapply (zliftSOK_SA 16 _ ZHooksD.G0 _ _ _ _ _ d0 d5 _ S5 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_eventsA 16 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)) RUN (K48_A g _ _)).
    intros [r g'] d6 S6. apply (tail_TK_SOKA _ _ d0 d6 S6). cbv beta iota.
    change (@GzPrintfArmS.gz_hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e))
      with (@ZArmsGen.hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)).
    apply TK_refile_noteA.
  Qed.

  Theorem keeps_sysok_47_58A :
    GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
    GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
    forall sc k, (47 <= k <= 58)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all RESV ) sc k).
  Proof.
    intros PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
    pose proof (keeps_sysok_48A PRINTF) as H48.
    assert (E : k = 47%N \/ k = 48%N \/ k = 49%N \/ k = 50%N \/ k = 51%N \/ k = 52%N \/ k = 53%N \/ k = 54%N \/ k = 55%N
                \/ k = 56%N \/ k = 57%N \/ k = 58%N) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]].
    - exact (keeps_sysok_47A PUTS).
    - exact H48.
    - exact (keeps_sysok_49A COMP ZERO).
    - exact keeps_sysok_50A.
    - exact keeps_sysok_51A.
    - exact keeps_sysok_52A.
    - exact keeps_sysok_53A.
    - exact keeps_sysok_54A.
    - exact (keeps_sysok_55A LOOK).
    - exact keeps_sysok_56A.
    - exact keeps_sysok_57A.
    - exact (keeps_sysok_58A CLOSE).
  Qed.
End GzB.

End SysOkGzBA_R.
