(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseM ZHooksS GzCloseRunP GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysReach GzSysKeep.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfD SysWfKeepD SysOkD ZArmsGenS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkDA SysWfDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkSysS SysWfSysSA.

Section OSA.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation KILLPA := (@z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).

Definition ABA (d : DSA) : Prop := SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

Lemma AB_TKA : forall {A} (m : MDA A), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m -> dT ABA m (fun _ => ABA).
Proof.
  intros A m T. apply dT_at. intros d1 A1.
  eapply dT_conseq; [exact (T (d_t d1))| intros d ->; reflexivity| intros a d E; unfold ABA; rewrite E; exact A1].
Qed.

Lemma AB_KHSA : forall {A} (m : MDA A), SysWfKeepD.KHS m -> dT ABA m (fun _ => ABA).
Proof.
  intros A m H. apply dT_at. intros d1 A1.
  eapply dT_conseq; [exact (H (d_h d1) (zt_sys (d_t d1)))| intros d ->; split; reflexivity|].
  intros a d [_ E]. unfold ABA. rewrite E. exact A1.
Qed.

Lemma AB_backA : forall {B} (m : MDA B) Q (d1 : DSA), ABA d1 -> dT ABA m Q -> dT (fun d => d = d1) m Q.
Proof. intros B m Q d1 A1 H. eapply dT_conseq; [exact H| intros d ->; exact A1| intros a d X; exact X]. Qed.

Lemma AB_zliftSA : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  SysReach.gz_sysreach m -> dT ABA (ZHooksS.zliftS ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD garb m) (fun _ => ABA).
Proof.
  intros A garb m R. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind with (R := fun a d => a = d /\ ABA d); [apply dT_get; intros d A1; split; [reflexivity| exact A1]| intros d1].
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh]|? ?|?|?] eqn:Em; try apply dT_unr.
  apply dT_at. intros d0 [<- A1].
  assert (Agh : SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys gh))
    by exact (SysReach.sysreach_keep _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysS.absent_step1 _ _ (R garb _ a gh Em) A1).
  eapply dT_bind with (R := fun _ (_ : DSA) => True);
    [eapply dT_conseq; [apply AB_KHSA, SysWfKeepD.KHS_replay| intros d ->; exact A1| intros u d _; exact I]| intros u].
  eapply dT_bind with (R := fun _ => ABA); [apply dT_modify; intros d _; destruct d; exact Agh| intros w].
  apply dT_ret. intros d Ad. exact Ad.
Qed.

Ltac ab_retA := first [ apply dT_ret; intros ? ?; assumption | unfold DslPrimD.ret; apply dT_ret; intros ? ?; assumption ].

Lemma AB_killA : forall kind p n, dT ABA (KILLPA kind p n) (fun _ => ABA).
Proof.
  intros kind p n. unfold z_killS. destruct p as [o|]; [destruct o|].
  all: first
    [ solve [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA, zkillD_def; eapply dT_bind; [apply AB_KHSA, SysWfKeepD.KHS_zlift| intros u; ab_retA]]
    | solve [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA, zkillD_inf; eapply dT_bind; [apply AB_KHSA, SysWfKeepD.KHS_zlift| intros u; ab_retA]]
    | solve [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA, zkillD_gz; eapply dT_bind; [apply AB_zliftSA, GzSysKeep.gz_sysreach_gzclose| intros u; ab_retA]]
    | solve [ab_retA] ].
Qed.

Lemma AB_hclearA : forall slot, dT ABA (dsl_hclear (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) KILLPA slot) (fun _ => ABA).
Proof.
  intros slot. unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply AB_TKA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_pureA; intros d; reflexivity| intros e].
  match goal with |- dT _ (if ?b then _ else _) _ => destruct b end; [ab_retA|].
  eapply dT_bind; [apply AB_TKA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; reflexivity| intros u].
  apply AB_killA.
Qed.

Lemma AB_hputA : forall kind p n, dT ABA (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n) (fun _ => ABA).
Proof.
  intros kind p n. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply AB_TKA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros slot].
  eapply dT_bind; [apply AB_hclearA| intros u].
  eapply dT_bind; [apply AB_TKA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; reflexivity| intros w].
  ab_retA.
Qed.

Lemma AB_keep_capA : forall kind cap p, dT ABA (keep_capD ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD kind cap p) (fun _ => ABA).
Proof.
  intros kind cap p. unfold keep_capD, DslPrimD.ret. destruct p as [|b p]; [ab_retA|].
  eapply dT_bind; [apply AB_TKA, ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_dupA RESV )| intros q]. destruct q as [bs|]; [| ab_retA].
  eapply dT_bind; [apply AB_hputA| intros s]. ab_retA.
Qed.

Lemma AB_putA : forall {B} (t : zt) (g : unit -> MDA B) (P : DSA -> Prop) Q,
  SysAbsentOk.sys_absent_ok (zt_sys t) -> dT ABA (g tt) Q -> dT P (bindD (tput t) g) Q.
Proof.
  intros B t g P Q At Hg. eapply dT_bind with (R := fun _ => ABA); [| intros []; exact Hg].
  unfold tput, DslPrimD.modify. apply dT_modify. intros d _. exact At.
Qed.

Lemma AB_tget_atA : forall {B} (g : zt -> MDA B) Q,
  (forall d1, ABA d1 -> dT (fun d => d = d1) (g (d_t d1)) Q) -> dT ABA (bindD tget g) Q.
Proof.
  intros B g Q H. apply dT_at. intros d1 A1. unfold tget.
  eapply dT_bind with (R := fun t d => t = d_t d1 /\ d = d1); [apply dT_pure; intros d ->; split; reflexivity| intros t].
  apply dT_at. intros d [Et Ed]. subst t d. exact (H d1 A1).
Qed.

Ltac ab_tkA :=
  first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_takeA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_boundedA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_fillA
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_u8A | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_u16A
        | apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_dupA RESV ) | apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_zallocA RESV )
        | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros ?; reflexivity) ].
Ltac ab_stepA :=
  lazymatch goal with
  | |- dT ABA (bindD tget _) _ => fail
  | |- dT ABA (bindD (tput _) _) _ => fail
  | |- dT ABA (bindD (DslZlibDS.znote _ _ _) _) _ => unfold DslZlibDS.znote
  | |- dT ABA (bindD (DslZlibDS.zreport _ _ _ _ _) _) _ => unfold DslZlibDS.zreport, dsl_report
  | |- dT ABA (bindD (DslPrimD.modify _) _) _ => unfold DslPrimD.modify
  | |- dT ABA (bindD (DslPrimD.ret _) _) _ => unfold DslPrimD.ret
  | |- dT ABA (bindD _ _) _ =>
      eapply dT_bind with (R := fun _ => ABA);
        [first [apply AB_TKA; ab_tkA | apply AB_hputA | apply AB_keep_capA | solve [repeat ab_stepA]]| intros]
  | |- dT ABA (if _ then _ else _) _ => apply dT_if
  | |- dT ABA (match ?x with _ => _ end) _ => destruct x
  | |- dT ABA (let _ := _ in _) _ => cbv zeta
  | |- dT ABA (retD _) _ => ab_retA
  | |- dT ABA (DslPrimD.ret _) _ => ab_retA
  end.

Lemma AB_28A : dT ABA (@SysArmsS.op_sys_plan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_sys_plan. repeat ab_stepA.
  apply AB_tget_atA. intros d1 A1. cbv beta.
  eapply AB_putA; [exact (SysAbsentOk.sysm_plan_absent_ok _ _ _ _ _ A1)|]. repeat ab_stepA.
Qed.

Lemma AB_29A : dT ABA (@SysArmsS.op_file_set OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_file_set. repeat ab_stepA.
  apply AB_tget_atA. intros d1 A1. cbv beta.
  destruct (SysState.sysm_file_set (zt_sys (d_t d1)) _ _ false) as [r s'] eqn:EF.
  eapply AB_putA; [exact (SysAbsentOk.sysm_file_set_absent_ok _ _ _ _ _ _ EF A1)|]. repeat ab_stepA.
Qed.

Lemma AB_30A : dT ABA (@SysArmsS.op_file_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_file_get. repeat ab_stepA.
  apply AB_tget_atA. intros d1 A1. cbv beta zeta. apply (AB_backA _ _ d1 A1).
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  repeat ab_stepA.
Qed.

Lemma AB_31A : dT ABA (@SysArmsS.op_file_unlink OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_file_unlink. apply AB_tget_atA. intros d1 A1. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d1))) as [r s'] eqn:EU.
  eapply AB_putA; [exact (SysAbsentOk.sysm_unlink_absent_ok _ _ _ EU A1)|]. repeat ab_stepA.
Qed.

Lemma AB_32A : dT ABA (@SysArmsS.op_sys_stat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_sys_stat. apply AB_tget_atA. intros d1 A1. cbv beta zeta. apply (AB_backA _ _ d1 A1).
  repeat ab_stepA.
Qed.

Lemma AB_33A : dT ABA (@SysArmsS.op_fd_open OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_fd_open. repeat ab_stepA.
  apply AB_tget_atA. intros d1 A1. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply AB_putA; [exact (SysAbsentOk.sysm_open_absent_ok _ _ _ _ _ _ EO A1)|]. repeat ab_stepA.
Qed.

Lemma AB_34A : dT ABA (@SysArmsS.op_fd_close OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ => ABA).
Proof.
  unfold SysArmsS.op_fd_close. repeat ab_stepA.
  all: apply AB_tget_atA; intros d1 A1; cbv beta.
  all: match goal with |- context [SysState.sysm_close ?s ?e ?f] => destruct (SysState.sysm_close s e f) as [[r e'] s'] eqn:EC end.
  all: eapply AB_putA; [exact (SysAbsentOk.sysm_close_absent_ok _ _ _ _ _ _ EC A1)|]; repeat ab_stepA.
Qed.

Lemma keeps_sysok_ofA : forall {A} (m : MDA A),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) m -> dT ABA m (fun _ => ABA) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d))) m.
Proof.
  intros A m W Ab d s [Pd [_ Ad]]. exact (SysWfSysS.tall_andS _ _ _ (W d s Pd) (Ab d s Ad)).
Qed.

#[local] Abbreviation POA := (fun d : DSA => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d))).

Definition keeps_sysok_28_stmtA : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_sys_plan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_29_stmtA : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_file_set OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_30_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_file_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_31_stmtA : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_file_unlink OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_32_stmtA : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_sys_stat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_33_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_fd_open OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Definition keeps_sysok_34_stmtA : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA POA (@SysArmsS.op_fd_close OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysok_28A : keeps_sysok_28_stmtA. Proof. exact (keeps_sysok_ofA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_28A AB_28A). Qed.
Lemma keeps_sysok_29A : keeps_sysok_29_stmtA. Proof. exact (keeps_sysok_ofA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_29A AB_29A). Qed.
Lemma keeps_sysok_30A : keeps_sysok_30_stmtA. Proof. exact (keeps_sysok_ofA _ (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_30A RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysS.GZCLOSE_RUN) AB_30A). Qed.
Lemma keeps_sysok_31A : keeps_sysok_31_stmtA. Proof. exact (keeps_sysok_ofA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_31A AB_31A). Qed.
Lemma keeps_sysok_32A : keeps_sysok_32_stmtA. Proof. exact (keeps_sysok_ofA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_32A AB_32A). Qed.
Lemma keeps_sysok_33A : keeps_sysok_33_stmtA. Proof. exact (keeps_sysok_ofA _ (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_33A RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysS.GZCLOSE_RUN) AB_33A). Qed.
Lemma keeps_sysok_34A : keeps_sysok_34_stmtA. Proof. exact (keeps_sysok_ofA _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.keeps_sysw_34A AB_34A). Qed.

Lemma KSOK_sys_instA : forall sc k, (28 <= k <= 34)%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
    (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all RESV ) sc k).
Proof.
  intros sc k Hk.
  assert (E : k = 28%N \/ k = 29%N \/ k = 30%N \/ k = 31%N \/ k = 32%N \/ k = 33%N \/ k = 34%N) by lia.
  destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]].
  - exact keeps_sysok_28A.
  - exact keeps_sysok_29A.
  - exact keeps_sysok_30A.
  - exact keeps_sysok_31A.
  - exact keeps_sysok_32A.
  - exact keeps_sysok_33A.
  - exact keeps_sysok_34A.
Qed.

End OSA.
