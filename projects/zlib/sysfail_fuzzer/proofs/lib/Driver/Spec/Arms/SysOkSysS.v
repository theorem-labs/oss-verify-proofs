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

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).

 
Definition AB (d : DS) : Prop := SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

 
 
 
Lemma AB_TK : forall {A} (m : MDP A), SysWfSysS.TK m -> dT AB m (fun _ => AB).
Proof.
  intros A m T. apply dT_at. intros d1 A1.
  eapply dT_conseq; [exact (T (d_t d1))| intros d ->; reflexivity| intros a d E; unfold AB; rewrite E; exact A1].
Qed.

Lemma AB_KHS : forall {A} (m : MDP A), SysWfKeepD.KHS m -> dT AB m (fun _ => AB).
Proof.
  intros A m H. apply dT_at. intros d1 A1.
  eapply dT_conseq; [exact (H (d_h d1) (zt_sys (d_t d1)))| intros d ->; split; reflexivity|].
  intros a d [_ E]. unfold AB. rewrite E. exact A1.
Qed.

Lemma AB_back : forall {B} (m : MDP B) Q (d1 : DS), AB d1 -> dT AB m Q -> dT (fun d => d = d1) m Q.
Proof. intros B m Q d1 A1 H. eapply dT_conseq; [exact H| intros d ->; exact A1| intros a d X; exact X]. Qed.

 
Lemma absent_step1 : forall s s', SysReach.sys_step1 s s' -> SysAbsentOk.sys_absent_ok s -> SysAbsentOk.sys_absent_ok s'.
Proof.
  intros s s' S OK.
  destruct S as [(e & fl & r & e' & E)|[(e & fd & n & r & e' & bs & E)|[(e & fd & src & n & r & e' & E)|
                [(e & fd & off & wh & r & e' & E)|[(e & fd & r & e' & E)|(e & fd & cmd & arg & r & e' & E)]]]]].
  - eapply SysAbsentOk.sys_open_absent_ok; eassumption.
  - eapply SysAbsentOk.sys_read_absent_ok; eassumption.
  - eapply SysAbsentOk.sys_write_absent_ok; eassumption.
  - eapply SysAbsentOk.sys_lseek_absent_ok; eassumption.
  - eapply SysAbsentOk.sys_close_absent_ok; eassumption.
  - eapply SysAbsentOk.sys_fcntl_absent_ok; eassumption.
Qed.

 
Lemma AB_zliftS : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  SysReach.gz_sysreach m -> dT AB (ZHooksS.zliftS raw_malloc raw_free garb m) (fun _ => AB).
Proof.
  intros A garb m R. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind with (R := fun a d => a = d /\ AB d); [apply dT_get; intros d A1; split; [reflexivity| exact A1]| intros d1].
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh]|? ?|?|?] eqn:Em; try apply dT_unr.
  apply dT_at. intros d0 [<- A1].
  assert (Agh : SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys gh))
    by exact (SysReach.sysreach_keep _ absent_step1 _ _ (R garb _ a gh Em) A1).
  eapply dT_bind with (R := fun _ (_ : DS) => True);
    [eapply dT_conseq; [apply AB_KHS, SysWfKeepD.KHS_replay| intros d ->; exact A1| intros u d _; exact I]| intros u].
  eapply dT_bind with (R := fun _ => AB); [apply dT_modify; intros d _; destruct d; exact Agh| intros w].
  apply dT_ret. intros d Ad. exact Ad.
Qed.

Ltac ab_ret := first [ apply dT_ret; intros ? ?; assumption | unfold DslPrimD.ret; apply dT_ret; intros ? ?; assumption ].

 
Lemma AB_kill : forall kind p n, dT AB (KILLP kind p n) (fun _ => AB).
Proof.
  intros kind p n. unfold z_killS. destruct p as [o|]; [destruct o|].
  all: first
    [ solve [unfold zkillD_defP, zkillD_def; eapply dT_bind; [apply AB_KHS, SysWfKeepD.KHS_zlift| intros u; ab_ret]]
    | solve [unfold zkillD_infP, zkillD_inf; eapply dT_bind; [apply AB_KHS, SysWfKeepD.KHS_zlift| intros u; ab_ret]]
    | solve [unfold zkillD_gzP, zkillD_gz; eapply dT_bind; [apply AB_zliftS, GzSysKeep.gz_sysreach_gzclose| intros u; ab_ret]]
    | solve [ab_ret] ].
Qed.

Lemma AB_hclear : forall slot, dT AB (dsl_hclear (St:=PState) KILLP slot) (fun _ => AB).
Proof.
  intros slot. unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply AB_TK, SysWfSysS.TK_pure; intros d; reflexivity| intros e].
  match goal with |- dT _ (if ?b then _ else _) _ => destruct b end; [ab_ret|].
  eapply dT_bind; [apply AB_TK, SysWfSysS.TK_modify; intros d; reflexivity| intros u].
  apply AB_kill.
Qed.

Lemma AB_hput : forall kind p n, dT AB (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) (fun _ => AB).
Proof.
  intros kind p n. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply AB_TK, SysWfSysS.TK_choice| intros slot].
  eapply dT_bind; [apply AB_hclear| intros u].
  eapply dT_bind; [apply AB_TK, SysWfSysS.TK_modify; intros d; reflexivity| intros w].
  ab_ret.
Qed.

Lemma AB_keep_cap : forall kind cap p, dT AB (keep_capD raw_malloc raw_free kind cap p) (fun _ => AB).
Proof.
  intros kind cap p. unfold keep_capD, DslPrimD.ret. destruct p as [|b p]; [ab_ret|].
  eapply dT_bind; [apply AB_TK, SysWfSysS.TK_dup| intros q]. destruct q as [bs|]; [| ab_ret].
  eapply dT_bind; [apply AB_hput| intros s]. ab_ret.
Qed.

 
Lemma AB_put : forall {B} (t : zt) (g : unit -> MDP B) (P : DS -> Prop) Q,
  SysAbsentOk.sys_absent_ok (zt_sys t) -> dT AB (g tt) Q -> dT P (bindD (tput t) g) Q.
Proof.
  intros B t g P Q At Hg. eapply dT_bind with (R := fun _ => AB); [| intros []; exact Hg].
  unfold tput, DslPrimD.modify. apply dT_modify. intros d _. exact At.
Qed.

 
Lemma AB_tget_at : forall {B} (g : zt -> MDP B) Q,
  (forall d1, AB d1 -> dT (fun d => d = d1) (g (d_t d1)) Q) -> dT AB (bindD tget g) Q.
Proof.
  intros B g Q H. apply dT_at. intros d1 A1. unfold tget.
  eapply dT_bind with (R := fun t d => t = d_t d1 /\ d = d1); [apply dT_pure; intros d ->; split; reflexivity| intros t].
  apply dT_at. intros d [Et Ed]. subst t d. exact (H d1 A1).
Qed.

 
Ltac ab_tk :=
  first [ apply SysWfSysS.TK_choice | apply SysWfSysS.TK_take | apply SysWfSysS.TK_bounded | apply SysWfSysS.TK_fill
        | apply SysWfSysS.TK_hget | apply SysWfSysS.TK_note | apply SysWfSysS.TK_u8 | apply SysWfSysS.TK_u16
        | apply SysWfSysS.TK_dup | apply SysWfSysS.TK_zalloc
        | (apply SysWfSysS.TK_modify; intros ?; reflexivity) ].
Ltac ab_step :=
  lazymatch goal with
  | |- dT AB (bindD tget _) _ => fail
  | |- dT AB (bindD (tput _) _) _ => fail
  | |- dT AB (bindD (DslZlibDS.znote _ _ _) _) _ => unfold DslZlibDS.znote
  | |- dT AB (bindD (DslZlibDS.zreport _ _ _ _ _) _) _ => unfold DslZlibDS.zreport, dsl_report
  | |- dT AB (bindD (DslPrimD.modify _) _) _ => unfold DslPrimD.modify
  | |- dT AB (bindD (DslPrimD.ret _) _) _ => unfold DslPrimD.ret
  | |- dT AB (bindD _ _) _ =>
      eapply dT_bind with (R := fun _ => AB);
        [first [apply AB_TK; ab_tk | apply AB_hput | apply AB_keep_cap | solve [repeat ab_step]]| intros]
  | |- dT AB (if _ then _ else _) _ => apply dT_if
  | |- dT AB (match ?x with _ => _ end) _ => destruct x
  | |- dT AB (let _ := _ in _) _ => cbv zeta
  | |- dT AB (retD _) _ => ab_ret
  | |- dT AB (DslPrimD.ret _) _ => ab_ret
  end.

 
 
 
Lemma AB_28 : dT AB (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_sys_plan. repeat ab_step.
  apply AB_tget_at. intros d1 A1. cbv beta.
  eapply AB_put; [exact (SysAbsentOk.sysm_plan_absent_ok _ _ _ _ _ A1)|]. repeat ab_step.
Qed.

Lemma AB_29 : dT AB (@SysArmsS.op_file_set PState bptr ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_file_set. repeat ab_step.
  apply AB_tget_at. intros d1 A1. cbv beta.
  destruct (SysState.sysm_file_set (zt_sys (d_t d1)) _ _ false) as [r s'] eqn:EF.
  eapply AB_put; [exact (SysAbsentOk.sysm_file_set_absent_ok _ _ _ _ _ _ EF A1)|]. repeat ab_step.
Qed.

Lemma AB_30 : dT AB (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_file_get. repeat ab_step.
  apply AB_tget_at. intros d1 A1. cbv beta zeta. apply (AB_back _ _ d1 A1).
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  repeat ab_step.
Qed.

Lemma AB_31 : dT AB (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_file_unlink. apply AB_tget_at. intros d1 A1. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d1))) as [r s'] eqn:EU.
  eapply AB_put; [exact (SysAbsentOk.sysm_unlink_absent_ok _ _ _ EU A1)|]. repeat ab_step.
Qed.

Lemma AB_32 : dT AB (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_sys_stat. apply AB_tget_at. intros d1 A1. cbv beta zeta. apply (AB_back _ _ d1 A1).
  repeat ab_step.
Qed.

Lemma AB_33 : dT AB (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_fd_open. repeat ab_step.
  apply AB_tget_at. intros d1 A1. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply AB_put; [exact (SysAbsentOk.sysm_open_absent_ok _ _ _ _ _ _ EO A1)|]. repeat ab_step.
Qed.

Lemma AB_34 : dT AB (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps) (fun _ => AB).
Proof.
  unfold SysArmsS.op_fd_close. repeat ab_step.
  all: apply AB_tget_at; intros d1 A1; cbv beta.
  all: match goal with |- context [SysState.sysm_close ?s ?e ?f] => destruct (SysState.sysm_close s e f) as [[r e'] s'] eqn:EC end.
  all: eapply AB_put; [exact (SysAbsentOk.sysm_close_absent_ok _ _ _ _ _ _ EC A1)|]; repeat ab_step.
Qed.

 
 
 
Lemma keeps_sysok_of : forall {A} (m : MDP A),
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) m -> dT AB m (fun _ => AB) ->
  SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d))) m.
Proof.
  intros A m W Ab d s [Pd [_ Ad]]. exact (SysWfSysS.tall_andS _ _ _ (W d s Pd) (Ab d s Ad)).
Qed.

 
Definition GZCLOSE_RUN : GzCloseRunS.gzclose_run_stmt :=
  GzCloseRunP.gzclose_run_proof GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine.

#[local] Abbreviation PO := (fun d : DS => (dinv d /\ arm_room d /\ DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d))).

Definition keeps_sysok_28_stmt : Prop := SysOkD.keeps_sysok PO (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).
Definition keeps_sysok_29_stmt : Prop := SysOkD.keeps_sysok PO (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).
Definition keeps_sysok_30_stmt : Prop :=
  SysOkD.keeps_sysok PO (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_sysok_31_stmt : Prop := SysOkD.keeps_sysok PO (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).
Definition keeps_sysok_32_stmt : Prop := SysOkD.keeps_sysok PO (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).
Definition keeps_sysok_33_stmt : Prop :=
  SysOkD.keeps_sysok PO (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_sysok_34_stmt : Prop := SysOkD.keeps_sysok PO (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).

Lemma keeps_sysok_28 : keeps_sysok_28_stmt. Proof. exact (keeps_sysok_of _ SysWfSysS.keeps_sysw_28 AB_28). Qed.
Lemma keeps_sysok_29 : keeps_sysok_29_stmt. Proof. exact (keeps_sysok_of _ SysWfSysS.keeps_sysw_29 AB_29). Qed.
Lemma keeps_sysok_30 : keeps_sysok_30_stmt. Proof. exact (keeps_sysok_of _ (SysWfSysS.keeps_sysw_30 GZCLOSE_RUN) AB_30). Qed.
Lemma keeps_sysok_31 : keeps_sysok_31_stmt. Proof. exact (keeps_sysok_of _ SysWfSysS.keeps_sysw_31 AB_31). Qed.
Lemma keeps_sysok_32 : keeps_sysok_32_stmt. Proof. exact (keeps_sysok_of _ SysWfSysS.keeps_sysw_32 AB_32). Qed.
Lemma keeps_sysok_33 : keeps_sysok_33_stmt. Proof. exact (keeps_sysok_of _ (SysWfSysS.keeps_sysw_33 GZCLOSE_RUN) AB_33). Qed.
Lemma keeps_sysok_34 : keeps_sysok_34_stmt. Proof. exact (keeps_sysok_of _ SysWfSysS.keeps_sysw_34 AB_34). Qed.

 
Lemma KSOK_sys_inst : forall sc k, (28 <= k <= 34)%N ->
  SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
    (ZArmsGenS48.z_stepS_fin sc k).
Proof.
  intros sc k Hk.
  assert (E : k = 28%N \/ k = 29%N \/ k = 30%N \/ k = 31%N \/ k = 32%N \/ k = 33%N \/ k = 34%N) by lia.
  destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]].
  - exact keeps_sysok_28.
  - exact keeps_sysok_29.
  - exact keeps_sysok_30.
  - exact keeps_sysok_31.
  - exact keeps_sysok_32.
  - exact keeps_sysok_33.
  - exact keeps_sysok_34.
Qed.
