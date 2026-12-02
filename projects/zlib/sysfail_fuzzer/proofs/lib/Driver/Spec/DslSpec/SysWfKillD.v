(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS GzCloseM GzCloseRunS GzRunS GzCloseEndP GzCompRunPf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Kill.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma dT_pre_const : forall {A} (m : MD A) (P : DS -> Prop) (C : Prop) Q,
    (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
  Proof. intros A m P C Q H d s [HP HC]. exact (H HC d s HP). Qed.

   
  Lemma KW_zkill_def : forall (I : SysState.sysS -> Prop) z ds, KW I (zkillD_def (St:=St) (ptr:=ptr) dmalloc dfree z ds).
  Proof.
    intros I z ds. apply KW_of_KHS. khs_start. unfold zkillD_def, DslPrimD.ret.
    apply KHSa_bind; [apply KHSa_of, KHS_zlift| intros _; khs_step].
  Qed.
  Lemma KW_zkill_inf : forall (I : SysState.sysS -> Prop) z st, KW I (zkillD_inf (St:=St) (ptr:=ptr) dmalloc dfree z st).
  Proof.
    intros I z st. apply KW_of_KHS. khs_start. unfold zkillD_inf, DslPrimD.ret.
    apply KHSa_bind; [apply KHSa_of, KHS_zlift| intros _; khs_step].
  Qed.

  

  Lemma KW_zliftS : forall (I : SysState.sysS -> Prop) {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A),
    (forall gh a gh', ZHooksS.gs_log gh = [] -> I (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
       I (ZHooksS.gs_sys gh')) ->
    KW I (ZHooksS.zliftS (St:=St) (ptr:=ptr) dmalloc dfree garb m).
  Proof.
    intros I A garb m Hm. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    apply KW_at. intros d0 W0 O0.
    eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
    intros d. apply dT_at. intros d1 [-> ->].
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
    pose proof (Hm (ZHooksS.gs0 d0) a gh' eq_refl W0 Erun) as W'.
    eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
    - eapply dT_conseq; [exact (KH_replay dmalloc dfree _ (d_h d0))| intros d ->; reflexivity| auto].
    - intros _. eapply dT_bind with (R := fun _ (d' : DS) => I (zt_sys (d_t d')) /\ okg d').
      + apply dT_modify. intros d E. split.
        * destruct d. cbn. exact W'.
        * apply (okg_eqh d0); [destruct d; cbn in E |- *; exact E| exact O0].
      + intros _. apply dT_ret. auto.
  Qed.

  

  Lemma KW_zliftS_runS : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
    GzRunS.gz_runS n j garb m own R -> KW SysState.sys_wf (ZHooksS.zliftS (St:=St) (ptr:=ptr) dmalloc dfree garb m).
  Proof.
    intros A n j garb m own R H. apply KW_zliftS. intros gh a gh' L0 W E.
    destruct (H gh L0 W) as (a1 & gh1 & E1 & _ & _ & _ & _ & _ & _ & _ & W1 & _).
    rewrite E in E1. injection E1 as <- <-. exact W1.
  Qed.

   
  Lemma KW_zkill_gz : forall g, GzCloseRunS.gzclose_ok g -> KW SysState.sys_wf (zkillD_gz (St:=St) (ptr:=ptr) dmalloc dfree g).
  Proof.
    intros g Hok. unfold zkillD_gz, DslPrimD.ret.
    apply KW_bind; [| intros _; apply KW_ret].
    eapply KW_zliftS_runS.
    exact (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine g Hok).
  Qed.

  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

  Section Inv.
    Variable I : SysState.sysS -> Prop.
     
    Hypothesis KGZ : forall g, GzCloseRunS.gzclose_ok g -> KW I (zkillD_gz (St:=St) (ptr:=ptr) dmalloc dfree g).

     
    Lemma KW_kill : forall kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
      KW I (KILL kind p n).
    Proof.
      intros kind p n Hp. unfold z_killS, DslPrimD.ret.
      destruct p as [o|]; [destruct o|];
        first [ apply KW_zkill_def | apply KW_zkill_inf | apply KGZ, Hp; reflexivity | apply KW_ret ].
    Qed.

     
    Lemma KW_hclear : forall slot, KW I (dsl_hclear (St:=St) KILL slot).
    Proof.
      intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
      eapply dT_bind with (R := fun e (d : DS) => (I (zt_sys (d_t d)) /\ okg d)
                                  /\ (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g)).
      - unfold handle_at. apply dT_pure. intros d [W O]. cbn [fst snd]. split; [split; assumption|].
        intros g Hg. exact (O slot g Hg).
      - intros e. apply dT_pre_const. intros He.
        apply KW_if; [apply KW_ret|].
        apply KW_bind; [apply (KW_modify_set I slot (fun _ => h_empty)); cbn; intros _ g Hg; discriminate Hg| intros _].
        apply KW_kill. exact He.
    Qed.

     
    Lemma KW_hput : forall (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
      KW I (dsl_hput (St:=St) L KILL kind p n).
    Proof.
      intros L kind p n Hp. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
      apply KW_bind; [apply KW_of_KHS, KHS_choice| intros slot].
      apply KW_bind; [apply KW_hclear| intros _].
      apply KW_bind; [apply (KW_modify_set I slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); cbn;
                      intros _ g Hg; exact (Hp g Hg)| intros _].
      apply KW_ret.
    Qed.

     
    Lemma KW_hdrop : forall (L : dsl_limits) kind, KW I (dsl_hdrop (St:=St) L KILL kind).
    Proof.
      intros L kind. unfold dsl_hdrop, DslPrimD.ret.
      apply KW_bind; [apply KW_of_KHS, KHS_choice| intros start].
      apply KW_bind; [apply KW_get| intros d].
      destruct (hscan _ _ _ _ _ _); [| apply KW_ret].
      apply KW_bind; [apply KW_hclear| intros _]. apply KW_ret.
    Qed.
  End Inv.

   
  Lemma KW_kill_wf : forall kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    KW SysState.sys_wf (KILL kind p n).
  Proof. exact (KW_kill SysState.sys_wf KW_zkill_gz). Qed.
  Lemma KW_hclear_wf : forall slot, KW SysState.sys_wf (dsl_hclear (St:=St) KILL slot).
  Proof. exact (KW_hclear SysState.sys_wf KW_zkill_gz). Qed.
  Lemma KW_hput_wf : forall (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    KW SysState.sys_wf (dsl_hput (St:=St) L KILL kind p n).
  Proof. exact (KW_hput SysState.sys_wf KW_zkill_gz). Qed.
  Lemma KW_hdrop_wf : forall (L : dsl_limits) kind, KW SysState.sys_wf (dsl_hdrop (St:=St) L KILL kind).
  Proof. exact (KW_hdrop SysState.sys_wf KW_zkill_gz). Qed.
End Kill.
