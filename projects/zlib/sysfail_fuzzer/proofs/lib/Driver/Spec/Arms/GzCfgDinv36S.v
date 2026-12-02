(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunNoWf GzCloseRunNoWf GzOpenRunNoWf GzDopenM GzDopenRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepGz DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep35.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Theorem ad_step_36 : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (GzCfgArmsS.op_gz_dopen (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros RUN d s (Hd & Hr & Hp).
  pose proof (KGZ_J_of_run RUN) as KG.
  assert (H : dT (fun x => x = d) (GzCfgArmsS.op_gz_dopen (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps)
                 (fun _ x => dinv x)).
  { pose proof (W_start d Hd (proj1 (proj2 Hp)) Hr) as W0.    
    unfold GzCfgArmsS.op_gz_dopen.
     
    eapply (stepW _ _ 0 _ d d _ _ W0 ltac:(lia) (choice_J 4)). intros src d2 _ W2.
     
    match goal with |- dT _ (bindD ?P ?K) _ =>
      eapply (stepW P K 0 _ d d2 (fun _ => True) _ W2 ltac:(lia)) end.
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (hget_J K_FD)| lia| intros; exact I]|]. intros w _. apply JAt_ret. exact I.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (choice_J 16)| lia| intros; exact I]|]. intros c _. apply JAt_ret. exact I.
      - apply JAt_ret. exact I.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (choice_J _)| lia| intros; exact I]|]. intros c _. apply JAt_ret. exact I. }
    intros fdo d3 _ W3.
    destruct fdo as [fd|]; [| exact (retW _ _ d d3 W3)]. cbv beta iota.
     
    eapply (stepW _ _ 0 _ d d3 _ _ W3 ltac:(lia) DinvKeep35.gz_modeD_J). intros [mode rw] d4 Vm W4. cbv beta iota.
    cbn [snd] in Vm.
     
    pose proof W4 as ((D4 & O4 & F4) & (_ & Han & _) & Hk4).
    assert (R4 : d_alloc_n d4 + GzDopenRun.GZDOPEN_TICKS < 2^31)
      by (destruct F4; unfold GzDopenRun.GZDOPEN_TICKS, ARM_TICKS_MAX in *; lia).
    eapply (stepW_at _ _ GzDopenRun.GZDOPEN_TICKS _ d d4 _ _ W4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
              (DinvKeep35.zliftS_val_J GzDopenRun.GZDOPEN_TICKS _ _ _ _ d4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
                 (GzDopenRun.gzdopen_run ZHooksD.G0 fd mode) D4 O4 R4)).
    intros r d5 Vr W5.
     
    unfold DslZlibDS.znote.
    eapply (noteW _ _ _ d d5 _ W5 ltac:(unfold GzDopenRun.GZDOPEN_TICKS, ARM_TICKS_MAX; lia)). intros d6 W6.
     
    destruct r as [g|]; [| exact (retW _ _ d d6 W6)].
    assert (OKg : GzCloseRunS.gzclose_ok g).
    { destruct Vr as (kept & HR & ND). destruct (HR g eq_refl) as [-> Hok].
      exact (GzOpenRunNoWf.gzclose_ok_of_open g Hok ND). }
    eapply (hputW K_GZ (Some (ZO_gz g)) _ _ _ d d6 _ KG W6).
    - unfold GzDopenRun.GZDOPEN_TICKS, GZCLOSE_TICKS_S, ARM_TICKS_MAX. lia.
    - unfold K_GZ. lia.
    - destruct Vm as [ -> | [ -> | -> ] ]; cbn; unfold GZ_R, GZ_W; lia.
    - intros bs [E|E]; cbn in E; discriminate E.
    - intros g' E. injection E as <-. exact OKg.
    - intros slot d7 W7. exact (retW _ _ d d7 W7). }
  exact (H d s eq_refl).
Qed.
