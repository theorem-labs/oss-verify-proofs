(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf SysState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepS DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepA DinvKeepB DinvKeepI DinvKeepJ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation ZMDP := (DslMonad.MD PState bptr zt zobj Z).

Section Inst.
  Variables (p48 : ZMDP) (sc : Z).

  Definition PS (d : DS) : Prop := dinv d /\ arm_room d /\ DPRE d.

   
  Definition AD_HI_stmt : Prop := forall k, (28 <= k < 59)%N -> keeps_dinv PS (ZArmsGenS.z_stepS_allP p48 sc k).

   
  Lemma ad_lo : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall k, (k <= 26)%N -> keeps_dinv PS (ZArmsGen.z_stepD_allP k).
  Proof.
    intros RUN k Hk. destruct k as [|p]; [exact DinvKeepA.ad_step_0|].
    do 6 (try (destruct p as [p|p|]); try (exfalso; lia)).
    all: lazymatch goal with |- keeps_dinv _ (ZArmsGen.z_stepD_allP ?n) =>
      lazymatch n with
      | 1%N => exact (DinvKeepB.ad_step_1 RUN) | 2%N => exact (DinvKeepB.ad_step_2 RUN) | 3%N => exact (DinvKeepB.ad_step_3 RUN)
      | 4%N => exact (DinvKeepB.ad_step_4 RUN) | 5%N => exact (DinvKeepB.ad_step_5 RUN) | 6%N => exact (DinvKeepB.ad_step_6 RUN)
      | 7%N => exact (DinvKeepB.ad_step_7 RUN) | 8%N => exact (DinvKeepB.ad_step_8 RUN) | 9%N => exact (DinvKeepB.ad_step_9 RUN)
      | 10%N => exact (DinvKeepB.ad_step_10 RUN) | 11%N => exact (DinvKeepB.ad_step_11 RUN) | 12%N => exact (DinvKeepJ.ad_step_12 RUN)
      | 13%N => exact (DinvKeepB.ad_step_13 RUN) | 14%N => exact (DinvKeepI.ad_step_14 RUN) | 15%N => exact (DinvKeepJ.ad_step_15 RUN)
      | 16%N => exact (DinvKeepJ.ad_step_16 RUN) | 17%N => exact (DinvKeepI.ad_step_17 RUN) | 18%N => exact (DinvKeepI.ad_step_18 RUN)
      | 19%N => exact (DinvKeepI.ad_step_19 RUN) | 20%N => exact (DinvKeepJ.ad_step_20 RUN) | 21%N => exact (DinvKeepI.ad_step_21 RUN)
      | 22%N => exact (DinvKeepJ.ad_step_22 RUN) | 23%N => exact (DinvKeepJ.ad_step_23 RUN) | 24%N => exact (DinvKeepJ.ad_step_24 RUN)
      | 25%N => exact (DinvKeepA.ad_step_25 RUN) | 26%N => exact DinvKeepA.ad_step_26
      end end.
  Qed.

   
  Lemma zs_hi : forall k, (59 <= k)%N -> ZArmsGenS.z_stepS_allP p48 sc k = (DslMonad.retD DSL_SKIP : ZMDP).
  Proof.
    intros k Hk. unfold ZArmsGenS.z_stepS_allP.
    replace (k <=? 26)%N with false by (symmetry; apply N.leb_gt; lia).
    destruct k as [|p]; [lia|].
    do 7 (try (destruct p as [p|p|]); try (exfalso; lia); try reflexivity).
  Qed.

  Lemma kd_hi : forall k, (59 <= k)%N -> keeps_dinv PS (ZArmsGenS.z_stepS_allP p48 sc k).
  Proof.
    intros k Hk d s (D & _ & _). rewrite (zs_hi k Hk).
    assert (H : dT (fun x => x = d) (DslMonad.retD DSL_SKIP : ZMDP) (fun _ x => dinv x)) by (apply dT_ret; intros x ->; exact D).
    exact (H d s eq_refl).
  Qed.

   
  Theorem arm_dinv_inst : GzCloseRunNoWf.gzclose_run_nowf_stmt -> AD_HI_stmt ->
    arm_dinv (ZArmsGenS.z_stepS_allP p48 sc) zkillD_defP zkillD_infP zkillD_gzP.
  Proof.
    intros RUN HI. constructor.
    - intros k Hk H27. destruct (N.le_gt_cases k 26) as [Hlo|Hhi].
      + rewrite (ZArmsGenS.z_stepS_allP_lo p48 sc k Hlo). exact (ad_lo RUN k Hlo).
      + apply HI. lia.
    - exact ad_kill_def_inst.
    - exact ad_kill_inf_inst.
    - exact (ad_kill_gz_inst RUN).
  Qed.

   
  Lemma dinv_keep_hi : forall zser_def zser_inf zser_gz zser_fd k, (59 <= k)%N ->
    dinv_keep (ZArmsGenS.z_stepS_allP p48 sc) zkillD_defP zkillD_infP zkillD_gzP zser_def zser_inf zser_gz zser_fd k.
  Proof.
    intros zser_def zser_inf zser_gz zser_fd k Hk d s Hd Hr Hp.
    assert (H : dT (fun x => x = d) (dtD_step (zlib_targetSP (ZArmsGenS.z_stepS_allP p48 sc) zkillD_defP zkillD_infP zkillD_gzP
                                                  zser_def zser_inf zser_gz zser_fd) k) (fun _ x => dinv x)).
    { unfold zlib_targetSP, zlib_targetS, zlib_targetS_e. cbn [dtD_step]. unfold z_stepS.
      destruct (N.eqb_spec k 27) as [->|N27]; [lia|].
      destruct (N.leb_spec 28 k) as [H28|H28]; [| lia].
      eapply dT_bind with (R := fun t x => t = d_t d /\ x = d); [unfold tget; apply dT_pure; intros x ->; split; reflexivity|].
      intros t. apply dT_prop. intros ->. cbv zeta.
      destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys (d_t d))).
      + unfold znote, DslPrimD.ret.
        eapply dT_bind; [exact (note_J _ d Hd (DPRE_okg d Hp) ltac:(destruct Hr as (_ & _ & Hob); unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia))|].
        intros []. apply dT_ret. intros x (Dx & _ & _). exact Dx.
      + intros x s' ->. exact (kd_hi k Hk d s' (conj Hd (conj Hr Hp))). }
    exact (H d s eq_refl).
  Qed.

   
  Theorem dinv_keep_all_inst : GzCloseRunNoWf.gzclose_run_nowf_stmt -> AD_HI_stmt ->
    forall zser_def zser_inf zser_gz zser_fd,
      dinv_keep_all (ZArmsGenS.z_stepS_allP p48 sc) zkillD_defP zkillD_infP zkillD_gzP zser_def zser_inf zser_gz zser_fd.
  Proof.
    intros RUN HI zd zi zg zf k. destruct (N.lt_ge_cases k 59) as [Hk|Hk].
    - exact (dinv_keep_lt59 _ _ _ _ zd zi zg zf (arm_dinv_inst RUN HI) k Hk).
    - exact (dinv_keep_hi zd zi zg zf k Hk).
  Qed.
End Inst.
