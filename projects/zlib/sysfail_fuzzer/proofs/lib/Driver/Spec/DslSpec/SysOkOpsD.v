(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS SysState.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD OIdef ZKillGzFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD SysWfKillD SysWfOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysOkKillD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section W.

   
  Lemma KW_ok_lo : forall k, (k <= 26)%N -> KW SysOkD.sys_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP k).
  Proof.
    intros k Hk.
    pose proof (SysWfKillD.KW_hclear raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HC.
    pose proof (SysWfKillD.KW_hput raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HP.
    pose proof (SysWfKillD.KW_hdrop raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HD.
    assert (Hn : (N.to_nat k <= 26)%nat) by lia.
    rewrite <- (N2Nat.id k). generalize dependent (N.to_nat k). clear k Hk. intros n Hn.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP.
    do 27 (destruct n as [|n];
      [ lazymatch goal with |- context [N.of_nat ?c] => let v := eval vm_compute in (N.of_nat c) in change (N.of_nat c) with v end;
        lazymatch goal with
        | |- KW _ (_ 0%N) => exact (KW_op0 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 1%N) => exact (KW_op1 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 2%N) => exact (KW_op2 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 3%N) => exact (KW_op3 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 4%N) => exact (KW_op4 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 5%N) => exact (KW_op5 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 6%N) => exact (KW_op6 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 7%N) => exact (KW_op7 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 8%N) => exact (KW_op8 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 9%N) => exact (KW_op9 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 10%N) => exact (KW_op10 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 11%N) => exact (KW_op11 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 12%N) => exact (KW_op12 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 13%N) => exact (KW_op13 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 14%N) => exact (KW_op14 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 15%N) => exact (KW_op15 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 16%N) => exact (KW_op16 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 17%N) => exact (KW_op17 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 18%N) => exact (KW_op18 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 19%N) => exact (KW_op19 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 20%N) => exact (KW_op20 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 21%N) => exact (KW_op21 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 22%N) => exact (KW_op22 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 23%N) => exact (KW_op23 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 24%N) => exact (KW_op24 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 25%N) => exact (KW_op25 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        | |- KW _ (_ 26%N) => exact (KW_op26 raw_malloc raw_free ps_so set_so_ps SysOkD.sys_ok HC HP HD)
        end
      | ]).
    lia.
  Qed.

   
  Definition PRE_ok (d : DS) : Prop := (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)).

  Lemma PRE_ok_kw : forall d, PRE_ok d -> SysOkD.sys_ok (zt_sys (d_t d)) /\ okg d.
  Proof. intros d [[_ [_ D]] S]. split; [exact S| exact (DinvLift.DPRE_okg d D)]. Qed.

   
  Theorem KSOK_lo : forall sc k, (k <= 26)%N ->
    SysOkD.keeps_sysok PRE_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
  Proof.
    intros sc k Hk.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP_lo by exact Hk.
    apply SysOkD.keeps_sysok_of_KW; [exact PRE_ok_kw| exact (KW_ok_lo k Hk)].
  Qed.

   
  Lemma KW_ok_27 : KW SysOkD.sys_ok (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkillD_defP zkillD_infP zkillD_gzP).
  Proof.
    pose proof (SysWfKillD.KW_hclear raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HC.
    pose proof (SysWfKillD.KW_hput raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HP.
    pose proof (SysWfKillD.KW_hdrop raw_malloc raw_free SysOkD.sys_ok SysOkKillD.KW_zkill_gz_ok) as HD.
    unfold op_mutateS, zkillD_defP, zkillD_infP, zkillD_gzP. kw_tac.
  Qed.
  Theorem KSOK_27 : SysOkD.keeps_sysok PRE_ok (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkillD_defP zkillD_infP zkillD_gzP).
  Proof. apply SysOkD.keeps_sysok_of_KW; [exact PRE_ok_kw| exact KW_ok_27]. Qed.

   
  Lemma okg_of_libinv : forall d : DS, dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d -> okg d.
  Proof.
    intros d D L i g H.
    exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFactsP.LIBG_libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (fun o x => x) d i g D L H)).
  Qed.
  Lemma okg_hclr : forall (d : DS) i, okg d -> okg (hclr i d).
  Proof. intros d i O. exact (okg_set d i h_empty O (fun g H => ltac:(discriminate H))). Qed.

   
  Theorem KSOK_K_def : forall i z ds, SysOkD.keeps_sysok
    (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds))
    (fun d => zkillD_defP z ds (hclr i d)).
  Proof.
    intros i z ds d s (S & D & L & _).
    pose proof (SysWfKillD.KW_zkill_def raw_malloc raw_free SysOkD.sys_ok z ds (hclr i d) s) as K.
    eapply tall_mono; [apply K; split; [exact S| apply okg_hclr, okg_of_libinv; assumption]|].
    intros p [H _]. exact H.
  Qed.
  Theorem KSOK_K_inf : forall i z st, SysOkD.keeps_sysok
    (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st))
    (fun d => zkillD_infP z st (hclr i d)).
  Proof.
    intros i z st d s (S & D & L & _).
    pose proof (SysWfKillD.KW_zkill_inf raw_malloc raw_free SysOkD.sys_ok z st (hclr i d) s) as K.
    eapply tall_mono; [apply K; split; [exact S| apply okg_hclr, okg_of_libinv; assumption]|].
    intros p [H _]. exact H.
  Qed.
  Theorem KSOK_K_gz : forall i g, SysOkD.keeps_sysok
    (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g))
    (fun d => zkillD_gzP g (hclr i d)).
  Proof.
    intros i g d s (S & D & L & H).
    pose proof (okg_of_libinv d D L) as O.
    pose proof (SysOkKillD.KW_zkill_gz_ok g (O i g H) (hclr i d) s) as K.
    eapply tall_mono; [apply K; split; [exact S| apply okg_hclr; exact O]|].
    intros p [H' _]. exact H'.
  Qed.
End W.
