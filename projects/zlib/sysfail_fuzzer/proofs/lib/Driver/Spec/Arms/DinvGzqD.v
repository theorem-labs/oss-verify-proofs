(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS GzqM GzCloseRunS GzReadRun GzReadFuel GzReadM StrError
  GzRunFacts.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS DinvGzqS DinvGzqL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma gzdirect_run : GzReadRun.gz_look_runB_stmt -> forall g, GzCloseRunS.gzclose_ok g ->
  GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) (GzStateS.gz_blks g) (fun _ _ => True).
Proof.
  intros LOOK g (_ & HM & _ & HMSG). unfold GzqM.gzdirect_hm.
  destruct (GzqS.gzdirect_looks g) eqn:LK.
  - unfold GzqS.gzdirect_looks in LK. apply andb_prop in LK. destruct LK as [LK H0]. apply andb_prop in LK.
    destruct LK as [HR _]. apply Z.eqb_eq in HR. apply Z.eqb_eq in H0.
    assert (RI : GzReadRun.gz_rinvE g).
    { split; [| exact HMSG]. split; [| exact H0].
      destruct HM as [(_ & RH)|(HW & _)]; [exact RH|]. rewrite HR in HW. discriminate HW. }
    eapply (GzRunFacts.gz_runL_weaken ((4 + 0) + 0) ((4 + 0) + 0) 4 4 ZHooksD.G0 _ _ _ (fun _ _ => True));
      [lia | lia | intros a k H; exact I |].
    apply (GzRunFacts.gz_runL_bind (4 + 0) (4 + 0) 0 0 ZHooksD.G0
             (fun hk => ZIface.sbind (@GzReadFuel.rd_look StrError.strerror_m _ hk g)
                          (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
             (fun g1 _ => ZIface.sret (GzqS.gzdirect_m g1, g1)) (GzStateS.gz_blks g) (fun _ _ => True) (fun _ _ => True));
      [lia | |].
    + apply (GzRunFacts.gz_runL_bind 4 4 0 0 ZHooksD.G0 (fun hk => @GzReadFuel.rd_look StrError.strerror_m _ hk g)
               (fun rg _ => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))) (GzStateS.gz_blks g) (GzReadRun.rrelB g)
               (fun _ _ => True)); [lia | exact (LOOK g RI) |].
      intros a kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
    + intros a kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  - eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 4 4 ZHooksD.G0 _ _ _ (fun _ _ => True));
      [lia | lia | intros a k H; exact I |].
    apply (GzRunFacts.gz_runL_bind 0 0 0 0 ZHooksD.G0 (fun _ => ZIface.sret g)
             (fun g1 _ => ZIface.sret (GzqS.gzdirect_m g1, g1)) (GzStateS.gz_blks g) (fun _ _ => True) (fun _ _ => True));
      [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | exact I] |].
    intros a kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
Qed.

 
 
 
Definition ad_step_55_stmt : Prop :=
  GzReadRun.gz_look_runB_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma ad_step_55 : ad_step_55_stmt.
Proof.
  unfold ad_step_55_stmt. intros LOOK. apply DinvGzqS.dT_keeps. apply dT_at. intros d0 (D & R & Hp).
  pose proof (WK_start d0 D (DPRE_okg d0 Hp) R) as W0.
  unfold ArmsGzqS.op_gz_direct.
  apply (DinvGzqL.gzq_handle_WK _ 0 d0 d0 _ W0).
  intros h d2 Vh W2. destruct h as [[[slot n] g]|].
  - destruct (Vh slot n g eq_refl) as (Hn & Hok).
    pose proof (gzlogD_of_runL 4 4 ZHooksD.G0 _ _ _ ltac:(lia) (gzdirect_run LOOK g Hok)) as LOG.
    pose proof (WK_sys 0 d0 d2 W2 (DPRE_sys d0 Hp)) as SW.
    destruct W2 as (W2 & _).
    eapply (zliftSW 4 ZHooksD.G0 _ _ 0 d0 d2 _ W2 SW ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia) LOG).
    intros rg d3 W3. destruct rg as [r g1]. pose proof (TJ_of_W _ _ _ W3) as T3.
    eapply (hstoreT slot K_GZ (ZO_gz g1) n _ (0 + 4) d0 d3 _ T3).
    { unfold K_GZ. lia. }
    { exact Hn. }
    { intros bs [E|E]; discriminate E. }
    intros d4 T4. unfold DslZlibDS.znote.
    eapply (noteT _ _ (0 + 4) d0 d4 _ T4); [unfold ARM_TICKS_MAX; lia|].
    intros d5 T5. exact (retT _ _ d0 d5 T5).
  - exact (retW _ _ d0 d2 (proj1 W2)).
Qed.
