(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS GzqM GzqRun GzCloseRunS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS DinvGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).



Lemma gzq_handle_WK : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  WK k d0 d1 ->
  (forall h d2, (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg) ->
     WK k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
  dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle PState bptr) g) Q.
Proof.
  intros B g k d0 d1 Q W1 Hg. unfold ArmsGzqS.gzq_handle.
  eapply (dT_bind _ g _ (fun h d2 => (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg)
                                    /\ WK k d0 d2)).
  - eapply (stepWK _ _ 0 k d0 d1 _ _ W1 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)).
    intros w d2 Vw W2. rewrite Z.add_0_r in W2.
    destruct w as [[slot e]|].
    + destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
      destruct (h_p e) as [o|] eqn:Ep; [destruct o|].
      all: apply dT_ret; intros d E; subst d; split; [| exact W2]; intros slot' n' gg' E'.
      all: try discriminate E'.
      all: inversion E'; subst; split; [exact Hn| apply Hok; first [exact Ep| reflexivity]].
    + apply dT_ret. intros d E; subst d. split; [intros slot' n' gg' E'; discriminate E'| exact W2].
  - intros h. apply dT_at. intros d2 [Vh W2]. exact (Hg h d2 Vh W2).
Qed.

 
 
 
 
Lemma offset_lift_run : forall garb (g : GzStateS.gzst) own,
  GzRunNoWf.gz_runL_nowf 0 0 garb
    (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
    own (fun _ _ => True).
Proof.
  intros garb g own.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0 garb _ own (fun _ _ => True));
    [lia | lia | intros a k H; exact I |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0 garb (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1)
           (fun o _ => ZIface.sret (GzqS.gzoffset_m g o)) own (fun _ _ => True)); [lia | |].
  - intros gh. exact (GzRunNoWf.gz_runL_sys_step_nowf garb _ own (fun _ _ => True) (fun _ => I) gh).
  - intros a kept _. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact I].
Qed.

Definition ad_step_53_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma ad_step_53 : ad_step_53_stmt.
Proof.
  unfold ad_step_53_stmt. apply DinvGzqS.dT_keeps. apply dT_at. intros d0 (D & R & Hp).
  pose proof (WK_start d0 D (DPRE_okg d0 Hp) R) as W0.
  unfold ArmsGzqS.op_gz_offset.
  apply (gzq_handle_WK _ 0 d0 d0 _ W0).
  intros h d2 _ W2. destruct h as [[[slot n] g]|].
  - pose proof (WK_sys 0 d0 d2 W2 (DPRE_sys d0 Hp)) as SW. destruct W2 as (W2 & _).
    destruct (GzqS.gz_valid g).
    + eapply (zliftSW 0 ZHooksD.G0 _ _ 0 d0 d2 _ W2 SW ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
               (gzlogD_of_runL_nowf 0 0 ZHooksD.G0 _ [] _ ltac:(lia) (offset_lift_run ZHooksD.G0 g []))).
      intros r d3 W3. unfold DslZlibDS.znote. eapply (noteW _ _ (0 + 0) d0 d3 _ W3); [unfold ARM_TICKS_MAX; lia|].
      intros d4 W4. exact (retW _ _ d0 d4 W4).
    + eapply (dT_bind _ _ _ (fun _ d3 => W 0 d0 d3)).
      * apply dT_ret. intros d E; subst d; exact W2.
      * intros r. apply dT_at. intros d3 W3. unfold DslZlibDS.znote.
        eapply (noteW _ _ 0 d0 d3 _ W3); [unfold ARM_TICKS_MAX; lia|].
        intros d4 W4. exact (retW _ _ d0 d4 W4).
  - exact (retW _ _ d0 d2 (proj1 W2)).
Qed.

 
 
 
Definition ad_step_56_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma ad_step_56 : ad_step_56_stmt.
Proof.
  unfold ad_step_56_stmt. apply DinvGzqS.dT_keeps. apply dT_at. intros d0 (D & R & Hp).
  pose proof (WK_start d0 D (DPRE_okg d0 Hp) R) as W0.
  unfold ArmsGzqS.op_gz_clearerr.
  apply (gzq_handle_WK _ 0 d0 d0 _ W0).
  intros h d2 Vh W2. destruct h as [[[slot n] g]|].
  - destruct (Vh slot n g eq_refl) as (Hn & Hok).
    assert (HA : GzStateS.gz_err g = GzStateS.Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg)
      by (destruct Hok as (_ & _ & _ & X); exact X).
    pose proof (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) HA (Permutation_refl _)) as RUN.
    pose proof (gzlogD_of_runL_nowf 0 0 ZHooksD.G0 _ _ _ ltac:(lia) RUN) as LOG.
    pose proof (WK_sys 0 d0 d2 W2 (DPRE_sys d0 Hp)) as SW.
    destruct W2 as (W2 & _).
    eapply (zliftSW 0 ZHooksD.G0 _ _ 0 d0 d2 _ W2 SW ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia) LOG).
    intros g1 d3 W3. pose proof (TJ_of_W _ _ _ W3) as T3.
    eapply (hstoreT slot K_GZ (ZO_gz g1) n _ (0 + 0) d0 d3 _ T3).
    { unfold K_GZ. lia. }
    { exact Hn. }
    { intros bs [E|E]; discriminate E. }
    intros d4 T4. unfold DslZlibDS.znote.
    eapply (noteT _ _ (0 + 0) d0 d4 _ T4); [unfold ARM_TICKS_MAX; lia|].
    intros d5 T5. exact (retT _ _ d0 d5 T5).
  - exact (retW _ _ d0 d2 (proj1 W2)).
Qed.
