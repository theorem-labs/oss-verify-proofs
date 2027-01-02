(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzWriteRun GzCloseM GzWriteRunPf GzCloseRunS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma def_end_free_gzc : forall g extra, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_direct g = 0 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
    (fun _ kept => Permutation kept extra).
Proof.
  intros g extra (WK & WX) SZ D0.
  pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN SZ) as (_ & _ & _ & _ & ZD).
  destruct (ZD D0) as (b & os & z & ds & q & _ & _ & _ & ES & _).
  pose proof WX as (_ & XB & _). pose proof (XB z ds ES) as CK.
  rewrite ES. unfold GzCloseM.gzc_strm_end. cbn [gz_strm_blks].
  eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra);
    [lia | apply GzWriteRunPf.def_end_framed; first [exact CK | exact (proj1 CK)] |].    
  intros _ kept P. apply GzRunFacts.gz_runL_ret; [lia | lia | exact P].
Qed.

 
Lemma def_end_free : GzCloseRunS.def_end_free_stmt.
Proof. exact def_end_free_gzc. Qed.

 


Lemma car_check : forall st, InflateCarDef.CAR st -> Inflate.inflateStateCheck st = false.
Proof.
  intros st (CU & _). destruct CU as (CR & _). destruct CR as (SR & _). destruct SR as (MR & _).
  unfold Inflate.inflateStateCheck.
  lazymatch type of MR with _ <= ?x <= _ =>
    replace (InflateState.is_mode st) with x by (destruct st; reflexivity) end.
  apply orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.



Lemma inf_end_framed : forall garb z (st : InflateState.inflate_state) extra, Inflate.inflateStateCheck st = false ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => Inflate.inflateEnd_m (ZHooksS.gh_z hk) st (mkZCall [] 0 z))
    (gz_inf_blks st ++ extra) (fun _ kept => Permutation kept extra).
Proof.
  intros garb z st extra ISC. unfold Inflate.inflateEnd_m. rewrite ISC. cbv beta iota.
  apply (GzRunFacts.gz_runL_perm 0 0 garb _
           (gz_oblk (InflateState.is_window_blk st) ++ [InflateState.is_self_blk st] ++ extra)).
  - unfold gz_inf_blks. cbn [app].
    first [apply Permutation_middle | apply Permutation_sym; apply Permutation_middle].
  - intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
  - eapply GzWriteRunPf.gz_runL_bind00 with (R1 := fun _ kept => kept = [InflateState.is_self_blk st] ++ extra).
    + destruct (InflateState.is_window_blk st) as [w|]; cbn [gz_oblk app].
      * apply GzRunFacts.gz_runL_zfree; [left; reflexivity|]. cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
      * apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity].
    + intros ? kept E. cbv beta in E. subst kept.
      eapply GzWriteRunPf.gz_runL_bind00 with (R1 := fun _ kept => kept = extra).
      * apply GzRunFacts.gz_runL_zfree; [left; reflexivity|]. cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
      * intros ? kept E. cbv beta in E. subst kept. apply GzRunFacts.gz_runL_ret; [lia | lia | apply Permutation_refl].
Qed.



Lemma inf_end_free_gzc : forall g extra, GzReadM.gz_rhinv g -> gz_size g <> 0 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
    (fun _ kept => Permutation kept extra).
Proof.
  intros g extra RH SZ.
  destruct (GzReadM.gz_rhinv_bufs g RH SZ) as (_ & _ & (z & st & ES)).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CR & _).
  destruct (CR z st ES) as (CA & _).
  pose proof (car_check st CA) as CK.
  rewrite ES. unfold GzCloseM.gzc_strm_end. cbn [gz_strm_blks].
  eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra);
    [lia | apply inf_end_framed; exact CK |].
  intros _ kept P. apply GzRunFacts.gz_runL_ret; [lia | lia | exact P].
Qed.

 
Lemma inf_end_free : GzCloseRunS.inf_end_free_stmt.
Proof. exact inf_end_free_gzc. Qed.

 
Lemma gzclose_run_3 : GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_comp_run_bufs_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
  forall g, GzCloseRunS.gzclose_ok g ->
    GzRunS.gz_runS GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun _ kept => kept = []).
Proof. intros A B C. exact (GzCloseRunP.gzclose_run_proof A B C inf_end_free def_end_free). Qed.
