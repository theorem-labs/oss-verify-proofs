(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD EaKeepD EaBndD GzEaAllD GzRunsKeepD GzRunsKeepRd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Ltac kruns_gz :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.keeps_runs _ ?s
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS ?sc ?k) =>
      lazymatch k with
      | 35%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op35 sc s)
      | 36%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op36 sc s)
      | 37%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op37 sc s)
      | 38%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op38 sc s)
      | 39%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op39 sc s)
      | 40%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op40 sc s)
      | 41%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op41 sc s)
      | 42%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op42 sc s)
      | 43%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepRd.KRUNS_op43 sc s)
      | 44%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op44 sc s)
      | 45%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op45 sc s)
      | 46%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op46 sc s)
      | 47%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op47 sc s)
      | 48%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op48 sc s)
      | 49%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op49 sc s)
      | 50%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op50 sc s)
      | 51%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op51 sc s)
      | 52%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op52 sc s)
      | 53%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op53 sc s)
      | 54%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op54 sc s)
      | 55%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op55 sc s)
      | 56%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op56 sc s)
      | 57%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op57 sc s)
      | 58%N => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_op58 sc s)
      end
  end.

 
Theorem KRUNS_k : forall sc k s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.keeps_runs k s
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k s. destruct (N.le_gt_cases k 34) as [Hl|Hg];
    [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_lo sc k s Hl)|].
  destruct (N.le_gt_cases k 58) as [Hm|Hb]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_hi; lia].
  assert (E : (k = 35 \/ k = 36 \/ k = 37 \/ k = 38 \/ k = 39 \/ k = 40 \/ k = 41 \/ k = 42 \/ k = 43 \/ k = 44 \/ k = 45
    \/ k = 46 \/ k = 47 \/ k = 48 \/ k = 49 \/ k = 50 \/ k = 51 \/ k = 52 \/ k = 53 \/ k = 54 \/ k = 55 \/ k = 56 \/ k = 57
    \/ k = 58)%N) by lia.
  repeat destruct E as [E|E]; subst k; kruns_gz.
Qed.

 
Theorem KRUNS_27 : forall s : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT
  (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d)
  (@op_mutateS PState bptr raw_malloc ps_so set_so_ps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG)
  (fun _ d' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d').
Proof. intros s. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.KRUNS_27R s). Qed.

 
Lemma bndg_of_RUN : forall s h, 0 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN s h ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.bndg h.
Proof.
  intros s h Hs H i g Hp _.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_bnd s g Hs (H i g Hp)).
Qed.

 
Theorem armPS_eru : forall sc k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.armPSD sc k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc k.
Proof.
  intros sc k HD d X H1 H2 H3 H4 H5 [Hs1 [Hs2 Hru]] Hdi HL Har.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d) HL) as (HL0 & HE0 & _).
  pose proof (HD d X H1 H2 H3 H4 H5 Hdi HL0 Har) as M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag (d_h (snd (fst p)))) M
                (fun s => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaAllD.KEA_k sc k d s HE0)) as M2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN (d_steps d) (d_h (snd (fst p)))) M2
                (fun s => KRUNS_k sc k (d_steps d) d s
                            (conj (conj Hs1 Hs2) (conj Hru (conj Hdi (conj HL0 (conj Har (fun Hk => proj1 (H4 Hk))))))))) as M3.
  intros s mo HP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.MSafeP.etwfP_mono; [exact (M3 s mo HP)|].
  intros [[rc d'] s'] mo' [[[HG [Hdi' [HL' [Hf Hrc]]]] He] Hr]. cbn in *.
  refine (conj HG (conj Hdi' (conj _ (conj Hf (conj Hrc Hr))))).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d')).
  refine (conj HL' (conj He (bndg_of_RUN (d_steps d) (d_h d') _ Hr))). lia.
Qed.

 
Theorem armLS_eru : forall sc k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.armLSD sc k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc k.
Proof.
  intros sc k HD d X H1 H2 H3 H4 H5 [Hs1 [Hs2 Hru]] Hdi HL Har Hc.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d) HL) as (HL0 & HE0 & _).
  pose proof (HD d X H1 H2 H3 H4 H5 Hdi HL0 Har Hc) as M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall _ _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag (d_h (snd (fst p)))) M
                (fun s => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaAllD.KEA_k sc k d s HE0)) as M2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall _ _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN (d_steps d) (d_h (snd (fst p)))) M2
                (fun s => KRUNS_k sc k (d_steps d) d s
                            (conj (conj Hs1 Hs2) (conj Hru (conj Hdi (conj HL0 (conj Har (fun Hk => proj1 (H4 Hk))))))))) as M3.
  intros s mo HP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.LB_Logic.etwl_mono; [exact (M3 s mo HP)|].
  intros [[rc d'] s'] mo' [[[HG [Hdi' [HL' [Hf Hrc]]]] He] Hr]. cbn in *.
  refine (conj HG (conj Hdi' (conj _ (conj Hf (conj Hrc Hr))))).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d')).
  refine (conj HL' (conj He (bndg_of_RUN (d_steps d) (d_h d') _ Hr))). lia.
Qed.

 
Definition armPSDB (sc : Z) (k : N) : Prop :=
  forall (d : DS) (X : list bptr),
    (k < 59)%N -> k <> 27%N -> ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
    ((28 <= k)%N -> SysState.sys_wf (zt_sys (d_t d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
    ((k = 58)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d)) ->
    dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.bndg (d_h d) -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d'
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d' /\ arm_frame d d' /\ 0 <= rc <= 2).

 
Definition armLSDB (sc : Z) (k : N) : Prop :=
  forall (d : DS) (X : list (bptr * Z)),
    (k < 59)%N -> k <> 27%N -> ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
    ((28 <= k)%N -> SysState.sys_wf (zt_sys (d_t d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
    ((k = 58)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d)) ->
    dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.bndg (d_h d) -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d'
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d' /\ arm_frame d d' /\ 0 <= rc <= 2).

 
Theorem armPS_eruB : forall sc k, armPSDB sc k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc k.
Proof.
  intros sc k HD d X H1 H2 H3 H4 H5 [Hs1 [Hs2 Hru]] Hdi HL Har.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d) HL) as (HL0 & HE0 & HB0).
  pose proof (HD d X H1 H2 H3 H4 H5 Hdi HL0 HB0 Har) as M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag (d_h (snd (fst p)))) M
                (fun s => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaAllD.KEA_k sc k d s HE0)) as M2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN (d_steps d) (d_h (snd (fst p)))) M2
                (fun s => KRUNS_k sc k (d_steps d) d s
                            (conj (conj Hs1 Hs2) (conj Hru (conj Hdi (conj HL0 (conj Har (fun Hk => proj1 (H4 Hk))))))))) as M3.
  intros s mo HP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.MSafeP.etwfP_mono; [exact (M3 s mo HP)|].
  intros [[rc d'] s'] mo' [[[HG [Hdi' [HL' [Hf Hrc]]]] He] Hr]. cbn in *.
  refine (conj HG (conj Hdi' (conj _ (conj Hf (conj Hrc Hr))))).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d')).
  refine (conj HL' (conj He (bndg_of_RUN (d_steps d) (d_h d') _ Hr))). lia.
Qed.

 
Theorem armLS_eruB : forall sc k, armLSDB sc k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc k.
Proof.
  intros sc k HD d X H1 H2 H3 H4 H5 [Hs1 [Hs2 Hru]] Hdi HL Har Hc.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d) HL) as (HL0 & HE0 & HB0).
  pose proof (HD d X H1 H2 H3 H4 H5 Hdi HL0 HB0 Har Hc) as M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall _ _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag (d_h (snd (fst p)))) M
                (fun s => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaAllD.KEA_k sc k d s HE0)) as M2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall _ _ _ _
                (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN (d_steps d) (d_h (snd (fst p)))) M2
                (fun s => KRUNS_k sc k (d_steps d) d s
                            (conj (conj Hs1 Hs2) (conj Hru (conj Hdi (conj HL0 (conj Har (fun Hk => proj1 (H4 Hk))))))))) as M3.
  intros s mo HP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.LB_Logic.etwl_mono; [exact (M3 s mo HP)|].
  intros [[rc d'] s'] mo' [[[HG [Hdi' [HL' [Hf Hrc]]]] He] Hr]. cbn in *.
  refine (conj HG (conj Hdi' (conj _ (conj Hf (conj Hrc Hr))))).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaBndD.libinvD_DEB d')).
  refine (conj HL' (conj He (bndg_of_RUN (d_steps d) (d_h d') _ Hr))). lia.
Qed.
