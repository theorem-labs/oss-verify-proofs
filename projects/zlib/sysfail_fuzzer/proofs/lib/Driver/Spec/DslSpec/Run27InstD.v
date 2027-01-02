(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBoundS ZHooksS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec ZArmsD ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
Section RunLogic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Definition gzr_rel (d0 d : DS) : Prop :=
    forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> exists j, h_p (nthN j (d_h d0) h_empty) = Some (ZO_gz g).

  Lemma gzr_rel_refl : forall d, gzr_rel d d.
  Proof. intros d i g E. exists i. exact E. Qed.
  Lemma gzr_rel_trans : forall d1 d2 d3, gzr_rel d1 d2 -> gzr_rel d2 d3 -> gzr_rel d1 d3.
  Proof. intros d1 d2 d3 A B i g E. destruct (B i g E) as [j Ej]. exact (A j g Ej). Qed.
   
  Lemma gzr_rel_set_nongz : forall d0 d i e, gzr_rel d0 d -> (forall g, h_p e <> Some (ZO_gz g)) ->
    gzr_rel d0 (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d0 d i e H Ne j g Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exfalso; exact (Ne g Hs)|].
    exact (H j g Hs).
  Qed.

  Definition KGZR {A} (m : MD A) : Prop := forall d0, dT (gzr_rel d0) m (fun _ => gzr_rel d0).

  Lemma KH_KGZR : forall {A} (m : MD A), KH m -> KGZR m.
  Proof.
    intros A m H d0. apply dT_at. intros d1 R1. eapply dT_conseq; [exact (H (d_h d1))| intros d ->; reflexivity|].
    intros a d E i g Hs. rewrite E in Hs. exact (R1 i g Hs).
  Qed.
  Lemma KGZR_bind : forall {A B} (m : MD A) (f : A -> MD B), KGZR m -> (forall a, KGZR (f a)) -> KGZR (bindD m f).
  Proof. intros A B m f Hm Hf d0. eapply dT_bind; [exact (Hm d0)| intros a; exact (Hf a d0)]. Qed.
  Lemma KGZR_if : forall {A} (b : bool) (m1 m2 : MD A), KGZR m1 -> KGZR m2 -> KGZR (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma KGZR_modify_set : forall i (e : DS -> handle zobj), (forall d g, h_p (e d) <> Some (ZO_gz g)) ->
    KGZR (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros i e Ne d0. apply dT_modify. intros d R. exact (gzr_rel_set_nongz d0 d i (e d) R (Ne d)). Qed.
End RunLogic.

Section RunPrims.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variable L : dsl_limits.
  #[local] Abbreviation KILL := (z_killS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def dmalloc dfree)
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf dmalloc dfree)
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz dmalloc dfree)).

  Lemma KGZR_hclear : forall slot, KGZR (dsl_hclear (St:=St) KILL slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KGZR_bind; [apply KH_KGZR, KH_handle_at| intros e].
    apply KGZR_if; [apply KH_KGZR, KH_ret|].
    apply KGZR_bind; [apply (KGZR_modify_set slot (fun _ => h_empty)); intros _ g; cbn; discriminate| intros _].
    apply KH_KGZR, KH_kill.
  Qed.
  Lemma KGZR_hput : forall kind p n, (forall g, p <> Some (ZO_gz g)) -> KGZR (dsl_hput (St:=St) L KILL kind p n).
  Proof.
    intros kind p n Np. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KGZR_bind; [apply KH_KGZR, KH_choice| intros slot].
    apply KGZR_bind; [apply KGZR_hclear| intros _].
    apply KGZR_bind; [apply (KGZR_modify_set slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); intros _ g; cbn; exact (Np g)| intros _].
    apply KH_KGZR, KH_ret.
  Qed.
End RunPrims.

 
Ltac kgzr_step :=
  lazymatch goal with
  | |- KGZR (bindD _ _) => apply KGZR_bind; [| intros]
  | |- KGZR (if _ then _ else _) => apply KGZR_if
  | |- KGZR (match ?x with _ => _ end) => destruct x
  | |- KGZR (DslPrimD.ret _) => apply KH_KGZR, KH_ret
  | |- KGZR (retD _) => apply KH_KGZR, KH_ret
  | |- KGZR (unrD) => apply KH_KGZR, KH_unr
  | |- KGZR (dsl_hput _ _ _ _ _) =>
      apply KGZR_hput; intros ? E; first [discriminate E | unfold obj_of_kind in E; destruct (_ =? K_ZBUF); discriminate E]
  | |- KGZR (dsl_hclear _ _) => apply KGZR_hclear
  | |- KGZR (dsl_u8) => apply KH_KGZR, KH_u8
  | |- KGZR (dsl_u16) => apply KH_KGZR, KH_u16
  | |- KGZR (dsl_u32) => apply KH_KGZR, KH_u32
  | |- KGZR (dsl_flag) => apply KH_KGZR, KH_flag
  | |- KGZR (dsl_choice _) => apply KH_KGZR, KH_choice
  | |- KGZR (dsl_bounded _ _) => apply KH_KGZR, KH_bounded
  | |- KGZR (dsl_take _ _) => apply KH_KGZR, KH_take
  | |- KGZR (dsl_fill _) => apply KH_KGZR, KH_fill
  | |- KGZR (DslPrimD.dsl_zalloc _ _ _) => apply KH_KGZR, KH_zalloc
  | |- KGZR (DslPrimD.dsl_dup _ _ _ _) => apply KH_KGZR, KH_dup
  | |- KGZR (DslPrimD.dsl_cstr _ _ _) => apply KH_KGZR, KH_cstr
  | |- KGZR (dsl_note _ _ _ _) => apply KH_KGZR, KH_note
  | |- KGZR (dsl_report _ _ _ _ _ _) => apply KH_KGZR, KH_report
  | |- KGZR (tget) => apply KH_KGZR, KH_tget
  | |- KGZR (tput _) => apply KH_KGZR, KH_tput
  | |- KGZR (dsl_hget _ _) => apply KH_KGZR, KH_hget
  | |- KGZR (handle_at _) => apply KH_KGZR, KH_handle_at
  | |- KGZR (getD) => apply KH_KGZR, KH_get
  | |- KGZR (znote _ _ _) => unfold znote
  | |- KGZR (zreport _ _ _ _ _) => unfold zreport
  | |- KGZR (let _ := _ in _) => cbv zeta
  end.

 
 
 
#[local] Abbreviation DSP := (dstate bptr zt zobj).

 
Lemma KGZR_mutate :
  KGZR (@op_mutateS PState bptr raw_malloc ps_so set_so_ps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG).
Proof.
  unfold op_mutateS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP.
  repeat kgzr_step.
Qed.

 
Lemma runs_gzr_rel : forall s (d0 d : DSP), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d0 -> gzr_rel d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d.
Proof. intros s d0 d H R slot g Hg. destruct (R slot g Hg) as [j Hj]. exact (H j g Hj). Qed.

 
Lemma runs_step : forall s (d : DSP), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d.
Proof.
  intros s d H slot g Hg. destruct (H slot g Hg) as [Lo B]. split; [exact Lo|].
  assert (HS : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP; apply Z.pow_nonneg; lia).
  nia.
Qed.

 
Theorem KRUN27_at : forall s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d)
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG)
    (fun _ d' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d').
Proof.
  intros s. apply dT_at. intros d0 H0.
  eapply dT_conseq; [exact (KGZR_mutate d0)| intros d ->; apply gzr_rel_refl|].
  intros a d R. cbv beta in R. apply runs_step. exact (runs_gzr_rel (s - 1) d0 d H0 R).
Qed.
