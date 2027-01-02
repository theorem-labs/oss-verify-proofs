(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk GzBoundS GzBoundS_proof GzGrowS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzGrowW_proof GzqS GzqM GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzGrowArmsW_proof GzGrowArmsPf_proof
     ArmsGzqS ArmsGz4951S GzCloseArmS GzPutArmsS GzWriteArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintfRunPf GzSeekM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD BudKeepD EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KHT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaOpsD.KH.
#[local] Abbreviation KH0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH.
#[local] Abbreviation KHQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KHQ.
#[local] Abbreviation KILLP := (z_killS (zkillD_def (St:=PState) raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)
                                 (zkillD_gz raw_malloc raw_free)).
#[local] Abbreviation runU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU.

 
Definition RUN (s : Z) (h : list (handle zobj)) : Prop :=
  forall slot g, h_p (nthN slot h h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU s g.

 
Definition PRE_ru (k : N) (d : DS) : Prop :=
  dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d /\ arm_room d
  /\ ((28 <= k)%N -> SysState.sys_wf (zt_sys (d_t d))).

 
Definition keeps_runs {A} (k : N) (s : Z) (m : DslMonad.MD PState bptr zt zobj A) : Prop :=
  dT (fun d => 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX /\ RUN (s - 1) (d_h d) /\ PRE_ru k d) m
     (fun _ d' => RUN s (d_h d')).

 
Lemma RUN_mono : forall s s' h, s <= s' -> RUN s h -> RUN s' h.
Proof. intros s s' h Hs H slot g E. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_mono s s' g Hs (H slot g E)). Qed.

Lemma RUN_set : forall s h i e, RUN s h -> (forall g, h_p e = Some (ZO_gz g) -> runU s g) -> RUN s (set_nthN i h e).
Proof.
  intros s h i e H He j g Hs.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases h i j e h_empty) as [E|E];
    rewrite E in Hs; [exact (He g Hs)| exact (H j g Hs)].
Qed.

Lemma RUN_set_nongz : forall s h i e, RUN s h -> (forall g, h_p e <> Some (ZO_gz g)) -> RUN s (set_nthN i h e).
Proof. intros s h i e H Ne. apply RUN_set; [exact H|]. intros g E. exfalso. exact (Ne g E). Qed.

 
Lemma ru_forget_first_nth : forall kind same (h : list (handle zobj)) i,
  nthN i (forget_first kind same h) h_empty = nthN i h h_empty \/ nthN i (forget_first kind same h) h_empty = h_empty.
Proof.
  intros kind same h. induction h as [|e r IH]; intros i; cbn [forget_first]; [left; reflexivity|].
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbn [nthN].
  - destruct (i =? 0)%N; [right; reflexivity| left; reflexivity].
  - destruct (i =? 0)%N; [left; reflexivity| apply IH].
Qed.

Lemma RUN_forget_fd : forall s h fd, RUN s h -> RUN s (forget_fd fd h).
Proof.
  intros s h fd H i g E. unfold forget_fd in E.
  destruct (ru_forget_first_nth K_FD (same_fd fd) h i) as [R|R]; rewrite R in E; [exact (H i g E)| discriminate E].
Qed.

 
Lemma RU_fresh : forall s g, 0 <= s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_lowU g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP ->
  runU s g.
Proof.
  intros s g Hs Hl Hm. split; [exact Hl|].
  assert (Hp : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP. apply Z.pow_nonneg. lia. }
  nia.
Qed.

 
Lemma KHT_of_KH0 : forall (Hh : list (handle zobj) -> Prop) {A} (m : MDP A), KH0 m -> KHT Hh m.
Proof.
  intros Hh A m H. apply dT_at. intros d0 H0.
  eapply dT_conseq; [exact (H (d_h d0))| intros d ->; reflexivity|].
  intros a d E. rewrite E. exact H0.
Qed.

Section KillSites.
  Variable Hh : list (handle zobj) -> Prop.
  Variable G : GzStateS.gzst -> Prop.
  Hypothesis Hh_set : forall h i e, Hh h -> (forall g, h_p e = Some (ZO_gz g) -> G g) -> Hh (set_nthN i h e).

   
  Lemma KHg_hclear : forall slot, KHT Hh (dsl_hclear (St:=PState) KILLP slot).
  Proof using Hh_set.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KH_bind; [apply KH_of_KHS, KHS_handle_at| intros e].
    apply KH_if; [apply KH_ret|].
    apply KH_bind; [| intros _; apply KHT_of_KH0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_kill].
    apply KH_modify. intros d H. destruct d. cbn. apply Hh_set; [exact H|]. intros g Hg. discriminate Hg.
  Qed.

   
  Lemma KHg_hput : forall (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> G g) ->
    KHT Hh (dsl_hput (St:=PState) L KILLP kind p n).
  Proof using Hh_set.
    intros L kind p n Hp. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KH_bind; [apply KH_of_KHS, KHS_choice| intros slot].
    apply KH_bind; [apply KHg_hclear| intros _].
    apply KH_bind; [| intros _; apply KH_ret].
    apply KH_modify. intros d H. destruct d. cbn. apply Hh_set; [exact H|]. cbn. exact Hp.
  Qed.

   
  Lemma KHg_hdrop : forall (L : dsl_limits) kind, KHT Hh (dsl_hdrop (St:=PState) L KILLP kind).
  Proof using Hh_set.
    intros L kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KH_bind; [apply KH_of_KHS, KHS_choice| intros start].
    apply KH_bind; [apply dT_get; intros d0 H0; exact H0| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KH_ret].
    apply KH_bind; [apply KHg_hclear| intros _]. apply KH_ret.
  Qed.
End KillSites.

 
Lemma KH_RUN_hclear : forall s slot, KHT (RUN s) (dsl_hclear (St:=PState) KILLP slot).
Proof. intros s. exact (KHg_hclear (RUN s) (runU s) (RUN_set s)). Qed.
Lemma KH_RUN_hput : forall s (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> runU s g) ->
  KHT (RUN s) (dsl_hput (St:=PState) L KILLP kind p n).
Proof. intros s. exact (KHg_hput (RUN s) (runU s) (RUN_set s)). Qed.
Lemma KH_RUN_hdrop : forall s (L : dsl_limits) kind, KHT (RUN s) (dsl_hdrop (St:=PState) L KILLP kind).
Proof. intros s. exact (KHg_hdrop (RUN s) (runU s) (RUN_set s)). Qed.

 
Ltac khr_op s k :=
  lazymatch k with
  | 0%N => exact (KH_op0 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 1%N => exact (KH_op1 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 2%N => exact (KH_op2 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 3%N => exact (KH_op3 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 4%N => exact (KH_op4 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 5%N => exact (KH_op5 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 6%N => exact (KH_op6 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 7%N => exact (KH_op7 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 8%N => exact (KH_op8 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 9%N => exact (KH_op9 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 10%N => exact (KH_op10 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 11%N => exact (KH_op11 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 12%N => exact (KH_op12 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 13%N => exact (KH_op13 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 14%N => exact (KH_op14 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 15%N => exact (KH_op15 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 16%N => exact (KH_op16 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 17%N => exact (KH_op17 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 18%N => exact (KH_op18 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 19%N => exact (KH_op19 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 20%N => exact (KH_op20 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 21%N => exact (KH_op21 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 22%N => exact (KH_op22 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 23%N => exact (KH_op23 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 24%N => exact (KH_op24 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 25%N => exact (KH_op25 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  | 26%N => exact (KH_op26 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s))
  end.

Lemma KHR_lo : forall s k, (k <= 26)%N -> KHT (RUN s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP k).
Proof.
  intros s k Hk.
  assert (Hn : (N.to_nat k <= 26)%nat) by lia.
  rewrite <- (N2Nat.id k). generalize dependent (N.to_nat k). clear k Hk. intros n Hn.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP.
  do 27 (destruct n as [|n];
    [ lazymatch goal with |- context [N.of_nat ?c] => let v := eval vm_compute in (N.of_nat c) in change (N.of_nat c) with v end;
      lazymatch goal with |- KHT _ (_ ?k) => khr_op s k end
    | ]).
  lia.
Qed.

 
Lemma KHR_sys : forall s sc k, (27 <= k <= 34)%N ->
  KHT (RUN s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros s sc k Hk.
  assert (E : k = 27%N \/ k = 28%N \/ k = 29%N \/ k = 30%N \/ k = 31%N \/ k = 32%N \/ k = 33%N \/ k = 34%N) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
  - exact (KH_ret (RUN s) DSL_SKIP).
  - exact (KH_op28 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op29 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op30 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op31 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op32 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op33 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
  - exact (KH_op34 raw_malloc raw_free ps_so set_so_ps (RUN s) (runU s) (RUN_set_nongz s) (RUN_forget_fd s) (KH_RUN_hclear s) (KH_RUN_hput s) (KH_RUN_hdrop s)).
Qed.

Lemma KHR_low : forall s sc k, (k <= 34)%N -> KHT (RUN s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros s sc k Hk.
  destruct (N.le_gt_cases k 26) as [Hl|Hg]; [| apply KHR_sys; lia].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP_lo by exact Hl.
  exact (KHR_lo s k Hl).
Qed.

 
Lemma KHR_hi : forall s sc k, (59 <= k)%N -> KHT (RUN s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros s sc k Hb.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP.
  replace (k <=? 26)%N with false by (symmetry; apply N.leb_gt; lia).
  destruct k as [|q]; [lia|]. do 6 (try destruct q as [q|q|]);
    first [lia | exact (KH_ret (RUN s) DSL_SKIP)].
Qed.

 
Lemma KHR_27 : forall s, KHT (RUN s) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG).
Proof.
  intros s. pose proof (RUN_set_nongz s) as HS. pose proof (KH_RUN_hclear s) as HC. pose proof (KH_RUN_hput s) as HP.
  pose proof (KH_RUN_hdrop s) as HD.
  unfold op_mutateS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG, zkillD_defP, zkillD_infP, zkillD_gzP.
  kh_tac.
Qed.
Theorem KRUNS_27R : forall s, dT (fun d : DS => RUN (s - 1) (d_h d)) (@op_mutateS PState bptr raw_malloc ps_so set_so_ps
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG) (fun _ d' => RUN s (d_h d')).
Proof.
  intros s. eapply dT_conseq; [exact (KHR_27 (s - 1))| intros d H; exact H|].
  intros a d H. exact (RUN_mono (s - 1) s _ ltac:(lia) H).
Qed.

 
Lemma keeps_runs_of_KHT : forall {A} k s (m : MDP A), KHT (RUN (s - 1)) m -> keeps_runs k s m.
Proof.
  intros A k s m H. unfold keeps_runs.
  eapply dT_conseq; [exact H| intros d (_ & HR & _); exact HR|].
  intros a d HR. exact (RUN_mono (s - 1) s _ ltac:(lia) HR).
Qed.

Theorem KRUNS_lo : forall sc k s, (k <= 34)%N -> keeps_runs k s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof. intros sc k s Hk. apply keeps_runs_of_KHT. exact (KHR_low (s - 1) sc k Hk). Qed.

Theorem KRUNS_hi : forall sc k s, (59 <= k)%N -> keeps_runs k s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof. intros sc k s Hk. apply keeps_runs_of_KHT. exact (KHR_hi (s - 1) sc k Hk). Qed.

 
 
Definition OIT (h : list (handle zobj)) : Prop :=
  forall slot g, h_p (nthN slot h h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g).

Lemma OIT_of_libinvSD : forall d : DS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD d -> OIT (d_h d).
Proof.
  intros d HL slot g Hp.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSD.libinvSD,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD in HL.
  destruct HL as (_ & O & _ & _).
  assert (Hi : (N.to_nat slot < length (d_h d))%nat).
  { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hi|Hi]; [exact Hi|].
    rewrite nthN_nth, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nth_oob (d_h d) (N.to_nat slot) h_empty Hi) in Hp.
    discriminate Hp. }
  rewrite nthN_nth in Hp.
  apply (proj1 (Forall_forall _ _) O (nth (N.to_nat slot) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity].
Qed.

 
Definition QRU (s : Z) (h : list (handle zobj)) (S : SysState.sysS) : Prop := RUN (s - 1) h /\ OIT h /\ SysState.sys_wf S.

 
Lemma keeps_runs_gz : forall {A} k s (m : MDP A), (28 <= k)%N ->
  (1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
     dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) m (fun _ d => RUN s (d_h d))) -> keeps_runs k s m.
Proof.
  intros A k s m Hk H. unfold keeps_runs. intros d st (Hs & HR & _ & HL & _ & HW).
  exact (H Hs d st (conj HR (conj (OIT_of_libinvSD d HL) (HW Hk)))).
Qed.

 
Lemma dT_pre_constR : forall {A} (m : MDP A) (P : DS -> Prop) (C : Prop) Q, (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
Proof. intros A m P C Q H d s [HP HC]. exact (H HC d s HP). Qed.

 
Lemma KQ_of_KHS : forall s {A} (m : MDP A), KHS m -> KHQ (QRU s) m.
Proof. intros s A m H. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KHQ_of_KHS (QRU s) m H). Qed.

 
Lemma RU_hget : forall s (L : dsl_limits) kind,
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) L kind)
     (fun w d => QRU s (d_h d) (zt_sys (d_t d)) /\
        forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
          runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s L kind. unfold dsl_hget.
  eapply dT_bind with (R := fun _ (d : DS) => QRU s (d_h d) (zt_sys (d_t d))); [apply KQ_of_KHS, KHS_choice| intros start].
  apply dT_pure. intros d H.
  destruct (hscan _ _ _ _ _ _) as [slot|]; cbn [fst snd]; split; try exact H.
  - intros slot' e g E He. injection E as <- <-. destruct H as (HR & HO & _). exact (conj (HR slot g He) (HO slot g He)).
  - intros slot' e g E. discriminate E.
Qed.

 
Lemma RU_lift_grow : forall {A} s b g (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (out : A -> GzStateS.gzst),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.grow b g (out a)) ->
  b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP -> 1 <= s -> runU (s - 1) g ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (ZHooksS.zliftS (St:=PState) (ptr:=bptr) raw_malloc raw_free ZHooksD.G0 m)
     (fun a d => RUN (s - 1) (d_h d) /\ runU s (out a)).
Proof.
  intros A s b g m out Hm Hb Hs Hg. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
  apply dT_at. intros d0 E0.
  eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
  intros d. apply dT_at. intros d1 [-> ->].
  destruct (m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
  destruct E0 as (HR & _ & HW).
  pose proof (Hm (ZHooksS.gs0 d0) a gh' HW Erun) as Ga.
  assert (Ea : runU s (out a)).
  { destruct Hg as [Hl Hsum]. destruct (Ga Hl) as [Hl' Hs'].
    replace s with ((s - 1) + 1) by lia.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_step (s - 1) g (out a)); [lia| exact (conj Hl Hsum)| exact Hl'| lia]. }
  eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
  - eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_replay raw_malloc raw_free _ (d_h d0))
                      | intros d ->; reflexivity| auto].
  - intros _. eapply dT_bind with (R := fun _ (d' : DS) => RUN (s - 1) (d_h d')).
    + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact HR.
    + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Ea].
Qed.

 
Lemma RUN_sd_h_set : forall s (d : DS) slot e, RUN s (set_nthN slot (d_h d) e) -> RUN s (d_h (sd_h d (set_nthN slot (d_h d) e))).
Proof. intros s d slot e H. destruct d. exact H. Qed.

 
Lemma RU_hstore : forall s slot kind g n, runU s g ->
  dT (fun d : DS => RUN (s - 1) (d_h d)) (ZArmsGen.hstore (St:=PState) (ptr:=bptr) slot kind (ZO_gz g) n) (fun _ d => RUN s (d_h d)).
Proof.
  intros s slot kind g n Hg. unfold ZArmsGen.hstore, DslPrimD.modify. apply dT_modify. intros d H.
  apply RUN_sd_h_set. apply RUN_set; [exact (RUN_mono (s - 1) s _ ltac:(lia) H)|].
  intros g' E. cbn in E. injection E as <-. exact Hg.
Qed.

 
Lemma RU_set_gz : forall s slot kind g n, runU s g ->
  dT (fun d : DS => RUN (s - 1) (d_h d))
     (modifyD (St:=PState) (fun d : DS => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some (ZO_gz g); h_n := n |})))
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s slot kind g n Hg. apply dT_modify. intros d H.
  apply RUN_sd_h_set. apply RUN_set; [exact (RUN_mono (s - 1) s _ ltac:(lia) H)|].
  intros g' E. cbn in E. injection E as <-. exact Hg.
Qed.

 
Lemma RU_of_KHT : forall s {A} (m : MDP A), KHT (RUN (s - 1)) m ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) m (fun _ d => RUN s (d_h d)).
Proof.
  intros s A m H. eapply dT_conseq; [exact H| intros d (HR & _ & _); exact HR|].
  intros a d HR. exact (RUN_mono (s - 1) s _ ltac:(lia) HR).
Qed.
Lemma RU_tail : forall s {A} (m : MDP A), KHT (RUN s) m -> dT (fun d : DS => RUN s (d_h d)) m (fun _ d => RUN s (d_h d)).
Proof. intros s A m H. exact H. Qed.

 
Lemma RU_entry : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gz_entry g /\ (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0).
Proof.
  intros g H. split.
  - split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseOI.gzclose_ok_of_OI_D g H)|].
    intros M. destruct H as (_ & [(_ & _ & HW & HU & HB & _)|(MW & _)] & _); [exact (conj HW (conj HU HB))|].
    exfalso. rewrite M in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia.
  - intros M. destruct H as (_ & [(MR & _)|(_ & _ & Hh)] & _); [| exact Hh].
    exfalso. rewrite M in MR. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MR. lia.
Qed.

 
Lemma RU_bnd : forall s g, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX -> runU (s - 1) g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g.
Proof. intros s g Hs Hg. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg). Qed.

 
Lemma RU_step_small : forall b, 0 <= b <= 131072 -> b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. intros b Hb. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP. change (2 ^ 21) with 2097152. lia. Qed.

 
Lemma gzclearerr_grow : forall g gh r gh',
  GzqM.gzclearerr_hm (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (r, gh') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.grow 0 g r.
Proof.
  intros g gh r gh' E. unfold GzqM.gzclearerr_hm in E. revert E.
  destruct (GzqS.gz_valid g); intros E.
  - change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.grow (0 + 0) g r).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.grow_trans 0 0 g (GzqS.gz_clearerr_eof g) r).
    + unfold GzqS.gz_clearerr_eof. destruct (_ =? _);
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.grow_eq; first [reflexivity | destruct g; reflexivity].
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.err_grow _ _ _ _ _ _ _ _ E).
  - unfold ZIface.sret in E. cbv beta in E. injection E as <- _.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.grow_eq; reflexivity.
Qed.

 
Lemma RU_gzq_handle : forall s,
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.gzq_handle PState bptr)
     (fun h d => QRU s (d_h d) (zt_sys (d_t d)) /\
        forall slot n g, h = Some (slot, n, g) -> runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s. unfold ArmsGzqS.gzq_handle, DslPrimD.ret.
  eapply dT_bind; [apply RU_hget| intros w].
  apply dT_pre_constR. intros Fw.
  destruct w as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:He; [destruct o|];
      apply dT_ret; intros d Hd; (split; [exact Hd|]); intros slot' n' g' E; try discriminate E.
    injection E as <- <- <-. exact (Fw slot e _ eq_refl He).
  - apply dT_ret. intros d Hd. split; [exact Hd| intros slot' n' g' E; discriminate E].
Qed.

 
Ltac ru_hget :=
  eapply dT_bind; [apply RU_hget|
    let w := fresh "w" in intros w; apply dT_pre_constR; let Fw := fresh "Fw" in intros Fw].
Ltac ru_end := cbv beta iota; apply RU_of_KHT; kh_tac.
Ltac ru_tail := apply RU_tail; kh_tac.

 
 
Lemma KRG_46 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of, znote, DslPrimD.ret. ru_hget.
  eapply dT_bind; [apply KQ_of_KHS, KHS_u16| intros c]. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end].
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  eapply dT_bind; [apply (RU_lift_grow s 1 g _ snd); [| exact (RU_step_small 1 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.gzputc_grow g _ c gh a gh' Hen (RU_bnd s g Hs Hg) Hwh Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_49 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_flush, znote, DslPrimD.ret. ru_hget.
  eapply dT_bind; [apply KQ_of_KHS, KHS_choice| intros c]. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  eapply dT_bind; [apply (RU_lift_grow s 0 g _ snd); [| exact (RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.gzflush_grow g _ gh a gh' Hen (RU_bnd s g Hs Hg) Hwh Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_51 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_rewind, znote, DslPrimD.ret. ru_hget. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen _].
  eapply dT_bind; [apply (RU_lift_grow s 0 g _ snd); [| exact (RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS_proof.gzrewind_grow g gh a gh' Hen E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_52 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
Proof. intros s. unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.
Lemma KRG_54 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
Proof. intros s. unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.
Lemma KRG_57 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
Proof. intros s. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.

 
Lemma KRG_53 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros s. unfold ArmsGzqS.op_gz_offset, znote, DslPrimD.ret.
  apply KH_bind; [unfold ArmsGzqS.gzq_handle, DslPrimD.ret; kh_tac| intros h].
  destruct h as [[[slot n] g]|]; [| apply KH_ret].
  apply KH_bind; [| intros r; kh_tac].
  destruct (GzqS.gz_valid g); [apply KHT_of_KH0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_zliftS| apply KH_ret].
Qed.

 
Lemma KRG_55 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGzqS.op_gz_direct, znote, DslPrimD.ret.
  eapply dT_bind; [apply RU_gzq_handle| intros h]. apply dT_pre_constR. intros Fh.
  destruct h as [[[slot n] g]|]; [| ru_end].
  destruct (Fh slot n g eq_refl) as [Hg HO]. destruct (RU_entry _ HO) as [Hen _].
  eapply dT_bind; [apply (RU_lift_grow s OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.GZ_B2 g _ snd);
                     [| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsW_proof.gz_direct_arm_cap | lia | exact Hg]
                  | intros [r g1]].
  { intros gh a gh' Hw E.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS_proof.gzdirect_grow g gh a gh' Hen (RU_bnd s g Hs Hg) Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_56 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGzqS.op_gz_clearerr, znote, DslPrimD.ret.
  eapply dT_bind; [apply RU_gzq_handle| intros h]. apply dT_pre_constR. intros Fh.
  destruct h as [[[slot n] g]|]; [| ru_end].
  destruct (Fh slot n g eq_refl) as [Hg _].
  eapply dT_bind; [apply (RU_lift_grow s 0 g _ (fun g' => g')); [| exact (RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros g1].
  { intros gh a gh' Hw E. exact (gzclearerr_grow g gh a gh' E). }
  apply dT_pre_constR. intros E1. cbv beta in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_58 : forall s, KHT (RUN (s - 1)) (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros s. unfold GzCloseArmS.op_gz_close, znote, DslPrimD.ret.
  apply KH_bind; [apply KH_of_KHS, KHS_hget| intros w]. apply KH_bind; [apply KH_of_KHS, KHS_choice| intros v]. cbv zeta.
  destruct w as [[slot e]|]; [| apply KH_ret]. cbv beta iota.
  destruct (h_p e) as [o|]; [destruct o|]; try apply KH_ret. cbv beta iota.
  apply KH_bind; [| intros r].
  { unfold GzCloseArmS.gzc_call, DslPrimD.ret.
    repeat first [apply KHT_of_KH0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_zliftS | apply KH_ret | apply KH_if]. }
  apply KH_bind; [| intros _; kh_tac].
  apply KH_if; [| apply KH_ret].
  unfold DslZlibS.forget_slot, DslPrimD.modify. apply KH_modify. intros d H.
  apply RUN_sd_h_set. apply RUN_set_nongz; [exact H|]. intros g' Hg'. cbn in Hg'. discriminate Hg'.
Qed.

 
Theorem KRUNS_op46 : forall sc s, keeps_runs 46 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 46%N).
Proof. intros sc s. apply keeps_runs_gz; [lia| exact (KRG_46 s)]. Qed.
Theorem KRUNS_op49 : forall sc s, keeps_runs 49 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 49%N).
Proof. intros sc s. apply keeps_runs_gz; [lia| exact (KRG_49 s)]. Qed.
Theorem KRUNS_op51 : forall sc s, keeps_runs 51 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 51%N).
Proof. intros sc s. apply keeps_runs_gz; [lia| exact (KRG_51 s)]. Qed.
Theorem KRUNS_op52 : forall sc s, keeps_runs 52 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 52%N).
Proof. intros sc s. apply keeps_runs_of_KHT. exact (KRG_52 s). Qed.
Theorem KRUNS_op53 : forall sc s, keeps_runs 53 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 53%N).
Proof. intros sc s. apply keeps_runs_of_KHT. exact (KRG_53 s). Qed.
Theorem KRUNS_op54 : forall sc s, keeps_runs 54 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 54%N).
Proof. intros sc s. apply keeps_runs_of_KHT. exact (KRG_54 s). Qed.
Theorem KRUNS_op55 : forall sc s, keeps_runs 55 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 55%N).
Proof. intros sc s. apply keeps_runs_gz; [lia| exact (KRG_55 s)]. Qed.
Theorem KRUNS_op56 : forall sc s, keeps_runs 56 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 56%N).
Proof. intros sc s. apply keeps_runs_gz; [lia| exact (KRG_56 s)]. Qed.
Theorem KRUNS_op57 : forall sc s, keeps_runs 57 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 57%N).
Proof. intros sc s. apply keeps_runs_of_KHT. exact (KRG_57 s). Qed.
Theorem KRUNS_op58 : forall sc s, keeps_runs 58 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 58%N).
Proof. intros sc s. apply keeps_runs_of_KHT. exact (KRG_58 s). Qed.

 
 
Definition SBr (d : DS) : Prop := Forall hbytes_ok (d_h d) /\ bytes_ok (d_prog d).

Definition KTr {A} (m : MDP A) : Prop :=
  forall h t p, dT (fun d : DS => d_h d = h /\ d_t d = t /\ d_prog d = p) m (fun _ d => d_h d = h /\ d_t d = t /\ d_prog d = p).

Lemma KTr_ret : forall {A} (a : A), KTr (retD a).
Proof. intros A a h t p. apply dT_ret. auto. Qed.
Lemma KTr_bind : forall {A B} (m : MDP A) (f : A -> MDP B), KTr m -> (forall a, KTr (f a)) -> KTr (bindD m f).
Proof. intros A B m f Hm Hf h t p. eapply dT_bind; [exact (Hm h t p)| intros a; exact (Hf a h t p)]. Qed.
Lemma KTr_get : KTr getD.
Proof. intros h t p. apply dT_get. auto. Qed.
Lemma KTr_modify : forall f, (forall d : DS, d_h (f d) = d_h d /\ d_t (f d) = d_t d /\ d_prog (f d) = d_prog d) -> KTr (modifyD f).
Proof. intros f Hf h t p. apply dT_modify. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
Lemma KTr_pure : forall {A} (f : DS -> A * DS),
  (forall d, d_h (snd (f d)) = d_h d /\ d_t (snd (f d)) = d_t d /\ d_prog (snd (f d)) = d_prog d) -> KTr (pureD f).
Proof. intros A f Hf h t p. apply dT_pure. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
Lemma KTr_liftP : forall {A} (ma : Monad.M PState A), KTr (liftP ma).
Proof. intros A ma h t p. apply dT_liftP. auto. Qed.
Lemma KTr_unr : forall {A}, KTr (unrD (A:=A)).
Proof. intros A h t p. apply dT_unr. Qed.
Lemma KTr_if : forall {A} (b : bool) (m1 m2 : MDP A), KTr m1 -> KTr m2 -> KTr (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

Ltac ktr_side := intros; cbn beta iota zeta;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?x with _ => _ end] => destruct x
         end; repeat split; reflexivity.
Ltac ktr_step :=
  first [ apply KTr_ret | apply KTr_bind; [| intros] | apply KTr_get | apply KTr_liftP | apply KTr_unr | apply KTr_if
        | apply KTr_modify; ktr_side | apply KTr_pure; ktr_side
        | lazymatch goal with |- KTr (match ?x with _ => _ end) => destruct x end ].

Lemma KTr_u8 : KTr (dsl_u8 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)).
Proof. unfold dsl_u8. ktr_step. Qed.
Lemma KTr_u16 : KTr (dsl_u16 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)).
Proof. unfold dsl_u16, DslPrimD.ret. repeat first [apply KTr_u8 | ktr_step]. Qed.
Lemma KTr_u32 : KTr (dsl_u32 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)).
Proof. unfold dsl_u32, DslPrimD.ret. repeat first [apply KTr_u16 | ktr_step]. Qed.
Lemma KTr_choice : forall n, KTr (dsl_choice (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) n).
Proof. intros n. unfold dsl_choice, DslPrimD.ret. repeat first [apply KTr_u8 | ktr_step]. Qed.
Lemma KTr_flag : KTr (dsl_flag (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)).
Proof. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KTr_u8 | ktr_step]. Qed.
Lemma KTr_bounded : forall cap, KTr (dsl_bounded (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap).
Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. repeat first [apply KTr_u16 | ktr_step]. Qed.
Lemma KTr_take : forall cap, KTr (dsl_take (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap).
Proof. intros cap. unfold dsl_take. repeat first [apply KTr_bounded | ktr_step]. Qed.
Lemma KTr_zalloc : forall n, KTr (dsl_zalloc (T:=zt) (H:=zobj) raw_malloc Lz n).
Proof. intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat ktr_step. Qed.

 
Definition trir (J : DS -> Prop) : Prop :=
  forall d d', J d -> d_h d' = d_h d -> d_t d' = d_t d -> d_prog d' = d_prog d -> J d'.
Lemma dT_KTr : forall {A} (m : MDP A) (J : DS -> Prop), trir J -> KTr m -> dT J m (fun _ => J).
Proof.
  intros A m J TJ H. apply dT_at. intros d0 J0.
  eapply dT_conseq; [exact (H (d_h d0) (d_t d0) (d_prog d0))| intros d Ed; subst d; auto|].
  intros a d (E1 & E2 & E3). exact (TJ d0 d J0 E1 E2 E3).
Qed.

Lemma tall_andr : forall {R} (P Q : R -> Prop) (t : itree node (ITree.Exc.exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
Proof. induction t as [[|r]|n k IH]; cbn; intros HP HQ; auto. Qed.
Lemma tall_truer : forall {R} (t : itree node (ITree.Exc.exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.
Lemma dT_andr : forall {A} (m : MDP A) (P : DS -> Prop) (Q1 Q2 : A -> DS -> Prop),
  dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
Proof. intros A m P Q1 Q2 H1 H2 d s HP. apply tall_andr; [exact (H1 d s HP)| exact (H2 d s HP)]. Qed.

Lemma dT_bounded_valr : forall (P : DS -> Prop) cap,
  dT P (dsl_bounded (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap) (fun n _ => (n <= cap)%N).
Proof.
  intros P cap. unfold dsl_bounded, DslPrimD.ret. eapply (dT_bind _ _ _ (fun _ _ => True)); [intros d s _; apply tall_truer|].
  intros x. apply dT_ret. intros d _.
  match goal with |- (Z.to_N x mod (?c + 1) <= cap)%N =>
    pose proof (N.mod_upper_bound (Z.to_N x) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
Qed.

Lemma dT_fill_valr : forall (P : DS -> Prop) n,
  dT P (dsl_fill (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) n) (fun bs _ => bytes_ok bs /\ length bs = N.to_nat n).
Proof.
  intros P n. unfold dsl_fill. apply dT_pure. intros d _.
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) (@nil DslBytes.byte) (Forall_nil _)) as HB.
  pose proof (fill_bytes_len (N.to_nat n) (d_rng d) (@nil DslBytes.byte)) as HL.
  destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [fst snd length] in *. split; [exact HB| rewrite Nat.add_0_r in HL; exact HL].
Qed.

Lemma dT_take_valr : forall cap, dT (fun d : DS => bytes_ok (d_prog d)) (dsl_take (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap)
  (fun bs _ => bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap. unfold dsl_take.
  eapply (dT_bind _ _ _ (fun want d => bytes_ok (d_prog d) /\ (want <= cap)%N)).
  { apply dT_andr; [eapply dT_conseq; [apply (dT_KTr _ (fun d : DS => bytes_ok (d_prog d))); [| apply KTr_bounded]| auto| auto]|].
    - intros d d' H _ _ E. rewrite E. exact H.
    - apply dT_bounded_valr. }
  intros want. apply dT_pure. intros d [HP Hw]. cbn [fst snd].
  set (w := if d_fe d - d_pc d <? Z.of_N want then d_fe d - d_pc d else Z.of_N want).
  set (w' := if w <? 0 then 0 else w).
  assert (Hw' : 0 <= w' <= Z.of_N want)
    by (subst w' w; destruct (Z.ltb_spec (d_fe d - d_pc d) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - d_pc d) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
  clearbody w'. split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact HP|].
  unfold zslice. rewrite length_firstn. lia.
Qed.

Lemma dT_hget_er : forall (J : DS -> Prop) kind, trir J ->
  dT J (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
     (fun g d => J d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
Proof.
  intros J kind TJ. unfold dsl_hget. eapply dT_bind; [apply (dT_KTr _ J TJ (KTr_choice _))| intros start].
  apply dT_pure. intros d Jd. destruct (hscan _ _ _ _ _ _); cbn; auto.
Qed.

 
Lemma dT_stage_valr : forall cap kind (J : DS -> Prop), trir J ->
  dT (fun d => J d /\ SBr d) (@ZArmsD.stageD PState bptr cap kind)
     (fun bs d => (J d /\ SBr d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap kind J TJ.
  assert (TJS : trir (fun d => J d /\ SBr d)).
  { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)|]. unfold SBr. rewrite E1, E3. split; assumption. }
  unfold ZArmsD.stageD, DslPrimD.ret.
  eapply dT_bind; [apply (dT_KTr _ _ TJS (KTr_choice _))| intros pick].
  eapply (dT_bind _ _ _ (fun r d => (J d /\ SBr d)
                                      /\ (forall bs, r = Some bs -> bytes_ok bs /\ (length bs <= N.to_nat cap)%nat))).
  { destruct (_ && _)%bool; [| apply dT_ret; intros d H; split; [exact H| intros bs E; discriminate E]].
    eapply dT_bind; [apply (dT_hget_er _ kind TJS)| intros g].
    destruct g as [[slot e]|]; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
    destruct (h_p e) as [o|] eqn:He; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
    apply dT_ret. intros d [[Jd [SH SP]] Es]. split; [split; [exact Jd| split; assumption]|]. intros bs E. injection E as <-.
    assert (HO : bytes_ok (zobj_bytes o)).
    { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hl|Hl].
      - rewrite nthN_nth in Es. pose proof (proj1 (Forall_forall _ _) SH e ltac:(rewrite <- Es; apply nth_In; exact Hl)) as HB.
        destruct o as [bs|bs|z' ds'|z' st'|g'|fd']; cbn; try constructor; apply HB; [left| right]; exact He.
      - rewrite nthN_nth, nth_overflow in Es by exact Hl. subst e. discriminate He. }
    split; [unfold zfirstn; apply bytes_ok_firstn; exact HO|].
    unfold zfirstn. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); lia. }
  intros r. destruct r as [bs|].
  - apply dT_ret. intros d [H Hr]. split; [exact H| exact (Hr bs eq_refl)].
  - apply dT_conseq with (P := fun d => J d /\ SBr d) (Q := fun bs d => (J d /\ SBr d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat);
      [| intros d [H _]; exact H| auto].
    destruct (pick =? 1)%N.
    + apply dT_andr; [apply (dT_KTr _ _ TJS); apply KTr_take|].
      eapply dT_conseq; [apply dT_take_valr| intros d [_ [_ HP]]; exact HP| auto].
    + eapply dT_bind; [apply dT_andr; [apply (dT_KTr _ _ TJS (KTr_bounded _))| apply dT_bounded_valr]| intros n]. cbv beta.
      apply dT_pre_constR. intros Hnc.
      destruct (N.eqb_spec n 0) as [->|Hn0].
      * apply dT_ret. intros d H. split; [exact H| split; [constructor| cbn; lia]].
      * apply dT_andr; [apply (dT_KTr _ _ TJS); unfold dsl_fill; ktr_step|].
        eapply dT_conseq; [apply dT_fill_valr| intros d H; exact H|]. intros bs d [HB HL]. split; [exact HB| lia].
Qed.

 
 
Definition QS (s : Z) (d : DS) : Prop :=
  QRU s (d_h d) (zt_sys (d_t d)) /\ SBr d.

Lemma tri_QS : forall s, trir (QS s).
Proof.
  intros s d d' [H S] E1 E2 E3. split; [rewrite E1, E2; exact H|].
  unfold SBr in *. rewrite E1, E3. exact S.
Qed.
Lemma tri_QRU : forall s, trir (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))).
Proof. intros s d d' H E1 E2 E3. rewrite E1, E2. exact H. Qed.

Lemma keeps_runs_gzS : forall {A} k s (m : MDP A), (28 <= k)%N ->
  (1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX -> dT (QS s) m (fun _ d => RUN s (d_h d))) ->
  keeps_runs k s m.
Proof.
  intros A k s m Hk H. unfold keeps_runs. intros d st (Hs & HR & Hdi & HL & _ & HW).
  apply (H Hs d st). split; [exact (conj HR (conj (OIT_of_libinvSD d HL) (HW Hk)))|].
  split; [apply di_bytes; exact Hdi| apply vw_prog, di_wf; exact Hdi].
Qed.

 
Lemma RS_frame : forall s {A} (m : MDP A), KTr m ->
  dT (QS s) m (fun _ d => QS s d).
Proof. intros s A m H. exact (dT_KTr m (QS s) (tri_QS s) H). Qed.

Lemma RS_of_KHT : forall s {A} (m : MDP A), KHT (RUN (s - 1)) m -> dT (QS s) m (fun _ d => RUN s (d_h d)).
Proof. intros s A m H. eapply dT_conseq; [exact (RU_of_KHT s m H)| intros d [Hd _]; exact Hd| auto]. Qed.

Lemma RS_lift_grow : forall {A} s b g (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (out : A -> GzStateS.gzst),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.grow b g (out a)) ->
  b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP -> 1 <= s -> runU (s - 1) g ->
  dT (QS s) (ZHooksS.zliftS (St:=PState) (ptr:=bptr) raw_malloc raw_free ZHooksD.G0 m)
     (fun a d => RUN (s - 1) (d_h d) /\ runU s (out a)).
Proof.
  intros A s b g m out Hm Hb Hs Hg.
  eapply dT_conseq; [exact (RU_lift_grow s b g m out Hm Hb Hs Hg)| intros d [Hd _]; exact Hd| auto].
Qed.

 
Lemma RS_hget : forall s kind,
  dT (QS s) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
     (fun w d => QS s d /\ forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
        runU (s - 1) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
Proof.
  intros s kind.
  eapply dT_conseq; [apply (dT_hget_er (QS s) kind (tri_QS s))
                    | intros d H; exact H|].
  intros w d [HQ Hw]. split; [exact HQ|]. intros slot e g Ew He. subst w. cbv beta iota in Hw. rewrite <- Hw in He.
  destruct HQ as ((HR & HO & _) & _). exact (conj (HR slot g He) (HO slot g He)).
Qed.

Lemma RS_stage : forall s cap kind,
  dT (QS s) (@ZArmsD.stageD PState bptr cap kind)
     (fun bs d => QS s d /\ Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros s cap kind.
  eapply dT_conseq; [apply (dT_stage_valr cap kind
                             (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (tri_QRU s))| intros d H; exact H|].
  intros bs d [HQ [Hb Hl]]. exact (conj HQ (conj Hb Hl)).
Qed.

Lemma KT_take_ru : forall cap,
  KTr (dsl_take (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap).
Proof.
  intros cap. unfold dsl_take.
  apply KTr_bind;
    [apply KTr_bounded| intros want].
  apply KTr_pure. intros d. destruct d. repeat split; reflexivity.
Qed.

Lemma KT_u32_ru : KTr (dsl_u32 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)).
Proof.
  unfold dsl_u32, DslPrimD.ret.
  apply KTr_bind;
    [apply KTr_u16| intros a].
  apply KTr_bind;
    [apply KTr_u16| intros b].
  apply KTr_ret.
Qed.

Lemma RS_cstr : forall s cap,
  dT (QS s) (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
     (fun so d => QS s d /\ forall cs, so = Some cs ->
        exists p, cs = map DslPrimD.byte_of p ++ repeatN 1 0 /\ (length p <= N.to_nat cap)%nat).
Proof.
  intros s cap. unfold dsl_cstr.
  eapply dT_bind with (R := fun p d => QS s d /\ (length p <= N.to_nat cap)%nat).
  { eapply dT_conseq;
      [apply (dT_andr
                (dsl_take (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap) (QS s));
         [apply RS_frame, KT_take_ru|
          eapply dT_conseq; [apply dT_take_valr
                            | intros d (_ & _ & HP); exact HP| intros p d H; exact H]]
      | intros d H; exact H| intros p d [HQ [_ Hl]]; exact (conj HQ Hl)]. }
  intros p. apply dT_pre_constR. intros Hl. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  destruct (_ || _)%bool.
  - apply dT_ret. intros d Hd. split; [exact Hd| intros cs E; discriminate E].
  - eapply dT_bind; [apply RS_frame, KTr_zalloc| intros ok].
    apply dT_ret. intros d Hd. split; [exact Hd|].
    intros cs E. destruct ok; cbv beta iota in E; [| discriminate E]. injection E as <-. exists p. split; [reflexivity| exact Hl].
Qed.

 
Lemma cstr_before_nul_len : forall l : list Z, (length (GzPutArmsS.cstr_before_nul (l ++ [0%Z])) <= length l)%nat.
Proof. induction l as [|b t IH]; cbn; [lia|]. destruct (b =? 0); cbn; lia. Qed.
Lemma cstr_before_nul_bytes : forall l, Forall (fun b => 0 <= b < 256) l ->
  Forall (fun b => 0 <= b < 256) (GzPutArmsS.cstr_before_nul l).
Proof.
  induction l as [|b t IH]; cbn; intros H; [constructor|]. inversion H as [|b' t' Hb Ht]; subst.
  destruct (b =? 0); [constructor| constructor; [exact Hb| exact (IH Ht)]].
Qed.
Lemma byte_of_range_ru : forall b, 0 <= DslPrimD.byte_of b < 256.
Proof. intros b. unfold DslPrimD.byte_of. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma dup_str_facts : forall p (n : nat), (length p <= n)%nat ->
  (length (GzPutArmsS.cstr_before_nul (map DslPrimD.byte_of p ++ repeatN 1 0%Z)) <= n)%nat
  /\ Forall (fun b => 0 <= b < 256) (GzPutArmsS.cstr_before_nul (map DslPrimD.byte_of p ++ repeatN 1 0)).
Proof.
  intros p n Hp. change (repeatN 1 0) with [0]. split.
  - pose proof (cstr_before_nul_len (map DslPrimD.byte_of p)) as L. rewrite length_map in L. lia.
  - apply cstr_before_nul_bytes. apply Forall_app. split; [| repeat constructor; lia].
    apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _). apply byte_of_range_ru.
Qed.
Lemma len_cap_ru : forall (l : list Z) (cap : N), (length l <= N.to_nat cap)%nat -> Z.of_nat (length l) <= Z.of_N cap.
Proof. intros l cap H. rewrite <- N_nat_Z. lia. Qed.

Ltac rs_end := cbv beta iota; apply RS_of_KHT; kh_tac.

 
Lemma KRG_44 : forall sc s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (QS s) (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs. unfold GzWriteArmS.op_gz_write, GzWriteArmS.gzw_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_stage| intros bs]. apply dT_pre_constR. intros [Hb Hl].
  eapply dT_bind; [apply RS_frame, KTr_flag| intros sent]. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  pose proof (len_cap_ru bs DslZlibS.SC_IO Hl) as Hz. change (Z.of_N DslZlibS.SC_IO) with 32768 in Hz.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.gzwrite_grow;
           [exact Hen| exact (RU_bnd s g Hs Hg)| exact Hwh| exact Hw| | | exact E]
       | | lia | exact Hg]
    | intros [r g1]].
  - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia.
  - intros Hlt. destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN in Hlt; change (2 ^ 31) with 2147483648 in Hlt; lia|].
    split; [unfold GzWrite_m.zlen; lia| exact Hb].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsW_proof.gz_write_arm_cap. change (2 ^ 31) with 2147483648.
    destruct sent; [right; unfold GzWriteArmS.GZW_SENT_LEN; lia| left; lia].
  - apply dT_pre_constR. intros E1. cbn [snd] in E1.
    eapply dT_bind; [unfold GzWriteArmS.gzw_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
    ru_tail.
Qed.

 
Lemma KRG_45 : forall sc s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (QS s) (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs. unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_stage| intros bs]. apply dT_pre_constR. intros [Hb Hl].
  eapply dT_bind; [apply RS_frame, KTr_choice| intros size0].
  eapply dT_bind; [apply RS_frame, KTr_flag| intros ov]. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  pose proof (len_cap_ru bs DslZlibS.SC_IO Hl) as Hz. change (Z.of_N DslZlibS.SC_IO) with 32768 in Hz.
  assert (Hsz : 0 <= Z.of_N size0) by lia.
  set (ni := if Z.of_N size0 =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / Z.of_N size0) in *.
  assert (Hni : 0 <= ni /\ Z.of_N size0 * ni <= Z.of_nat (length bs)).
  { unfold ni. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [rewrite E0; lia|].
    split; [apply Z.div_pos; lia| apply Z.mul_div_le; lia]. }
  clearbody ni. destruct Hni as [Hni Hpr].
  set (sz := Z.of_N size0) in *. clearbody sz.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.gzfwrite_grow;
           [exact Hen| exact (RU_bnd s g Hs Hg)| exact Hwh| exact Hw| | | | | exact E]
       | | lia | exact Hg]
    | intros [r g1]].
  - destruct ov; lia.
  - destruct ov; lia.
  - change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648.
    destruct ov; [right; left; lia|]. destruct (Z.eqb_spec sz 0) as [E0|E0]; [left; exact E0| right; right; lia].
  - change (2 ^ 31) with 2147483648. intros Hlt. destruct ov; [lia|].
    split; [unfold GzWrite_m.zlen; lia| exact Hb].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsW_proof.gz_fwrite_arm_cap;
      [destruct ov; lia| destruct ov; lia|].
    change (2 ^ 64) with 18446744073709551616. destruct ov; [right; lia| left; lia].
  - apply dT_pre_constR. intros E1. cbn [snd] in E1.
    eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
    ru_tail.
Qed.

 
Lemma KRG_47 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (QS s) (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_cstr| intros so]. apply dT_pre_constR. intros Fs.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct so as [cs|]; [| rs_end]. cbv beta iota zeta.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  destruct (Fs cs eq_refl) as (p & -> & Hp).
  destruct (dup_str_facts p (N.to_nat 4096) Hp) as [Hlen Hby].
  pose proof Hlen as Hlen'. change (N.to_nat 4096) with 4096%nat in Hlen'.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.gzputs_grow g _ _ gh a gh' Hen (RU_bnd s g Hs Hg) Hwh Hw Hby E)
       | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsW_proof.gz_puts_arm_cap _ Hlen') | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  ru_tail.
Qed.

 
Lemma KRG_48 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (QS s) (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_frame, KTr_choice| intros fmt].
  eapply dT_bind; [apply RS_frame, KT_u32_ru| intros a].
  eapply dT_bind; [apply RS_cstr| intros so]. apply dT_pre_constR. intros Fs.
  eapply dT_bind; [apply RS_frame, KTr_u16| intros wv].
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct so as [cs|]; [| rs_end]. cbv beta iota zeta.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  destruct (Fs cs eq_refl) as (p & -> & Hp).
  destruct (dup_str_facts p (N.to_nat 255) Hp) as [Hlen _].
  pose proof Hlen as Hlen'. change (N.to_nat 255) with 255%nat in Hlen'.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a0 gh' Hw E;
         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_grow g _ _ gh a0 gh' Hen (RU_bnd s g Hs Hg) Hwh Hw E)
       | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsPf_proof.gz_printf_cap_any; exact Hlen' | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPrintfArmS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  ru_tail.
Qed.

Theorem KRUNS_op44 : forall sc s, keeps_runs 44 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 44%N).
Proof. intros sc s. apply keeps_runs_gzS; [lia| exact (KRG_44 sc s)]. Qed.
Theorem KRUNS_op45 : forall sc s, keeps_runs 45 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 45%N).
Proof. intros sc s. apply keeps_runs_gzS; [lia| exact (KRG_45 sc s)]. Qed.
Theorem KRUNS_op47 : forall sc s, keeps_runs 47 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 47%N).
Proof. intros sc s. apply keeps_runs_gzS; [lia| exact (KRG_47 s)]. Qed.
Theorem KRUNS_op48 : forall sc s, keeps_runs 48 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 48%N).
Proof. intros sc s. apply keeps_runs_gzS; [lia| exact (KRG_48 s)]. Qed.

 
 
Lemma nth_byte_ru : forall (l : list Z) k, Forall (fun b => 0 <= b < 256) l -> 0 <= nth k l 0 < 256.
Proof.
  intros l k H. destruct (Nat.lt_ge_cases k (length l)) as [Hk|Hk].
  - exact (proj1 (Forall_forall _ _) H _ (nth_In l 0 Hk)).
  - rewrite nth_overflow by exact Hk. lia.
Qed.
Lemma znth_byte_ru : forall l i, Forall (fun b => 0 <= b < 256) l -> 0 <= znth l i < 256.
Proof. intros l i H. unfold znth. destruct (i <? 0); [lia| apply nth_byte_ru; exact H]. Qed.

Lemma RS_u8 : forall s, dT (QS s) (dsl_u8 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)) (fun v d => QS s d /\ 0 <= v < 256).
Proof.
  intros s. unfold dsl_u8. apply dT_pure. intros d Hd.
  destruct (d_fe d <=? d_pc d); cbn [fst snd].
  - split; [exact Hd| lia].
  - split.
    + apply (tri_QS s d); [exact Hd| destruct d; reflexivity| destruct d; reflexivity| destruct d; reflexivity].
    + destruct Hd as [_ [_ Hp]]. apply znth_byte_ru. exact Hp.
Qed.
Lemma RS_u16 : forall s, dT (QS s) (dsl_u16 (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj)) (fun v d => QS s d /\ 0 <= v < 65536).
Proof.
  intros s. unfold dsl_u16, DslPrimD.ret.
  eapply dT_bind; [apply RS_u8| intros a]. apply dT_pre_constR. intros Ha.
  eapply dT_bind; [apply RS_u8| intros b]. apply dT_pre_constR. intros Hb.
  apply dT_ret. intros d Hd. split; [exact Hd| lia].
Qed.

 
Lemma RU_have0 : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g) -> 0 <= GzStateS.gz_have g.
Proof.
  intros g H. destruct H as (_ & [(_ & HR & _)|(_ & _ & Hh)] & _); [| lia].
  destruct HR as (_ & _ & _ & Hh & _). exact Hh.
Qed.

 
Ltac pw_lia := change (2 ^ 64) with 18446744073709551616 in *; change (2 ^ 63) with 9223372036854775808 in *;
               change (2 ^ 62) with 4611686018427387904 in *; lia.

Lemma s64_range_ru : forall x, - 2 ^ 63 <= SysState.s64 x < 2 ^ 63.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  assert (Hp : 0 < 2 ^ 64) by pw_lia.
  pose proof (Z.mod_pos_bound x (2 ^ 64) Hp) as Hm.
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); pw_lia.
Qed.

Lemma s64_wrap_min_ru : forall x, x <= 2 ^ 62 -> SysState.s64 x = - 2 ^ 63 -> x <= - 2 ^ 63.
Proof.
  intros x Hx E. unfold SysState.s64, SysState.m64 in E. cbv zeta in E.
  assert (Hp : 0 < 2 ^ 64) by pw_lia.
  pose proof (Z.mod_pos_bound x (2 ^ 64) Hp) as Hm. pose proof (Z.div_mod x (2 ^ 64) ltac:(lia)) as Hd.
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)) as [Hl|Hl]; pw_lia.
Qed.

Lemma s64_neg_ru : forall y, - 2 ^ 63 <= y < 2 ^ 63 -> SysState.s64 (- y) = - 2 ^ 63 -> y = - 2 ^ 63.
Proof.
  intros y Hy E. destruct (Z.eq_dec y (- 2 ^ 63)) as [->|Hne]; [reflexivity|].
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS_proof.s64_id (- y)) in E by pw_lia. pw_lia.
Qed.

 
Lemma plan_min_ru : forall g whence, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g -> 0 <= GzStateS.gz_have g ->
  GzSeekM.gzseek64_plan g ArmsGz4951S.LLONG_MIN whence = GzSeekM.SkRefuse.
Proof.
  intros g whence [[Hsk Hph] Hsum] Hh.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_BND in Hsum.
  unfold GzSeekM.gzseek64_plan, ArmsGz4951S.LLONG_MIN, GzSeekM.GZ_OFF_MAX. cbv zeta.
  destruct (negb (_ || _)); [reflexivity|]. destruct (negb (_ || _)); [reflexivity|]. destruct (negb (_ || _)); [reflexivity|].
  destruct (whence =? SysState.SEEK_SET); cbv beta iota.
  - vm_compute. reflexivity.
  - assert (Hx : GzStateS.gz_pos g <= GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0) <= 2 ^ 62)
      by (destruct (GzStateS.gz_past g =? 0); lia).
    pose proof (s64_range_ru (GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0))) as Hr0.
    set (p0 := SysState.s64 (GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0))) in *.
    destruct (Z.ltb_spec (2 ^ 63 - 1 - p0) (- (2 ^ 63 - 1) - 1)) as [H1|H1]; [pw_lia|].
    rewrite andb_false_r. cbv beta iota.
    destruct (Z.ltb_spec (- (2 ^ 63 - 1) - 1) (SysState.s64 (- p0))) as [H2|H2]; [reflexivity|].
    pose proof (s64_range_ru (- p0)) as Hr.
    assert (E1 : SysState.s64 (- p0) = - 2 ^ 63) by pw_lia.
    apply s64_neg_ru in E1; [| exact Hr0].
    assert (Hx2 : GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0) <= - 2 ^ 63)
      by (apply s64_wrap_min_ru; [lia| exact E1]).
    rewrite E1.
    replace (SysState.s64 (- 2 ^ 63 + (- (2 ^ 63 - 1) - 1))) with 0 by (vm_compute; reflexivity).
    destruct (Z.ltb_spec (GzStateS.gz_pos g) 0) as [H3|H3]; [| pw_lia].
    destruct (Z.ltb_spec (2 ^ 63 - 1 + GzStateS.gz_pos g) 0) as [H4|H4]; [reflexivity| pw_lia].
Qed.

 
Lemma plan_max_ru : forall g, 0 < GzqS.gztell_m g ->
  GzSeekM.gzseek64_plan g ArmsGz4951S.LLONG_MAX SysState.SEEK_CUR = GzSeekM.SkRefuse.
Proof.
  intros g Ht. unfold GzqS.gztell_m, GzqS.gz_valid in Ht. unfold GzSeekM.gzseek64_plan, ArmsGz4951S.LLONG_MAX. cbv zeta.
  revert Ht. destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)); cbn [negb];
    intros Ht; [| lia].
  destruct (negb (_ || _)); [reflexivity|].
  change (negb ((SysState.SEEK_CUR =? SysState.SEEK_SET) || (SysState.SEEK_CUR =? SysState.SEEK_CUR))) with false.
  change (SysState.SEEK_CUR =? SysState.SEEK_SET) with false. cbv beta iota.
  set (p0 := SysState.s64 (GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0))) in *.
  destruct (Z.ltb_spec 0 p0) as [H1|H1]; [| lia].
  destruct (Z.ltb_spec (GzSeekM.GZ_OFF_MAX - p0) GzSeekM.GZ_OFF_MAX) as [H2|H2]; [reflexivity| lia].
Qed.

 
Lemma seek_off_cases_ru : forall hn whence offsel mag tell, 0 <= mag ->
  Z.abs (ArmsGz4951S.gz_seek_off hn whence offsel mag tell) <= 16 * mag
  \/ ArmsGz4951S.gz_seek_off hn whence offsel mag tell = ArmsGz4951S.LLONG_MIN
  \/ (ArmsGz4951S.gz_seek_off hn whence offsel mag tell = ArmsGz4951S.LLONG_MAX /\ whence = SysState.SEEK_CUR /\ 0 < tell).
Proof.
  intros hn whence offsel mag tell Hm. unfold ArmsGz4951S.gz_seek_off. cbv zeta.
  match goal with |- context [if ?b then (offsel - 4)%N else offsel] =>
    generalize (if b then (offsel - 4)%N else offsel); intros os end.
  destruct os as [|p]; [left; lia|].
  do 3 (try destruct p as [p|p|]); cbv beta iota; try (left; lia); try (right; left; reflexivity).
  destruct (Z.eqb_spec whence SysState.SEEK_CUR) as [E1|E1]; destruct (Z.ltb_spec 0 tell) as [E2|E2]; cbn [andb];
    first [right; right; split; [reflexivity| split; assumption] | left; lia].
Qed.

Lemma KRG_50 : forall s, 1 <= s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX ->
  dT (QS s) (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_seek, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_frame, KTr_choice| intros wh].
  eapply dT_bind; [apply RS_frame, KTr_choice| intros offsel].
  eapply dT_bind; [apply RS_u16| intros mag]. apply dT_pre_constR. intros Hmag. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (RU_entry _ HO) as [Hen Hwh].
  pose proof (RU_bnd s g Hs Hg) as Hbnd. pose proof (RU_have0 g HO) as Hh0.
  assert (Hc : Z.abs (ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g)) <= 16 * mag
               \/ GzSeekM.gzseek64_plan g (ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g)) (Z.of_N wh)
                  = GzSeekM.SkRefuse).
  { destruct (seek_off_cases_ru (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) ltac:(lia)) as [C|[C|(C & W & T)]];
      [left; exact C| right; rewrite C; exact (plan_min_ru g _ Hbnd Hh0)| right; rewrite C, W; exact (plan_max_ru g T)]. }
  assert (Hrg : - 2 ^ 63 <= ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) < 2 ^ 63).
  { destruct (seek_off_cases_ru (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) ltac:(lia)) as [C|[C|(C & _ & _)]];
      [| rewrite C; unfold ArmsGz4951S.LLONG_MIN, GzSeekM.GZ_OFF_MAX| rewrite C; unfold ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX];
      pw_lia. }
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS_proof.gzseek64_grow g _ _ gh a gh' Hen Hbnd Hwh Hrg E)
       | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsS_proof.gz_seek_arm_cap g _ _ mag Hmag Hc) | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

Theorem KRUNS_op50 : forall sc s, keeps_runs 50 s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc 50%N).
Proof. intros sc s. apply keeps_runs_gzS; [lia| exact (KRG_50 s)]. Qed.
