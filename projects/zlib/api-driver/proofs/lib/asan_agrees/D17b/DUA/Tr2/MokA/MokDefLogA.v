(* g-residue            (MokTopA arms 9-13, DEV): the side-2 large-mapping counts of the two deflate entry points
   OP_DEF_COPY (arm 12) chains: MokLogicA.nlarge of the ghost log a zliftD replays.
   - deflateCopy_m: at most 4 in every run (the state block is primary: req_fa 1 SIZEOF_deflate_state = 5984);
   - deflateInit2_m: at most 4 when it returns a stream (its success log, ZLogDefInit.ginit_evs), at most 5 always.
   With them OP_DEF_COPY fits KS = 8 exactly: want_def's new stream 4 + deflateCopy 4.
   - deflateCopy_tick: deflateCopy_m moves the tick counter by at most 5 from ANY stream (MokDefTickA's arm 12). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZArmsDef4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation nlarge := MokLogicA.nlarge.
#[local] Abbreviation HKfa := (hooksD req_fa G0).

Lemma nlarge_app : forall l1 l2, nlarge (l1 ++ l2) = nlarge l1 + nlarge l2.
Proof. induction l1 as [|[b r| tk| b] l1 IH]; intros l2; cbn [app MokLogicA.nlarge]; rewrite ?IH; lia. Qed.
Lemma nlarge_rev : forall l, nlarge (rev l) = nlarge l.
Proof. induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite nlarge_app, IH. destruct e; cbn [MokLogicA.nlarge]; lia. Qed.
Lemma nlarge_nZA : forall l, 0 <= nlarge l <= Z.of_nat (nZA l).
Proof.
  induction l as [|[b r| tk| b] l IH]; cbn [MokLogicA.nlarge nZA]; [lia| | lia| lia].
  unfold MokLogicA.kinc, MokInvA.kinc. destruct (AsanCtrl.is_primary r); rewrite ?Nat2Z.inj_succ; lia.
Qed.
Lemma kinc01 : forall n, 0 <= MokLogicA.kinc n <= 1.
Proof. intros n. unfold MokLogicA.kinc, MokInvA.kinc. destruct (AsanCtrl.is_primary n); lia. Qed.
Ltac kinc_bounds :=
  repeat match goal with |- context [MokLogicA.kinc ?r] =>
    lazymatch goal with _ : 0 <= MokLogicA.kinc r <= 1 |- _ => fail | _ => pose proof (kinc01 r) end end.

(** the deflate_state block (and the stream block of new_stream) are primary *)
Lemma kinc_state : MokLogicA.kinc (req_fa 1 SIZEOF_deflate_state) = 0.
Proof. vm_compute. reflexivity. Qed.

(** deflateCopy: every run, at most 4 large requests (deflateCopy_reqsD's case split, ZArmsDef4) *)
Theorem deflateCopy_nlarge : forall ds t sc cf a g',
  Api14.deflateCopy14_m HKfa ds (mkG t sc cf []) = Prog.MRet (a, g') -> nlarge (zg_log g') <= 4.
Proof.
  intros ds t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold Api14.deflateCopy14_m.
  destruct (deflateStateCheck ds); cbv beta iota; [rewrite ZLogFacts.sret_run; intros E; injection E as _ <-; cbn; lia|].
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_deflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. cbn. lia. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 2 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 3 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 4 _ _ _)). cbv beta.
  unfold ggr, ggh.
  destruct (gden t sc cf 1) eqn:F1, (gden t sc cf 2) eqn:F2, (gden t sc cf 3) eqn:F3, (gden t sc cf 4) eqn:F4; cbv beta iota.
  all: first [rewrite copy_fail_run | cbv zeta; rewrite ZLogFacts.sret_run]; intros E; injection E as _ <-; cbn [zg_log];
       unfold gev; rewrite ?F0, ?F1, ?F2, ?F3, ?F4; cbv beta iota; cbn [option_map fst ofree app MokLogicA.nlarge];
       rewrite ?kinc_state; kinc_bounds; lia.
Qed.

(** deflateInit2: a returned stream costs at most 4 large requests (the success log, ZLogDefInit.init_ok_facts) *)
Theorem deflateInit2_nlarge_ok : forall zc lvl method wb ml st t sc cf a g',
  deflateInit2_m HKfa zc lvl method wb ml st (mkG t sc cf []) = Prog.MRet (a, g') -> fst a <> None ->
  nlarge (zg_log g') <= 4.
Proof.
  intros zc lvl method wb ml st t sc cf a g' E Ha.
  destruct (deflateInit2_run req_fa t sc cf zc lvl method wb ml st req_fa_ok) as (r & g2 & E2 & _ & _ & CASES).
  assert (E3 : Prog.MRet (r, g2) = Prog.MRet (a, g')) by (rewrite <- E2; exact E).
  injection E3 as <- <-.
  destruct CASES as [[N _]|(_ & F0 & F1 & F2 & F3 & F4 & _ & _ & ->)]; [contradiction|].
  cbn [zg_log ggh]. unfold ginit_evs, gev. rewrite F0, F1, F2, F3, F4. cbv beta iota. cbn [MokLogicA.nlarge].
  unfold QS. rewrite kinc_state. kinc_bounds. lia.
Qed.

(** ... and at most 5 in every run (log_reqsN's count) *)
Theorem deflateInit2_nlarge : forall zc lvl method wb ml st t sc cf a g',
  deflateInit2_m HKfa zc lvl method wb ml st (mkG t sc cf []) = Prog.MRet (a, g') -> nlarge (zg_log g') <= 5.
Proof.
  intros zc lvl method wb ml st t sc cf a g' E.
  destruct (deflateInit2_reqs zc lvl method wb ml st t sc cf a g' E) as [_ HN].
  pose proof (nlarge_nZA (zg_log g')). lia.
Qed.

(** r1 (TICK_T for arm 12): deflateCopy moves the tick counter by at most 5 grants, from ANY stream (the same case
    split as deflateCopy_nlarge: a bad stream returns at once, else up to five grants, a refusal frees them back) *)
Theorem deflateCopy_tick : forall ds t sc cf a g',
  Api14.deflateCopy14_m HKfa ds (mkG t sc cf []) = Prog.MRet (a, g') ->
  exists k, zg_tick g' = ZLiftFacts.ticks k t /\ (k <= 5)%nat.
Proof.
  intros ds t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold Api14.deflateCopy14_m.
  destruct (deflateStateCheck ds); cbv beta iota;
    [rewrite ZLogFacts.sret_run; intros E; injection E as _ <-; exists 0%nat; split; [reflexivity| lia]|].
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_deflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. exists 1%nat. split; [reflexivity| lia]. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 2 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 3 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 4 _ _ _)). cbv beta.
  unfold ggr, ggh.
  destruct (gden t sc cf 1), (gden t sc cf 2), (gden t sc cf 3), (gden t sc cf 4); cbv beta iota.
  all: first [rewrite copy_fail_run | cbv zeta; rewrite ZLogFacts.sret_run]; intros E; injection E as _ <-;
       exists 5%nat; split; [reflexivity| lia].
Qed.
