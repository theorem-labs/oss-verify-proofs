(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio Malloc PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD ZLogFacts ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Set Default Proof Using "Type".
Section SanitizerAllocator.
  Variable allocate : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable release : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.


#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
#[local] Notation teq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq.
#[local] Notation teq_refl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_refl.
#[local] Notation teq_sym := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_sym.
#[local] Notation teq_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_trans.
#[local] Notation teq_ebind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_ebind.
#[local] Notation teq_ebind_assoc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_ebind_assoc.
#[local] Notation impl_teq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.impl_teq.

 
 
 
Section Pend.
  Variable nb : list (N * (AsanCtrl.aptr * Z)).
  Definition addnb (d : DS) : DS := sd_blocks d (nb ++ d_blocks d).
  Definition liftnb {A} (r : A * DS) : A * DS := (fst r, addnb (snd r)).

  Lemma hclr_addnb : forall i d, hclr i (addnb d) = addnb (hclr i d).
  Proof. try clear allocate. try clear release. intros i d. destruct d; reflexivity. Qed.
  Lemma d_blocks_addnb d : d_blocks (addnb d) = nb ++ d_blocks d.  Proof. try clear allocate. try clear release. destruct d; reflexivity. Qed.
  Lemma d_h_addnb d : d_h (addnb d) = d_h d.  Proof. try clear allocate. try clear release. destruct d; reflexivity. Qed.

   
  Lemma blk_lookup_app_notin : forall b bs, ~ In b (map fst nb) -> blk_lookup b (nb ++ bs) = blk_lookup b bs.
  Proof. try clear allocate. try clear release.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. apply IH. tauto.
  Qed.
  Lemma blk_remove_app_notin : forall b bs, ~ In b (map fst nb) -> blk_remove b (nb ++ bs) = nb ++ blk_remove b bs.
  Proof. try clear allocate. try clear release.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. rewrite IH by tauto. reflexivity.
  Qed.

  Lemma bindD_getD : forall {A} (f : DS -> MDP A) d, bindD getD f d = f d d.
  Proof. try clear allocate. try clear release. intros A f d. reflexivity. Qed.

   
  Definition avoids (l : list zev) : Prop := Forall (fun e => match e with ZF b => ~ In b (map fst nb) | ZA _ _ => False | ZD _ => True end) l.

  Lemma avoids_of_frees : forall (F : list N) l, rev l = map ZF (rev F) -> Forall (fun b => ~ In b (map fst nb)) F -> avoids (rev l).
  Proof. try clear allocate. try clear release.
    intros F l E HF. rewrite E. unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.

   
  Lemma kill_frame_addnb : forall (dc dk : DS), kill_frame dc dk -> kill_frame (addnb dc) (addnb dk).
  Proof. try clear allocate. try clear release.
    intros dc dk [E S]. constructor.
    - rewrite d_blocks_addnb. unfold addnb. rewrite E at 1. reflexivity.
    - rewrite !d_blocks_addnb. intros x Hx. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (S x Hx)].
  Qed.
  Lemma kill_frame_gz_addnb : forall (dc dk : DS), kill_frame_gz dc dk -> kill_frame_gz (addnb dc) (addnb dk).
  Proof. try clear allocate. try clear release.
    intros dc dk [E S T]. constructor.
    - rewrite d_blocks_addnb. unfold addnb. rewrite E at 1. destruct dc; reflexivity.
    - rewrite !d_blocks_addnb. intros x Hx. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (S x Hx)].
    - replace (d_alloc_n (addnb dc)) with (d_alloc_n dc) by (destruct dc; reflexivity).
      replace (d_alloc_n (addnb dk)) with (d_alloc_n dk) by (destruct dk; reflexivity). exact T.
  Qed.

   
   
   
  Definition pend_okT {A} (m : MDP A) : Prop :=
    forall d st, teq (m (addnb d) st) (mbind (m d) (fun r => mret (liftnb r)) st).

  Lemma pend_retT : forall {A} (a : A), pend_okT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. try clear allocate. try clear release. intros A a d st. apply teq_refl. Qed.

  Lemma pend_liftPT : forall {A} (m0 : Monad.M ModelA.PStateA A), pend_okT (liftP (ptr:=AsanCtrl.aptr) (T:=zt) (H:=zobj) m0).
  Proof. try clear allocate. try clear release.
    intros A m0 d st. unfold liftP, mbind.
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [a s1]. apply teq_refl.
  Qed.

  Lemma pend_modifyT : forall (R : DS -> DS), (forall d, R (addnb d) = addnb (R d)) ->
    pend_okT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify R).
  Proof. try clear allocate. try clear release.
    intros R HR d st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD, mbind, mret, liftnb.
    cbn [ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.bind fst snd]. rewrite HR. apply teq_refl.
  Qed.

  Lemma pend_bindT : forall {A B} (m : MDP A) (g : A -> MDP B), pend_okT m -> (forall a, pend_okT (g a)) -> pend_okT (bindD m g).
  Proof. try clear allocate. try clear release.
    intros A B m g Hm Hg d st. unfold bindD, mbind.
    eapply teq_trans; [apply teq_ebind; [apply Hm| intros p; apply teq_refl]|].
    unfold mbind.
    eapply teq_trans; [apply teq_ebind_assoc|].
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [[a d1] s1]. exact (Hg a d1 s1).
  Qed.

  Lemma replayD_addnbT : forall l, avoids l -> pend_okT (replayD allocate release (T:=zt) (H:=zobj) l).
  Proof. try clear allocate. try clear release.
    induction l as [|e l IH]; intros AV.
    - intros d st. apply teq_refl.
    - apply Forall_cons_iff in AV as [He AV]. destruct e as [b r| tk| b]; [destruct He| exact (IH AV)|].
      intros d st. cbn [replayD]. rewrite !bindD_getD. rewrite d_blocks_addnb, (blk_lookup_app_notin b _ He).
      destruct (blk_lookup b (d_blocks d)) as [[p q]|]; [| exact (IH AV d st)].
      refine (pend_bindT _ _ (pend_liftPT _) (fun _ => pend_bindT _ _ (pend_modifyT _ _) (fun _ => IH AV)) d st).
      intros d0. rewrite d_blocks_addnb, (blk_remove_app_notin b _ He). destruct d0; reflexivity.
  Qed.

  Lemma zliftD_frees_addnbT : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
    (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ zg_tick g' = t /\ avoids (rev (zg_log g'))) ->
    pend_okT (ZHooksD.zliftD allocate release (T:=zt) (H:=zobj) req garb m).
  Proof. try clear allocate. try clear release.
    intros A req garb m RUN d st. unfold ZHooksD.zliftD. rewrite !bindD_getD.
    replace (d_alloc_n (addnb d)) with (d_alloc_n d) by (destruct d; reflexivity).
    replace (d_sched32 (addnb d)) with (d_sched32 d) by (destruct d; reflexivity).
    replace (d_cfg (addnb d)) with (d_cfg d) by (destruct d; reflexivity).
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & Htk & AV). rewrite E.
    refine (pend_bindT _ _ (replayD_addnbT _ AV) (fun _ => pend_bindT _ _ (pend_modifyT _ _) (fun _ => pend_retT a)) d st).
    intros d0. destruct d0; reflexivity.
  Qed.

  Lemma kill_tail_addnbT : forall {A} (Z : MDP A) d st, pend_okT Z ->
    teq (bindD Z (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) (addnb d) st)
        (mbind (bindD Z (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) d) (fun r => mret (liftnb r)) st).
  Proof. try clear allocate. try clear release.
    intros A Z d st PZ. exact (pend_bindT Z (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret tt) PZ (fun _ => pend_retT tt) d st).
  Qed.

   
End Pend.
End SanitizerAllocator.
