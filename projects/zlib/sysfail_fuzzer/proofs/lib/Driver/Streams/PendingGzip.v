(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzRunS GzRunNoWf GzCloseRunS GzCloseRunNoWf GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZKillPendS DinvKeepD DinvKeepGz.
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
#[local] Abbreviation teq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq.
#[local] Abbreviation teq_refl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_refl.
#[local] Abbreviation teq_sym := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_sym.
#[local] Abbreviation teq_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_trans.
#[local] Abbreviation teq_ebind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_ebind.
#[local] Abbreviation teq_ebind_assoc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq_ebind_assoc.
#[local] Abbreviation impl_teq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.impl_teq.
#[local] Abbreviation addnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.addnb.
#[local] Abbreviation liftnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.liftnb.

 
 
 
Lemma blk_lookup_app_in : forall (b : N) (A X : list (N * (AsanCtrl.aptr * Z))), In b (map fst A) ->
  blk_lookup b (A ++ X) = blk_lookup b A.
Proof. try clear allocate. try clear release.
  intros b A X. induction A as [|[b' v] A IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|NE]; [reflexivity|]. apply IH. destruct H as [E|H]; [exfalso; exact (NE E)| exact H].
Qed.
Lemma blk_lookup_app_out : forall (b : N) (A X : list (N * (AsanCtrl.aptr * Z))), ~ In b (map fst A) ->
  blk_lookup b (A ++ X) = blk_lookup b X.
Proof. try clear allocate. try clear release.
  intros b A X. induction A as [|[b' v] A IH]; intros H; cbn in H |- *; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|]. apply IH. tauto.
Qed.
Lemma blk_remove_app_in : forall (b : N) (A X : list (N * (AsanCtrl.aptr * Z))), In b (map fst A) ->
  blk_remove b (A ++ X) = blk_remove b A ++ X.
Proof. try clear allocate. try clear release.
  intros b A X. induction A as [|[b' v] A IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|NE]; [reflexivity|]. rewrite IH; [reflexivity|]. destruct H as [E|H]; [exfalso; exact (NE E)| exact H].
Qed.
Lemma blk_remove_app_out : forall (b : N) (A X : list (N * (AsanCtrl.aptr * Z))), ~ In b (map fst A) ->
  blk_remove b (A ++ X) = A ++ blk_remove b X.
Proof. try clear allocate. try clear release.
  intros b A X. induction A as [|[b' v] A IH]; intros H; cbn in H |- *; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|]. rewrite IH by tauto. reflexivity.
Qed.
Lemma blk_lookup_in_some : forall (b : N) (A : list (N * (AsanCtrl.aptr * Z))), In b (map fst A) -> exists v, blk_lookup b A = Some v.
Proof. try clear allocate. try clear release.
  intros b A. induction A as [|[b' v] A IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exists v; reflexivity|]. apply IH. destruct H as [E|H]; [exfalso; exact (NE E)| exact H].
Qed.
Lemma map_fst_blk_remove : forall (b : N) (A : list (N * (AsanCtrl.aptr * Z))), map fst (blk_remove b A) = GzRunS.gz_rem1 b (map fst A).
Proof. try clear allocate. try clear release.
  intros b A. induction A as [|[b' v] A IH]; cbn; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; cbn; [reflexivity| rewrite IH; reflexivity].
Qed.
Lemma length_gz_rem1_in : forall (b : N) (I : list N), In b I -> length (GzRunS.gz_rem1 b I) = pred (length I).
Proof. try clear allocate. try clear release.
  intros b I. induction I as [|x I IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb_spec x b) as [->|NE]; [reflexivity|]. cbn. rewrite IH; [| destruct H as [E|H]; [exfalso; exact (NE E)| exact H]].
  destruct I as [|y I]; [destruct H as [E|[]]; exfalso; exact (NE E)| reflexivity].
Qed.

 
 
 
Section PendGz.
  Variable nb : list (N * (AsanCtrl.aptr * Z)).

   
  Definition insk (k : nat) (d : DS) : DS := sd_blocks d (firstn k (d_blocks d) ++ nb ++ skipn k (d_blocks d)).
  Lemma insk_0 : forall d, insk 0 d = addnb nb d.
  Proof. try clear allocate. try clear release. intros d. reflexivity. Qed.

   
  Fixpoint frees_miss (l : list zev) : Prop :=
    match l with [] => True | ZF b :: l' => ~ In b (map fst nb) /\ frees_miss l' | _ :: l' => frees_miss l' end.

   
  Fixpoint finI (I : list N) (l : list zev) : list N :=
    match l with
    | [] => I
    | ZA b _ :: l' => finI (b :: I) l'
    | ZD _ :: l' => finI I l'
    | ZF b :: l' => finI (if in_dec N.eq_dec b I then GzRunS.gz_rem1 b I else I) l'
    end.

  Lemma insk_app : forall (X Y : list (N * (AsanCtrl.aptr * Z))) d, insk (length X) (sd_blocks d (X ++ Y)) = sd_blocks d (X ++ nb ++ Y).
  Proof. try clear allocate. try clear release.
    intros X Y d. unfold insk. cbn [d_blocks sd_blocks].
    replace (firstn (length X) (X ++ Y)) with X by (induction X as [|x X IH]; cbn; [reflexivity| rewrite <- IH; reflexivity]).
    replace (skipn (length X) (X ++ Y)) with Y by (induction X as [|x X IH]; cbn; [reflexivity| exact IH]).
    destruct d; reflexivity.
  Qed.
  Lemma firstn_app_len : forall (X Y : list (N * (AsanCtrl.aptr * Z))), firstn (length X) (X ++ Y) = X.
  Proof. try clear allocate. try clear release. induction X as [|x X IH]; intros Y; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

   
  Lemma liftP_rel : forall {A B} (m0 : Monad.M ModelA.PStateA A) (g : A -> MDP B) (d1 d2 : DS) st (K : B * DS -> B * DS),
    (forall a s1, teq (g a d1 s1) (mbind (g a d2) (fun r => mret (K r)) s1)) ->
    teq (bindD (liftP (ptr:=AsanCtrl.aptr) (T:=zt) (H:=zobj) m0) g d1 st)
        (mbind (bindD (liftP (ptr:=AsanCtrl.aptr) (T:=zt) (H:=zobj) m0) g d2) (fun r => mret (K r)) st).
  Proof. try clear allocate. try clear release.
    intros A B m0 g d1 d2 st K HG. unfold bindD, liftP, mbind.
    eapply teq_trans; [apply teq_ebind_assoc|].
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [a s1]. exact (HG a s1).
  Qed.
  Lemma modify_rel : forall {B} (R : DS -> DS) (g : unit -> MDP B) (d1 d2 : DS) st (K : B * DS -> B * DS),
    teq (g tt (R d1) st) (mbind (g tt (R d2)) (fun r => mret (K r)) st) ->
    teq (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify R) g d1 st)
        (mbind (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify R) g d2) (fun r => mret (K r)) st).
  Proof. try clear allocate. try clear release.
    intros B R g d1 d2 st K HG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD, bindD, mbind, mret.
    cbn [ebind]. exact HG.
  Qed.
  Lemma unr_rel : forall {B} (d1 d2 : DS) st (K : B * DS -> B * DS),
    teq (unrD (St:=ModelA.PStateA) (ptr:=AsanCtrl.aptr) (T:=zt) (H:=zobj) (A:=B) d1 st)
        (mbind (unrD (St:=ModelA.PStateA) (ptr:=AsanCtrl.aptr) (T:=zt) (H:=zobj) (A:=B) d2) (fun r => mret (K r)) st).
  Proof. try clear allocate. try clear release. intros B d1 d2 st K. unfold unrD, mbind, munr. cbn [ebind]. apply teq_refl. Qed.

   
  Lemma insk_eq : forall d (A Bk : list (N * (AsanCtrl.aptr * Z))), d_blocks d = A ++ Bk -> insk (length A) d = sd_blocks d (A ++ nb ++ Bk).
  Proof. try clear allocate. try clear release.
    intros d A Bk E. unfold insk. rewrite E, firstn_app_len.
    replace (skipn (length A) (A ++ Bk)) with Bk by (clear; induction A as [|x A IH]; cbn; [reflexivity| exact IH]). reflexivity.
  Qed.
  Lemma bindD_getD' : forall {A} (f : DS -> MDP A) d, bindD (getD (St:=ModelA.PStateA)) f d = f d d.
  Proof. try clear allocate. try clear release. reflexivity. Qed.

  

  Lemma replayD_insT : forall l (A Bk : list (N * (AsanCtrl.aptr * Z))) d st, frees_miss l -> d_blocks d = A ++ Bk ->
    teq (replayD allocate release (T:=zt) (H:=zobj) l (sd_blocks d (A ++ nb ++ Bk)) st)
        (mbind (replayD allocate release (T:=zt) (H:=zobj) l d) (fun r => mret (fst r, insk (length (finI (map fst A) l)) (snd r))) st).
  Proof. try clear allocate. try clear release.
    induction l as [|e l IH]; intros A Bk d st FM Ed.
    - cbn [replayD finI]. rewrite length_map, <- (insk_eq d A Bk Ed). apply teq_refl.
    - destruct e as [b r| tk| b]; cbn [frees_miss] in FM.
      +  
        cbn [replayD finI]. apply liftP_rel. intros [p|] s1; [| apply unr_rel].
        apply modify_rel. cbv beta. cbn [d_blocks sd_blocks].
        replace (sd_blocks (sd_blocks d (A ++ nb ++ Bk)) ((b, (p, r)) :: A ++ nb ++ Bk))
          with (sd_blocks (sd_blocks d ((b, (p, r)) :: d_blocks d)) (((b, (p, r)) :: A) ++ nb ++ Bk)) by (destruct d; reflexivity).
        apply (IH ((b, (p, r)) :: A) Bk (sd_blocks d ((b, (p, r)) :: d_blocks d)) s1 FM). cbn [d_blocks sd_blocks]. rewrite Ed. reflexivity.
      +  
        cbn [replayD finI]. exact (IH A Bk d st FM Ed).
      +  
        destruct FM as [Hb FM].
        cbn [replayD finI]. rewrite !bindD_getD'. cbv beta. cbn [d_blocks sd_blocks]. rewrite Ed.
        destruct (in_dec N.eq_dec b (map fst A)) as [HbA|HbA].
        * rewrite (blk_lookup_app_in b A (nb ++ Bk) HbA), (blk_lookup_app_in b A Bk HbA).
          destruct (blk_lookup_in_some b A HbA) as [[p q] Hl]. rewrite Hl.
          apply liftP_rel. intros a s1. apply modify_rel. cbv beta. cbn [d_blocks sd_blocks]. rewrite Ed.
          rewrite (blk_remove_app_in b A (nb ++ Bk) HbA), (blk_remove_app_in b A Bk HbA).
          replace (sd_blocks (sd_blocks d (A ++ nb ++ Bk)) (blk_remove b A ++ nb ++ Bk))
            with (sd_blocks (sd_blocks d (blk_remove b A ++ Bk)) (blk_remove b A ++ nb ++ Bk)) by (destruct d; reflexivity).
          rewrite <- map_fst_blk_remove.
          apply (IH (blk_remove b A) Bk (sd_blocks d (blk_remove b A ++ Bk)) s1 FM). reflexivity.
        * rewrite (blk_lookup_app_out b A (nb ++ Bk) HbA), (blk_lookup_app_out b A Bk HbA).
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.blk_lookup_app_notin nb b Bk Hb).
          destruct (blk_lookup b Bk) as [[p q]|].
          -- apply liftP_rel. intros a s1. apply modify_rel. cbv beta. cbn [d_blocks sd_blocks]. rewrite Ed.
             rewrite (blk_remove_app_out b A (nb ++ Bk) HbA), (blk_remove_app_out b A Bk HbA).
             rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.blk_remove_app_notin nb b Bk Hb).
             replace (sd_blocks (sd_blocks d (A ++ nb ++ Bk)) (A ++ nb ++ blk_remove b Bk))
               with (sd_blocks (sd_blocks d (A ++ blk_remove b Bk)) (A ++ nb ++ blk_remove b Bk)) by (destruct d; reflexivity).
             apply (IH A (blk_remove b Bk) (sd_blocks d (A ++ blk_remove b Bk)) s1 FM). reflexivity.
          -- exact (IH A Bk d st FM Ed).
  Qed.

   
   
   
   
  Definition gzP (d : DS) : Prop := 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb).

  Definition pend_okT_on (P : DS -> Prop) {A} (m : MDP A) : Prop :=
    forall d st, P d -> teq (m (addnb nb d) st) (mbind (m d) (fun r => mret (liftnb nb r)) st).

  Lemma bind_at : forall {A B} (m : MDP A) (g : A -> MDP B) d1 d2 st,
    teq (m d1 st) (mbind (m d2) (fun r => mret (liftnb nb r)) st) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_okT nb (g a)) ->
    teq (bindD m g d1 st) (mbind (bindD m g d2) (fun r => mret (liftnb nb r)) st).
  Proof. try clear allocate. try clear release.
    intros A B m g d1 d2 st Hm Hg. unfold bindD, mbind.
    eapply teq_trans; [apply teq_ebind; [apply Hm| intros p; apply teq_refl]|].
    unfold mbind.
    eapply teq_trans; [apply teq_ebind_assoc|].
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [[a d1'] s1]. exact (Hg a d1' s1).
  Qed.

  Lemma pend_bind_onT : forall (P : DS -> Prop) {A B} (m : MDP A) (g : A -> MDP B), pend_okT_on P m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_okT nb (g a)) -> pend_okT_on P (bindD m g).
  Proof. try clear allocate. try clear release. intros P A B m g Hm Hg d st Pd. exact (bind_at m g (addnb nb d) d st (Hm d st Pd) Hg). Qed.

   

   
   
   
  Lemma gz_rem1_in : forall (b x : N) (I : list N), In x (GzRunS.gz_rem1 b I) -> In x I.
  Proof. try clear allocate. try clear release.
    intros b x I. induction I as [|y I IH]; cbn; [tauto|]. destruct (N.eqb_spec y b); [tauto|]. intros [E|H]; [left; exact E| right; exact (IH H)].
  Qed.
  Lemma gz_rem1_keep : forall (b x : N) (I : list N), In x I -> x <> b -> In x (GzRunS.gz_rem1 b I).
  Proof. try clear allocate. try clear release.
    intros b x I. induction I as [|y I IH]; cbn; [tauto|]. intros [E|H] NE.
    - subst y. destruct (N.eqb_spec x b) as [E|_]; [exfalso; exact (NE E)| left; reflexivity].
    - destruct (N.eqb_spec y b); [exact H| right; exact (IH H NE)].
  Qed.
  Lemma gz_rem1_gone : forall (b x : N) (I : list N), List.NoDup I -> In x (GzRunS.gz_rem1 b I) -> x <> b.
  Proof. try clear allocate. try clear release.
    intros b x I. induction I as [|y I IH]; cbn; [tauto|]. intros ND H. apply List.NoDup_cons_iff in ND as [Ny ND].
    destruct (N.eqb_spec y b) as [<-|NE].
    - intros ->. exact (Ny H).
    - destruct H as [<-|H]; [exact NE| exact (IH ND H)].
  Qed.
  Lemma nodup_rem1_app : forall (b : N) (I L : list N), List.NoDup (I ++ L) -> List.NoDup (GzRunS.gz_rem1 b I ++ L).
  Proof. try clear allocate. try clear release.
    intros b I L. induction I as [|y I IH]; cbn; [tauto|]. intros ND. apply List.NoDup_cons_iff in ND as [Ny ND].
    destruct (N.eqb_spec y b); [exact ND|]. cbn. constructor; [| exact (IH ND)].
    intros Hin. apply Ny. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact (gz_rem1_in b y I Hin)| right; exact Hin].
  Qed.

   
  Lemma finI_incl : forall l (I live : list N), List.NoDup (I ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list l) ->
    incl I live -> incl (finI I l) (GzRunS.gz_kept live l).
  Proof. try clear allocate. try clear release.
    induction l as [|e l IH]; intros I live ND HI; [exact HI|].
    destruct e as [b r|i|b]; cbn [finI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list] in ND |- *.
    - change (GzRunS.gz_kept live (ZA b r :: l)) with (GzRunS.gz_kept (live ++ [b]) l). apply IH.
      + exact (Permutation.Permutation_NoDup (Permutation.Permutation_sym (Permutation.Permutation_middle I _ b)) ND).
      + intros x [<-|Hx]; apply in_or_app; [right; left; reflexivity| left; exact (HI x Hx)].
    - change (GzRunS.gz_kept live (ZD i :: l)) with (GzRunS.gz_kept live l). exact (IH I live ND HI).
    - change (GzRunS.gz_kept live (ZF b :: l)) with (GzRunS.gz_kept (GzRunS.gz_rem1 b live) l).
      pose proof (List.NoDup_app_remove_r _ _ ND) as NDI.
      destruct (in_dec N.eq_dec b I) as [HbI|HbI]; apply IH.
      + exact (nodup_rem1_app b I _ ND).
      + intros x Hx. apply gz_rem1_keep; [exact (HI x (gz_rem1_in b x I Hx))| exact (gz_rem1_gone b x I NDI Hx)].
      + exact ND.
      + intros x Hx. apply gz_rem1_keep; [exact (HI x Hx)| intros ->; exact (HbI Hx)].
  Qed.

   
  Lemma events_ids32 : forall es t own gr, GzRunS.gz_events_ok t own gr es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    Forall (fun b => t <= Z.of_N b < t + Z.of_nat (GzRunS.gz_ntick es)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list es)
    /\ List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list es).
  Proof. try clear allocate. try clear release.
    induction es as [|[b r|i|b] es IH]; intros t own gr E Ht Hn;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list GzRunS.gz_ntick GzRunS.gz_events_ok] in *.
    - split; constructor.
    - destruct E as [-> E]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.m32_succ in E by lia.
      destruct (IH (t + 1) own _ E ltac:(lia) ltac:(lia)) as [F ND]. split.
      + constructor; [rewrite Z2N.id by lia; lia|]. eapply Forall_impl; [| exact F]. cbv beta. intros b Hb. lia.
      + constructor; [| exact ND]. intros Hin. pose proof (proj1 (Forall_forall _ _) F _ Hin) as Hb. cbv beta in Hb.
        rewrite Z2N.id in Hb by lia. lia.
    - destruct E as [-> E]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.m32_succ in E by lia.
      destruct (IH (t + 1) own _ E ltac:(lia) ltac:(lia)) as [F ND]. split; [| exact ND].
      eapply Forall_impl; [| exact F]. cbv beta. intros b Hb. lia.
    - destruct E as [_ E]. exact (IH t own gr E Ht Hn).
  Qed.

   
  Lemma frees_miss_of_events : forall es t own gr, GzRunS.gz_events_ok t own gr es ->
    (forall b, In b own -> ~ In b (map fst nb)) -> (forall b, In b gr -> ~ In b (map fst nb)) ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list es) -> ~ In b (map fst nb)) -> frees_miss es.
  Proof. try clear allocate. try clear release.
    induction es as [|[b r|i|b] es IH]; intros t own gr E Ho Hg Hz;
      cbn [frees_miss GzRunS.gz_events_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list] in *; [exact I| | |].
    - destruct E as [_ E]. apply (IH _ own (b :: gr) E Ho); [| intros x Hx; exact (Hz x (or_intror Hx))].
      intros x [<-|Hx]; [exact (Hz _ (or_introl eq_refl))| exact (Hg x Hx)].
    - destruct E as [_ E]. exact (IH _ own gr E Ho Hg Hz).
    - destruct E as [[Hb|Hb] E]; (split; [first [exact (Ho b Hb)| exact (Hg b Hb)]| exact (IH t own gr E Ho Hg Hz)]).
  Qed.

   
   
   
  Theorem zkillD_gz_pend_okT_on : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall g, GzCloseRunS.gzclose_ok g ->
    Forall (fun b => ~ In b (map fst nb)) (GzStateS.gz_blks g) ->
    pend_okT_on gzP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz allocate release g).
  Proof. try clear allocate. try clear release.
    intros RUN g Hok HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
    apply pend_bind_onT; [| intros a; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_retT].
    intros d st [[H0 H31] Hnb].
    unfold ZHooksS.zliftS. rewrite !bindD_getD'. cbv beta.
    change (ZHooksS.gs0 (addnb nb d)) with (ZHooksS.gs0 d).
    destruct (RUN g Hok (ZHooksS.gs0 d) eq_refl) as (a & gh' & Erun & _ & _ & Hev & _ & Hn & _ & _ & Hkept).
    cbv beta in Erun. rewrite Erun.
    cbn [ZHooksS.gs_tick ZHooksS.gs0] in Hev.
    assert (Hn' : Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) <= 15)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGz.gz_ntick_rev; unfold GzCloseM.GZCLOSE_TICKS_S in Hn; lia).
    destruct (events_ids32 _ _ _ _ Hev H0 ltac:(lia)) as [Fz NDz].
    assert (FM : frees_miss (rev (ZHooksS.gs_log gh'))).
    { apply (frees_miss_of_events _ _ _ _ Hev).
      - intros b Hb. exact (proj1 (Forall_forall _ _) HF b Hb).
      - intros b [].
      - intros b Hb Hin. pose proof (proj1 (Forall_forall _ _) Fz b Hb) as Hr. pose proof (proj1 (Forall_forall _ _) Hnb b Hin) as Hl.
        cbv beta in Hr, Hl. lia. }
    assert (FIN : finI [] (rev (ZHooksS.gs_log gh')) = []).
    { pose proof (finI_incl (rev (ZHooksS.gs_log gh')) [] (GzStateS.gz_blks g) NDz (fun x (H : In x []) => match H with end)) as INC.
      rewrite Hkept in INC. destruct (finI [] (rev (ZHooksS.gs_log gh'))) as [|x l']; [reflexivity| exfalso; exact (INC x (or_introl eq_refl))]. }
    apply bind_at.
    - pose proof (replayD_insT (rev (ZHooksS.gs_log gh')) [] (d_blocks d) d st FM eq_refl) as R.
      cbn [map] in R. rewrite FIN in R. exact R.
    - intros []. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_bindT;
        [| intros []; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_retT].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_modifyT. intros d0. destruct d0; reflexivity.
  Qed.
End PendGz.
End SanitizerAllocator.
