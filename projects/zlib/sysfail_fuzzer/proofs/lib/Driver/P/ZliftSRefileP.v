(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzRunS GzRunFacts LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftSRefile.
  Context {St : Type}.
  Variable dmalloc : Z -> Monad.M St (option bptr).
  Variable dfree : bptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate bptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Definition gz_refile_h (d : DS) (i : N) (g' : GzStateS.gzst) : list (handle zobj) :=
    set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}.

  

  Definition gz_refile_facts (d d' : DS) (i : N) (g g' : GzStateS.gzst) (n : Z) : Prop :=
    exists (F : list N) (nb : list (N * (bptr * Z))),
      incl F (GzStateS.gz_blks g)
      /\ d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d)
      /\ d_h d' = d_h d
      /\ Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (gz_refile_h d i g'))
      /\ List.NoDup (map fst (d_blocks d'))
      /\ (forall x, In x (map fst nb) -> d_alloc_n d <= Z.of_N x < d_alloc_n d + n).

  

  Definition zliftS_refile_stmt : Prop :=
    forall (segs : list Segment) A garb (m : GH -> SM zgS A) (gres : A -> GzStateS.gzst) (R : A -> list N -> Prop)
           (n j : Z) (d : DS) (i : N) (g : GzStateS.gzst) (s : St) (Q : A * DS -> St -> machine_state -> Prop)
           (ms : machine_state),
      GzRunFacts.gz_runL n j garb m (GzStateS.gz_blks g) R ->
      (forall a kept, R a kept -> Permutation (GzStateS.gz_blks (gres a)) kept) ->
      SysState.sys_wf (zt_sys (d_t d)) ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
      List.NoDup (map fst (d_blocks d)) ->
      Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb m d) s
        (fun r s' ms' => Q r s' ms' /\ gz_refile_facts d (snd r) i g (gres (fst r)) n) ms.

  

  Definition zliftS_refile_nowf_stmt : Prop :=
    forall (segs : list Segment) A garb (m : GH -> SM zgS A) (gres : A -> GzStateS.gzst) (R : A -> list N -> Prop)
           (n j : Z) (d : DS) (i : N) (g : GzStateS.gzst) (s : St) (Q : A * DS -> St -> machine_state -> Prop)
           (ms : machine_state),
      GzRunNoWf.gz_runL_nowf n j garb m (GzStateS.gz_blks g) R ->
      (forall a kept, R a kept -> Permutation (GzStateS.gz_blks (gres a)) kept) ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
      List.NoDup (map fst (d_blocks d)) ->
      Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb m d) s
        (fun r s' ms' => Q r s' ms' /\ gz_refile_facts d (snd r) i g (gres (fst r)) n) ms.

  

  Definition gz_lkeep (d d' : DS) (LBL LBL' : list block) : Prop :=
    forall x e k, blk_lookup x (d_blocks d) = Some e -> blk_lookup x (d_blocks d') = Some e ->
      LibBlkMap.bmap (d_blocks d) LBL x = Some k -> In k LBL'.

   
  Definition refile_lbl_stmt : Prop :=
    forall (d d' : DS) (F : list N) (nb : list (N * (bptr * Z))) (LBL LBL' : list block),
      d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) ->
      LibBlkMap.lbl_rel (d_blocks d) LBL -> LibBlkMap.lbl_rel (d_blocks d') LBL' ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) -> List.NoDup (map blk_id LBL') ->
      gz_lkeep d d' LBL LBL' ->
      exists NL, LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL /\ LibBlkMap.lbl_rel nb NL.

   
  Definition zliftS_tbl_T_stmt : Prop :=
    forall (segs : list Segment) A garb (m : GH -> SM zgS A) (d : DS) (T X : list (N * (bptr * Z))) (a : A) (g : zgS)
           (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      ZcLift.frees_ok (rev (gs_log g)) (map fst T) ->
      d_blocks d = T ++ X ->
      implM segs (zliftS dmalloc dfree garb m (sd_blocks d T)) s
        (fun r s' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ X)) s' ms') ms ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms.
End ZliftSRefile.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.

 
 
 
#[local] Abbreviation BL := (list (N * (bptr * Z))).

Lemma rf_lookup_app_notin : forall b (T X : BL), ~ In b (map fst T) -> blk_lookup b (T ++ X) = blk_lookup b X.
Proof.
  intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|].
  apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma rf_lookup_app_in : forall b (T X : BL), In b (map fst T) -> blk_lookup b (T ++ X) = blk_lookup b T.
Proof.
  intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec b' b) as [->|NE]; [reflexivity|].
  destruct H as [H|H]; [exfalso; exact (NE H)| exact (IH H)].
Qed.

Lemma rf_remove_app_notin : forall b (T X : BL), ~ In b (map fst T) -> blk_remove b (T ++ X) = T ++ blk_remove b X.
Proof.
  intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|].
  rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.

Lemma rf_remove_app_in : forall b (T X : BL), In b (map fst T) -> blk_remove b (T ++ X) = blk_remove b T ++ X.
Proof.
  intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec b' b) as [->|NE]; [reflexivity|].
  destruct H as [H|H]; [exfalso; exact (NE H)| rewrite (IH H); reflexivity].
Qed.

Lemma rf_lookup_notin : forall b (l : BL), ~ In b (map fst l) -> blk_lookup b l = None.
Proof.
  intros b l. induction l as [|[b' pq] l IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|].
  apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma rf_lookup_in_ex : forall b (l : BL), In b (map fst l) -> exists pq, blk_lookup b l = Some pq.
Proof.
  intros b l. induction l as [|[b' pq] l IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exists pq; reflexivity|].
  destruct H as [H|H]; [exfalso; exact (NE H)| exact (IH H)].
Qed.

Lemma rf_lookup_of_in : forall (l : BL) x e, List.NoDup (map fst l) -> In (x, e) l -> blk_lookup x l = Some e.
Proof.
  intros l. induction l as [|[b' pq] l IH]; intros x e ND Hin; [destruct Hin|].
  cbn in ND |- *. inversion ND as [|b0 l0 NI ND' E0]; subst.
  destruct Hin as [E|Hin].
  - injection E as <- <-. rewrite N.eqb_refl. reflexivity.
  - destruct (N.eqb_spec b' x) as [->|NE].
    + exfalso. apply NI. apply (in_map fst) in Hin. exact Hin.
    + exact (IH x e ND' Hin).
Qed.

Lemma rf_remove_perm : forall b (l : BL), In b (map fst l) -> Permutation (map fst l) (b :: map fst (blk_remove b l)).
Proof.
  intros b l. induction l as [|[b' pq] l IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec b' b) as [->|NE]; [apply Permutation_refl|].
  destruct H as [H|H]; [exfalso; exact (NE H)|]. cbn.
  apply (Permutation_trans (l' := b' :: b :: map fst (blk_remove b l))); [apply perm_skip; exact (IH H)| apply perm_swap].
Qed.

Lemma rf_remove_in : forall b x (l : BL), In x (map fst (blk_remove b l)) -> In x (map fst l).
Proof.
  intros b x l. induction l as [|[b' pq] l IH]; cbn; intros H; [exact H|].
  destruct (b' =? b)%N; [right; exact H|]. cbn in H. destruct H as [H|H]; [left; exact H| right; exact (IH H)].
Qed.

Lemma rf_remove_nodup : forall b (l : BL), List.NoDup (map fst l) -> List.NoDup (map fst (blk_remove b l)).
Proof. intros b l ND. rewrite <- LibBlkMap.brem_remove. exact (LibBlkMap.NoDup_brem b l ND). Qed.

Lemma rf_remove_rem1 : forall b (l : BL), map fst (blk_remove b l) = GzRunS.gz_rem1 b (map fst l).
Proof.
  intros b l. induction l as [|[b' pq] l IH]; cbn; [reflexivity|].
  destruct (b' =? b)%N; [reflexivity| cbn; rewrite IH; reflexivity].
Qed.

Lemma rf_brems_snoc : forall F b (bl : BL), LibBlkMap.brems (F ++ [b]) bl = LibBlkMap.brem b (LibBlkMap.brems F bl).
Proof. induction F as [|b0 F IH]; intros b bl; cbn; [reflexivity| apply IH]. Qed.

Lemma rf_brems_in : forall F x (bl : BL), In x (map fst (LibBlkMap.brems F bl)) -> In x (map fst bl).
Proof.
  induction F as [|b F IH]; intros x bl H; cbn in H; [exact H|].
  apply IH in H. rewrite LibBlkMap.brem_remove in H. exact (rf_remove_in b x bl H).
Qed.

Lemma rf_brems_nodup : forall F (bl : BL), List.NoDup (map fst bl) -> List.NoDup (map fst (LibBlkMap.brems F bl)).
Proof. induction F as [|b F IH]; intros bl ND; cbn; [exact ND| apply IH; exact (LibBlkMap.NoDup_brem b bl ND)]. Qed.

 
Lemma rf_rem1_app_in : forall b (l1 l2 : list N), In b l1 -> GzRunS.gz_rem1 b (l1 ++ l2) = GzRunS.gz_rem1 b l1 ++ l2.
Proof.
  intros b l1 l2. induction l1 as [|x l1 IH]; cbn; intros H; [destruct H|].
  destruct (N.eqb_spec x b) as [->|NE]; [reflexivity|].
  destruct H as [H|H]; [exfalso; exact (NE H)| rewrite (IH H); reflexivity].
Qed.

Lemma rf_rem1_app_notin : forall b (l1 l2 : list N), ~ In b l1 -> GzRunS.gz_rem1 b (l1 ++ l2) = l1 ++ GzRunS.gz_rem1 b l2.
Proof.
  intros b l1 l2. induction l1 as [|x l1 IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec x b) as [->|NE]; [exfalso; apply H; left; reflexivity|].
  rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.

Lemma rf_nodup_app : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  intros l1 l2. induction l1 as [|x l1 IH]; cbn; intros N1 N2 D; [exact N2|].
  inversion N1 as [|x0 l0 NI N1' E0]; subst. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (NI Hin)| exact (D x (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros y Hy. exact (D y (or_intror Hy)).
Qed.

Lemma rf_nodup_app_disj : forall (l1 l2 : list N) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros l1 l2. induction l1 as [|y l1 IH]; cbn; intros x ND Hx; [destruct Hx|].
  inversion ND as [|y0 l0 NI ND' E0]; subst.
  destruct Hx as [<-|Hx]; [intros Hin; apply NI; apply in_or_app; right; exact Hin| exact (IH x ND' Hx)].
Qed.

 
Lemma rf_nodup_map_inj : forall {X Y : Type} (f : X -> Y) (l : list X) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros X Y f l. induction l as [|z l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|z0 l0 NI ND' E0]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

 
Lemma rf_nth_split : forall {A : Type} (P : A -> Prop) (i : N) (l : list A) (d x : A),
  P (nthN i l d) -> ~ P d -> exists pre suf, l = pre ++ nthN i l d :: suf /\ set_nthN i l x = pre ++ x :: suf.
Proof.
  intros A P i l. revert i. induction l as [|y l IH]; intros i d x HP HD; cbn in HP |- *; [exfalso; exact (HD HP)|].
  destruct (i =? 0)%N.
  - exists [], l. split; reflexivity.
  - destruct (IH (N.pred i) d x HP HD) as (pre & suf & E1 & E2). exists (y :: pre), suf.
    split; [cbn; f_equal; exact E1| cbn; f_equal; exact E2].
Qed.

 
 
 
Lemma rf_lbl_rel_app_inv : forall (a b : BL) L, LibBlkMap.lbl_rel (a ++ b) L ->
  exists A B, L = A ++ B /\ LibBlkMap.lbl_rel a A /\ LibBlkMap.lbl_rel b B.
Proof.
  induction a as [|[i [p n]] a IH]; intros b L H.
  - exists [], L. split; [reflexivity| split; [exact I| exact H]].
  - destruct L as [|k L]; cbn in H; [contradiction|]. destruct H as (E1 & E2 & H).
    destruct (IH b L H) as (A & B & -> & HA & HB). exists (k :: A), B.
    split; [reflexivity|]. split; [cbn; split; [exact E1| split; [exact E2| exact HA]]| exact HB].
Qed.

Lemma rf_lbl_rel_listed_eq : forall (X : BL) R K (L' : list block), LibBlkMap.lbl_rel X R -> LibBlkMap.lbl_rel X K ->
  incl R L' -> incl K L' -> List.NoDup (map blk_id L') -> R = K.
Proof.
  induction X as [|[i [p n]] X IH]; intros R K L' HR HK IR IK ND.
  - rewrite (LibBlkMap.lbl_rel_nil_inv R HR), (LibBlkMap.lbl_rel_nil_inv K HK). reflexivity.
  - destruct R as [|r R]; [cbn in HR; contradiction|]. destruct K as [|k K]; [cbn in HK; contradiction|].
    cbn in HR, HK. destruct HR as (Er & _ & HR). destruct HK as (Ek & _ & HK).
    assert (E : r = k).
    { apply (rf_nodup_map_inj blk_id L' r k ND); [apply IR; left; reflexivity| apply IK; left; reflexivity| congruence]. }
    subst k. f_equal. apply (IH R K L' HR HK); [| |exact ND].
    + intros x Hx. apply IR. right. exact Hx.
    + intros x Hx. apply IK. right. exact Hx.
Qed.

Lemma rf_combine_rem_incl : forall b (bl : BL) (LBL : list block), LibBlkMap.lbl_rel bl LBL ->
  incl (combine (blk_remove b bl) (LibBlkMap.lrem b bl LBL)) (combine bl LBL).
Proof.
  intros b bl. induction bl as [|[i [p n]] bl IH]; intros [|k LBL] H; cbn in H |- *; try contradiction.
  - intros x Hx. exact Hx.
  - destruct (i =? b)%N.
    + intros x Hx. right. exact Hx.
    + cbn. intros x [Hx|Hx]; [left; exact Hx| right; exact (IH LBL (proj2 (proj2 H)) x Hx)].
Qed.

Lemma rf_combine_rems_incl : forall F (bl : BL) (LBL : list block), LibBlkMap.lbl_rel bl LBL ->
  incl (combine (LibBlkMap.brems F bl) (LibBlkMap.lrems F bl LBL)) (combine bl LBL).
Proof.
  induction F as [|b F IH]; intros bl LBL H; cbn [LibBlkMap.brems LibBlkMap.lrems]; [intros x Hx; exact Hx|].
  intros x Hx. apply (IH (LibBlkMap.brem b bl) (LibBlkMap.lrem b bl LBL) (LibBlkMap.lrem_brem_rel b bl LBL H)) in Hx.
  rewrite LibBlkMap.brem_remove in Hx. exact (rf_combine_rem_incl b bl LBL H x Hx).
Qed.

Lemma rf_in_combine_r_ex : forall {X Y : Type} (A : list X) (L : list Y) k, length A = length L -> In k L ->
  exists a, In (a, k) (combine A L).
Proof.
  intros X Y A. induction A as [|a A IH]; intros [|y L] k E Hk; cbn in E, Hk |- *; try discriminate; try contradiction.
  destruct Hk as [<-|Hk]; [exists a; left; reflexivity|].
  destruct (IH L k (eq_add_S _ _ E) Hk) as [a' Ha']. exists a'. right. exact Ha'.
Qed.

Lemma rf_bmap_lookup_of_in : forall (bl : BL) (LBL : list block) x e k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  In ((x, e), k) (combine bl LBL) -> LibBlkMap.bmap bl LBL x = Some k /\ blk_lookup x bl = Some e.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|k0 LBL] x e k H ND Hin; cbn in H, ND, Hin |- *; try contradiction.
  inversion ND as [|i0 l0 NI ND' E0]; subst.
  destruct Hin as [E|Hin].
  - injection E as <- <- <-. rewrite N.eqb_refl. split; reflexivity.
  - assert (NE : i <> x).
    { intros <-. apply NI. apply in_combine_l in Hin. apply (in_map fst) in Hin. exact Hin. }
    apply N.eqb_neq in NE. rewrite NE. destruct H as (_ & _ & H). exact (IH LBL x e k H ND' Hin).
Qed.

Section ZliftSRefileB.
  Context {St : Type}.
  Variable dmalloc : Z -> Monad.M St (option bptr).
  Variable dfree : bptr -> Monad.M St unit.

  Lemma refile_lbl : @refile_lbl_stmt.
  Proof.
    intros d d' F nb LBL LBL' EB HR HR' ND ND' NDL KEEP.
    rewrite EB in HR', ND'.
    destruct (rf_lbl_rel_app_inv nb (LibBlkMap.brems F (d_blocks d)) LBL' HR') as (NL & R & -> & HNL & HRR).
    exists NL. split; [|exact HNL]. f_equal.
    pose proof (LibBlkMap.lbl_rel_rems F (d_blocks d) LBL HR) as HRK.
    apply (rf_lbl_rel_listed_eq (LibBlkMap.brems F (d_blocks d)) R (LibBlkMap.lrems F (d_blocks d) LBL) (NL ++ R)
             HRR HRK); [intros x Hx; apply in_or_app; right; exact Hx| |exact NDL].
    intros k Hk.
    pose proof (LibBlkMap.lbl_rel_length _ _ HRK) as LK.
    destruct (rf_in_combine_r_ex (LibBlkMap.brems F (d_blocks d)) (LibBlkMap.lrems F (d_blocks d) LBL) k (eq_sym LK) Hk)
      as [[x e] Hxe].
    pose proof (rf_combine_rems_incl F (d_blocks d) LBL HR _ Hxe) as Hxe0.
    destruct (rf_bmap_lookup_of_in (d_blocks d) LBL x e k HR ND Hxe0) as [Hbm Hlk].
    apply (KEEP x e k Hlk); [|exact Hbm].
    rewrite EB. apply rf_lookup_of_in; [exact ND'|]. apply in_or_app. right. exact (in_combine_l _ _ _ _ Hxe).
  Qed.

   
   
   
  Lemma zliftS_tbl_T : @zliftS_tbl_T_stmt St dmalloc dfree.
  Proof.
    intros segs A garb m d T X a g s Q ms E HF ED H.
    assert (E0 : m (hooksS garb) (gs0 (sd_blocks d T)) = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m (sd_blocks d T) a g s _ ms E0)) in H.
    apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m d a g s Q ms E)).
    rewrite <- (ZcLift.sd_blocks_self d) at 1. rewrite ED.
    apply (ZcLift.replayD_tbl segs dmalloc dfree (rev (gs_log g)) T X
             (fun _ => bindD (modifyD (ZliftSKitP.zexit g)) (fun _ => retD a)) d s Q ms HF).
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' ms' _ H'.
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
    replace (ZliftSKitP.zexit g (sd_blocks D' (d_blocks D' ++ X)))
      with (sd_blocks (ZliftSKitP.zexit g D') (d_blocks (ZliftSKitP.zexit g D') ++ X)) by (destruct D'; reflexivity).
    exact H'.
  Qed.
End ZliftSRefileB.

 
 
 
Lemma rf_kept_nil : forall live, GzRunS.gz_kept live [] = live.
Proof. reflexivity. Qed.
Lemma rf_kept_ZF : forall live b es, GzRunS.gz_kept live (ZHooksD.ZF b :: es) = GzRunS.gz_kept (GzRunS.gz_rem1 b live) es.
Proof. reflexivity. Qed.

Lemma rf_m32_small : forall x, 0 <= x < 4294967296 -> DslBytes.m32 x = x.
Proof. intros x H. rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. exact H. Qed.

Section ZliftSRefileA.
  Context {St : Type}.
  Variable dmalloc : Z -> Monad.M St (option bptr).
  Variable dfree : bptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate bptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

  

  Definition rf_post (bl0 : BL) (own others : list N) (t0 B : Z) (live : list N) (es : list ZHooksD.zev) (D : DS)
      (_ : unit) (D' : DS) : Prop :=
    d_h D' = d_h D /\
    exists (F : list N) (nb : BL) (rest : list N), Permutation own (F ++ rest)
      /\ Permutation (map fst (LibBlkMap.brems F bl0)) (rest ++ others)
      /\ List.NoDup (map fst nb) /\ (forall x, In x (map fst nb) -> t0 <= Z.of_N x < B)
      /\ d_blocks D' = nb ++ LibBlkMap.brems F bl0
      /\ Permutation (GzRunS.gz_kept live es) (map fst nb ++ rest).

  Lemma rf_replay : forall (bl0 : BL) (own others : list N) (t0 B : Z),
    List.NoDup (map fst bl0) -> Forall (fun x => Z.of_N (fst x) < t0) bl0 -> 0 <= t0 -> B <= 2^32 ->
    (forall x, In x own -> Z.of_N x < t0) -> (forall x, In x own -> ~ In x others) ->
    forall (es : list ZHooksD.zev) (t : Z) (k : nat) (granted F : list N) (nb : BL) (rest live : list N) (D : DS),
    Permutation own (F ++ rest) ->
    Permutation (map fst (LibBlkMap.brems F bl0)) (rest ++ others) ->
    List.NoDup (map fst nb) -> (forall x, In x (map fst nb) -> In x granted) ->
    (forall x, In x granted -> t0 <= Z.of_N x < t0 + Z.of_nat k) ->
    ((0 < GzRunS.gz_ntick es)%nat -> t = t0 + Z.of_nat k) ->
    t0 + Z.of_nat k + Z.of_nat (GzRunS.gz_ntick es) <= B ->
    d_blocks D = nb ++ LibBlkMap.brems F bl0 ->
    Permutation live (map fst nb ++ rest) ->
    GzRunS.gz_events_ok t own granted es ->
    ZcLift.mleaves (rf_post bl0 own others t0 B live es D) (replayD dmalloc dfree es) D.
  Proof.
    intros bl0 own others t0 B ND0 LT0 T0 B32 OWNLT DISJ.
    assert (B32' : B <= 4294967296) by exact B32.
    induction es as [|e es IH]; intros t k granted F nb rest live D P1 P2 NDN NG GR TK TB ED PL EV.
    -  
      cbn [replayD]. unfold ret. apply ZcLift.mleaves_retD. unfold rf_post. split; [reflexivity|].
      exists F, nb, rest. rewrite rf_kept_nil. cbn [GzRunS.gz_ntick] in TB.
      split; [exact P1|]. split; [exact P2|]. split; [exact NDN|]. split; [|split; [exact ED| exact PL]].
      intros x Hx. pose proof (GR x (NG x Hx)). lia.
    - destruct e as [b req|tk|b]; cbn [replayD]; cbn [GzRunS.gz_events_ok] in EV.
      +  
        destruct EV as [Eb EV]. cbn [GzRunS.gz_ntick] in TK, TB.
        assert (Et : t = t0 + Z.of_nat k) by (apply TK; lia).
        assert (Ebz : Z.of_N b = t) by (rewrite Eb; apply Z2N.id; lia).
        assert (Fresh : ~ In b (map fst nb)) by (intros Hin; pose proof (GR b (NG b Hin)); lia).
        eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        unfold modify.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D ((b, (p, req)) :: d_blocks D)); reflexivity|].
        intros _ d'' ->.
        eapply ZcLift.mleaves_mono.
        * apply (IH (DslBytes.m32 (t + 1)) (S k) (b :: granted) F ((b, (p, req)) :: nb) rest (live ++ [b])); try assumption.
          -- cbn. constructor; [exact Fresh| exact NDN].
          -- intros x [<-|Hx]; [left; reflexivity| right; exact (NG x Hx)].
          -- intros x [<-|Hx]; [rewrite Ebz; lia| pose proof (GR x Hx); lia].
          -- intros Hpos. rewrite Et. rewrite rf_m32_small by lia. lia.
          -- lia.
          -- rewrite ZcLift.d_blocks_sdb, ED. reflexivity.
          -- cbn. apply (Permutation_trans (l' := b :: live)); [apply Permutation_sym, Permutation_cons_append| apply perm_skip; exact PL].
        * intros u D3 HX. unfold rf_post in HX |- *. destruct HX as [Eh HX].
          split; [rewrite Eh; destruct D; reflexivity| exact HX].
      +  
        destruct EV as [Ei EV]. cbn [GzRunS.gz_ntick] in TK, TB.
        assert (Et : t = t0 + Z.of_nat k) by (apply TK; lia).
        eapply ZcLift.mleaves_mono.
        * apply (IH (DslBytes.m32 (t + 1)) (S k) granted F nb rest live D); try assumption.
          -- intros x Hx. pose proof (GR x Hx). lia.
          -- intros Hpos. rewrite Et. rewrite rf_m32_small by lia. lia.
          -- lia.
        * intros u D3 HX. exact HX.
      +  
        destruct EV as [Hb EV]. cbn [GzRunS.gz_ntick] in TK, TB.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = D /\ d2 = D); split; reflexivity|].
        intros d1 d2 [-> ->]. cbv beta. rewrite ED.
        destruct (in_dec N.eq_dec b (map fst nb)) as [Hn|Hn].
        *  
          rewrite (rf_lookup_app_in b nb _ Hn). destruct (rf_lookup_in_ex b nb Hn) as [[p n0] Ep]. rewrite Ep.
          cbv beta iota.
          eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          unfold modify.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D (blk_remove b (d_blocks D))); reflexivity|].
          intros _ d'' ->.
          eapply ZcLift.mleaves_mono.
          -- apply (IH t k granted F (blk_remove b nb) rest (GzRunS.gz_rem1 b live)); try assumption.
             ++ apply rf_remove_nodup. exact NDN.
             ++ intros x Hx. apply NG. exact (rf_remove_in b x nb Hx).
             ++ rewrite ZcLift.d_blocks_sdb, ED. apply rf_remove_app_in. exact Hn.
             ++ rewrite rf_remove_rem1. rewrite <- rf_rem1_app_in by exact Hn.
                apply GzRunFacts.gz_rem1_perm_cong. exact PL.
          -- intros u D3 HX. unfold rf_post in HX |- *. destruct HX as [Eh HX].
             split; [rewrite Eh; destruct D; reflexivity| exact HX].
        * destruct (in_dec N.eq_dec b rest) as [Hr|Hr].
          --  
             assert (HbX : In b (map fst (LibBlkMap.brems F bl0))).
             { apply (Permutation_in _ (Permutation_sym P2)). apply in_or_app. left. exact Hr. }
             rewrite (rf_lookup_app_notin b nb _ Hn). destruct (rf_lookup_in_ex b _ HbX) as [[p n0] Ep]. rewrite Ep.
             cbv beta iota.
             eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
             unfold modify.
             eapply ZcLift.mleaves_bindD;
               [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D (blk_remove b (d_blocks D))); reflexivity|].
             intros _ d'' ->.
             eapply ZcLift.mleaves_mono.
             ++ apply (IH t k granted (F ++ [b]) nb (GzRunS.gz_rem1 b rest) (GzRunS.gz_rem1 b live)); try assumption.
                ** apply (Permutation_trans P1). rewrite <- app_assoc. apply Permutation_app_head. cbn.
                   apply GzRunFacts.gz_rem1_perm. exact Hr.
                ** rewrite rf_brems_snoc, LibBlkMap.brem_remove.
                   apply Permutation_cons_inv with (a := b).
                   apply (Permutation_trans (Permutation_sym (rf_remove_perm b _ HbX))).
                   apply (Permutation_trans P2).
                   apply (Permutation_trans (l' := (b :: GzRunS.gz_rem1 b rest) ++ others));
                     [apply Permutation_app_tail; apply GzRunFacts.gz_rem1_perm; exact Hr| apply Permutation_refl].
                ** rewrite ZcLift.d_blocks_sdb, ED. rewrite (rf_remove_app_notin b nb _ Hn).
                   rewrite rf_brems_snoc, LibBlkMap.brem_remove. reflexivity.
                ** rewrite <- rf_rem1_app_notin by exact Hn. apply GzRunFacts.gz_rem1_perm_cong. exact PL.
             ++ intros u D3 HX. unfold rf_post in HX |- *. destruct HX as [Eh HX].
                split; [rewrite Eh; destruct D; reflexivity| exact HX].
          --  
             assert (HbX : ~ In b (map fst (LibBlkMap.brems F bl0))).
             { intros HbX. pose proof HbX as HbX0. apply (Permutation_in _ P2) in HbX. apply in_app_or in HbX.
               destruct HbX as [HbX|HbX]; [exact (Hr HbX)|].
               destruct Hb as [Hb|Hb]; [exact (DISJ b Hb HbX)|].
               pose proof (GR b Hb) as G1.
               apply rf_brems_in in HbX0. apply in_map_iff in HbX0. destruct HbX0 as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
               rewrite Forall_forall in LT0. pose proof (LT0 _ Hy) as G2. cbn in G2. lia. }
             rewrite (rf_lookup_app_notin b nb _ Hn), (rf_lookup_notin b _ HbX). cbv beta iota.
             assert (Hl : ~ In b live).
             { intros Hl. apply (Permutation_in _ PL) in Hl. apply in_app_or in Hl. destruct Hl as [Hl|Hl]; contradiction. }
             eapply ZcLift.mleaves_mono.
             ++ apply (IH t k granted F nb rest live D); assumption.
             ++ intros u D3 HX. unfold rf_post in HX |- *. rewrite rf_kept_ZF, (GzRunFacts.gz_rem1_notin b live Hl). exact HX.
  Qed.

   
  Lemma rf_core : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (gres : A -> GzStateS.gzst)
      (R : A -> list N -> Prop) (n : Z) (d : DS) (i : N) (g : GzStateS.gzst) (s : St)
      (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS) (es : list ZHooksD.zev),
    m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
    GzRunS.gz_events_ok (d_alloc_n d) (GzStateS.gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
    (forall a kept, R a kept -> Permutation (GzStateS.gz_blks (gres a)) kept) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
    List.NoDup (map fst (d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
    implM segs (zliftS dmalloc dfree garb m d) s
      (fun r s' ms' => Q r s' ms' /\ gz_refile_facts d (snd r) i g (gres (fst r)) n) ms.
  Proof.
    intros segs A garb m gres R n d i g s Q ms a gh' es E EL EV EN HR HRP Hslot HP ND LT T0 TR H.
    destruct (rf_nth_split (fun e => h_p e = Some (ZO_gz g)) i (d_h d) h_empty
                {| h_kind := K_GZ; h_p := Some (ZO_gz (gres a)); h_n := h_n (nthN i (d_h d) h_empty) |} Hslot
                ltac:(cbn; discriminate)) as (hpre & hsuf & Eh & Es).
    pose (others := LibInvD.slots_blks hpre ++ LibInvD.slots_blks hsuf).
    assert (Pown : Permutation (map fst (d_blocks d)) (GzStateS.gz_blks g ++ others)).
    { apply (Permutation_trans HP). rewrite Eh at 1. unfold others, LibInvD.slots_blks. rewrite flat_map_app.
      cbn [flat_map]. rewrite Hslot. cbn [LibInvD.obj_blks]. apply Permutation_app_swap_app. }
    assert (NDG : forall x, In x (GzStateS.gz_blks g) -> ~ In x others).
    { intros x Hx. apply (rf_nodup_app_disj (GzStateS.gz_blks g) others x); [|exact Hx].
      exact (Permutation_NoDup Pown ND). }
    assert (OWNLT : forall x, In x (GzStateS.gz_blks g) -> Z.of_N x < d_alloc_n d).
    { intros x Hx.
      assert (Hb0 : In x (map fst (d_blocks d))).
      { apply (Permutation_in _ (Permutation_sym Pown)). apply in_or_app. left. exact Hx. }
      apply in_map_iff in Hb0. destruct Hb0 as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
      rewrite Forall_forall in LT. exact (LT _ Hy). }
    assert (LV : ZcLift.mleaves (rf_post (d_blocks d) (GzStateS.gz_blks g) others (d_alloc_n d) (d_alloc_n d + n)
                                   (GzStateS.gz_blks g) es d) (replayD dmalloc dfree es) d).
    { apply (rf_replay (d_blocks d) (GzStateS.gz_blks g) others (d_alloc_n d) (d_alloc_n d + n) ND LT T0 TR OWNLT NDG
               es (d_alloc_n d) 0%nat [] [] [] (GzStateS.gz_blks g) (GzStateS.gz_blks g) d).
      - apply Permutation_refl.
      - exact Pown.
      - constructor.
      - intros x [].
      - intros x [].
      - intros _. lia.
      - lia.
      - reflexivity.
      - apply Permutation_refl.
      - exact EV. }
    apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m d a gh' s _ ms E)).
    apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m d a gh' s Q ms E)) in H.
    rewrite EL, rev_involutive in H |- *.
    eapply ZcLift.implMD_bind_contP; [exact LV| exact H|].
    intros u D' s' ms' HPOST H'.
    unfold rf_post in HPOST. destruct HPOST as [EhD (F & nb & rest & P1 & P2 & NDN & FR & EB & PK)].
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
    change (evt segs (Q (a, ZliftSKitP.zexit gh' D') s') ms') in H'.
    change (evt segs (fun ms0 => Q (a, ZliftSKitP.zexit gh' D') s' ms0
                                 /\ gz_refile_facts d (ZliftSKitP.zexit gh' D') i g (gres a) n) ms').
    eapply evt_mono; [exact H'|]. intros ms0 HQ. split; [exact HQ|].
    assert (EB' : d_blocks (ZliftSKitP.zexit gh' D') = d_blocks D') by reflexivity.
    assert (EH' : d_h (ZliftSKitP.zexit gh' D') = d_h D') by reflexivity.
    assert (GP : Permutation (GzStateS.gz_blks (gres a)) (map fst nb ++ rest)) by exact (Permutation_trans (HRP a _ HR) PK).
    unfold gz_refile_facts. exists F, nb. rewrite EB', EH', EB.
    split; [intros x Hx; apply (Permutation_in _ (Permutation_sym P1)); apply in_or_app; left; exact Hx|].
    split; [reflexivity|].
    split; [exact EhD|].
    split.
    { unfold gz_refile_h. rewrite Es. rewrite map_app.
      unfold others, LibInvD.slots_blks in P2. unfold LibInvD.slots_blks. rewrite flat_map_app.
      cbn [flat_map LibInvD.obj_blks h_p].
      apply (Permutation_trans (l' := map fst nb ++ (rest ++ (flat_map (fun e => LibInvD.obj_blks (h_p e)) hpre
                                                               ++ flat_map (fun e => LibInvD.obj_blks (h_p e)) hsuf))));
        [apply Permutation_app_head; exact P2|].
      rewrite app_assoc.
      apply (Permutation_trans (l' := flat_map (fun e => LibInvD.obj_blks (h_p e)) hpre ++ (map fst nb ++ rest)
                                        ++ flat_map (fun e => LibInvD.obj_blks (h_p e)) hsuf));
        [apply Permutation_app_swap_app|].
      apply Permutation_app_head. apply Permutation_app_tail. apply Permutation_sym. exact GP. }
    split.
    { rewrite map_app. apply rf_nodup_app; [exact NDN| apply rf_brems_nodup; exact ND|].
      intros x Hx Hx'. pose proof (FR x Hx) as G1. apply rf_brems_in in Hx'.
      apply in_map_iff in Hx'. destruct Hx' as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
      rewrite Forall_forall in LT. pose proof (LT _ Hy) as G2. cbn in G2. lia. }
    exact FR.
  Qed.

   
  Lemma zliftS_refile : @zliftS_refile_stmt St dmalloc dfree.
  Proof.
    intros segs A garb m gres R n j d i g s Q ms HRUN HRP SW Hslot HP ND LT T0 TR H.
    destruct (HRUN (gs0 d) SW) as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _ & _ & _ & HR).
    cbn [gs_log gs0] in EL. rewrite app_nil_r in EL.
    exact (rf_core segs A garb m gres R n d i g s Q ms a gh' es E EL EV EN HR HRP Hslot HP ND LT T0 TR H).
  Qed.

   
  Lemma zliftS_refile_nowf : @zliftS_refile_nowf_stmt St dmalloc dfree.
  Proof.
    intros segs A garb m gres R n j d i g s Q ms HRUN HRP Hslot HP ND LT T0 TR H.
    destruct (HRUN (gs0 d)) as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _ & _ & HR).
    cbn [gs_log gs0] in EL. rewrite app_nil_r in EL.
    exact (rf_core segs A garb m gres R n d i g s Q ms a gh' es E EL EV EN HR HRP Hslot HP ND LT T0 TR H).
  Qed.
End ZliftSRefileA.
