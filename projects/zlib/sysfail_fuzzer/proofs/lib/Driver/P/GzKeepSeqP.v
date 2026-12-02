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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzRunS GzRunFacts LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSRefileP GzCallP.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation BLs := (list (N * (bptr * Z))).

 
Definition gz_oldkeep (d d' : DS) : Prop :=
  forall (x : N) (e : bptr * Z), Z.of_N x < d_alloc_n d ->
    blk_lookup x (d_blocks d') = Some e -> blk_lookup x (d_blocks d) = Some e.

 
Lemma lookup_some_in_k : forall (bl : BLs) x e, blk_lookup x bl = Some e -> In x (map fst bl).
Proof.
  induction bl as [|[b pq] bl IH]; intros x e H; cbn in H |- *; [discriminate H|].
  destruct (N.eqb_spec b x) as [->|NE]; [left; reflexivity| right; exact (IH x e H)].
Qed.

Lemma lookup_some_mem_k : forall (bl : BLs) x e, blk_lookup x bl = Some e -> In (x, e) bl.
Proof.
  induction bl as [|[b pq] bl IH]; intros x e H; cbn in H |- *; [discriminate H|].
  destruct (N.eqb_spec b x) as [->|NE]; [injection H as ->; left; reflexivity| right; exact (IH x e H)].
Qed.

Lemma lookup_remove_ne_k : forall b x (bl : BLs), x <> b -> blk_lookup x (blk_remove b bl) = blk_lookup x bl.
Proof.
  intros b x bl NE. induction bl as [|[b' pq] bl IH]; cbn; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NEb].
  - destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (b' =? x)%N; [reflexivity| exact IH].
Qed.

Lemma lookup_remove_same_k : forall b (bl : BLs), List.NoDup (map fst bl) -> blk_lookup b (blk_remove b bl) = None.
Proof.
  intros b bl. induction bl as [|[b' pq] bl IH]; intros ND; cbn; [reflexivity|].
  cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct (N.eqb_spec b' b) as [->|NEb].
  - apply ZliftSRefileP.rf_lookup_notin. exact NI.
  - cbn. destruct (N.eqb_spec b' b) as [E|_]; [exfalso; exact (NEb E)| exact (IH ND)].
Qed.

Lemma lookup_brems_some_k : forall F (bl : BLs) x e, List.NoDup (map fst bl) ->
  blk_lookup x (LibBlkMap.brems F bl) = Some e -> blk_lookup x bl = Some e.
Proof.
  induction F as [|b F IH]; intros bl x e ND H; cbn [LibBlkMap.brems] in H; [exact H|].
  rewrite LibBlkMap.brem_remove in H.
  pose proof (IH (blk_remove b bl) x e (ZliftSRefileP.rf_remove_nodup b bl ND) H) as H1.
  destruct (N.eq_dec x b) as [->|NE].
  - rewrite (lookup_remove_same_k b bl ND) in H1. discriminate H1.
  - rewrite (lookup_remove_ne_k b x bl NE) in H1. exact H1.
Qed.

 
Lemma perm_split_incl_k : forall (a l : list N), List.NoDup a -> List.NoDup l -> incl a l ->
  exists b, Permutation l (a ++ b).
Proof.
  induction a as [|x a IH]; intros l NDa NDl INC; [exists l; apply Permutation_refl|].
  apply NoDup_cons_iff in NDa. destruct NDa as [NIx NDa].
  assert (Hx : In x l) by (apply INC; left; reflexivity).
  destruct (in_split x l Hx) as (l1 & l2 & El). subst l.
  assert (ND12 : List.NoDup (l1 ++ l2)) by exact (NoDup_remove_1 l1 l2 x NDl).
  assert (INC' : incl a (l1 ++ l2)).
  { intros y Hy. assert (Hy' : In y (l1 ++ x :: l2)) by (apply INC; right; exact Hy).
    apply in_app_or in Hy'. apply in_or_app. destruct Hy' as [H|[H|H]]; [left; exact H| | right; exact H].
    subst y. exfalso. exact (NIx Hy). }
  destruct (IH (l1 ++ l2) NDa ND12 INC') as (b & Pb).
  exists b. apply (Permutation_trans (Permutation_sym (Permutation_middle l1 l2 x))). cbn. apply perm_skip. exact Pb.
Qed.

 
Section OldKeep.
  Context {St : Type}.
  Variable dmalloc : Z -> Monad.M St (option bptr).
  Variable dfree : bptr -> Monad.M St unit.
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Lemma zliftS_oldkeep_core : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n : Z) (d : DS) (own : list N)
      (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS)
      (es : list ZHooksD.zev),
    m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    List.NoDup own -> incl own (map fst (d_blocks d)) ->
    List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
    implM segs (zliftS dmalloc dfree garb m d) s (fun r s' ms' => Q r s' ms' /\ gz_oldkeep d (snd r)) ms.
  Proof.
    intros segs A garb m n d own s Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H.
    destruct (perm_split_incl_k own (map fst (d_blocks d)) NDO ND INC) as (others & Pown).
    assert (NDG : forall x, In x own -> ~ In x others).
    { intros x Hx. apply (ZliftSRefileP.rf_nodup_app_disj own others x); [|exact Hx].
      exact (Permutation_NoDup Pown ND). }
    assert (OWNLT : forall x, In x own -> Z.of_N x < d_alloc_n d).
    { intros x Hx. pose proof (INC x Hx) as Hb0.
      apply in_map_iff in Hb0. destruct Hb0 as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
      rewrite Forall_forall in LT. exact (LT _ Hy). }
    assert (LV : ZcLift.mleaves (ZliftSRefileP.rf_post (d_blocks d) own others (d_alloc_n d) (d_alloc_n d + n) own es d)
                                (replayD dmalloc dfree es) d).
    { apply (ZliftSRefileP.rf_replay dmalloc dfree (d_blocks d) own others (d_alloc_n d) (d_alloc_n d + n) ND LT T0 TR
               OWNLT NDG es (d_alloc_n d) 0%nat [] [] [] own own d).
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
    unfold ZliftSRefileP.rf_post in HPOST. destruct HPOST as [_ (F & nb & rest & _ & _ & _ & FR & EB & _)].
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
    change (evt segs (Q (a, ZliftSKitP.zexit gh' D') s') ms') in H'.
    change (evt segs (fun ms0 => Q (a, ZliftSKitP.zexit gh' D') s' ms0 /\ gz_oldkeep d (ZliftSKitP.zexit gh' D')) ms').
    eapply evt_mono; [exact H'|]. intros ms0 HQ. split; [exact HQ|].
    assert (EB' : d_blocks (ZliftSKitP.zexit gh' D') = d_blocks D') by reflexivity.
    intros x e Hx Hl. rewrite EB', EB in Hl.
    assert (NIn : ~ In x (map fst nb)) by (intros Hin; pose proof (FR x Hin); lia).
    rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn) in Hl.
    exact (lookup_brems_some_k F (d_blocks d) x e ND Hl).
  Qed.

   
  Lemma zliftS_oldkeep_runLd : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n : A -> Z) (j : Z)
      (d : DS) (own : list N) (R : A -> list N -> Prop) (N0 : Z) (s : St)
      (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
    GzRunFacts.gz_runLd n j garb m own R -> SysState.sys_wf (zt_sys (d_t d)) -> (forall a, n a <= N0) ->
    List.NoDup own -> incl own (map fst (d_blocks d)) ->
    List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + N0 <= 2^32 ->
    implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
    implM segs (zliftS dmalloc dfree garb m d) s (fun r s' ms' => Q r s' ms' /\ gz_oldkeep d (snd r)) ms.
  Proof.
    intros segs A garb m n j d own R N0 s Q ms HRUN SW NB NDO INC ND LT T0 TR H.
    destruct (HRUN (gs0 d) SW) as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _ & _ & _ & _).
    cbn [gs_log gs0] in EL. rewrite app_nil_r in EL.
    cbn [gs_tick gs0] in EV.
    assert (EN' : Z.of_nat (GzRunS.gz_ntick es) <= N0) by (pose proof (NB a); lia).
    exact (zliftS_oldkeep_core segs A garb m N0 d own s Q ms a gh' es E EL EV EN' NDO INC ND LT T0 TR H).
  Qed.
End OldKeep.

 
Lemma gz_lkeep_trans : forall (d d1 d2 : DS) (LBL LBL1 LBL2 : list block),
  GzCallP.gz_lkeep LibBlkMap.bmap d d1 LBL LBL1 -> GzCallP.gz_lkeep LibBlkMap.bmap d1 d2 LBL1 LBL2 ->
  gz_oldkeep d1 d2 ->
  Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) -> d_alloc_n d <= d_alloc_n d1 ->
  LibBlkMap.lbl_rel (d_blocks d) LBL -> LibBlkMap.lbl_rel (d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
  GzCallP.gz_lkeep LibBlkMap.bmap d d2 LBL LBL2.
Proof.
  intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 x e k L0 L2 M0.
  assert (Xlt : Z.of_N x < d_alloc_n d1).
  { pose proof (lookup_some_mem_k _ x e L0) as Hm. rewrite Forall_forall in LT. pose proof (LT _ Hm) as H. cbn in H. lia. }
  pose proof (OK x e Xlt L2) as L1.
  pose proof (K1 x e k L0 L1 M0) as I1.
  assert (M1 : LibBlkMap.bmap (d_blocks d1) LBL1 x = Some k).
  { apply (LibBlkMapKeep.bmap_keep (d_blocks d) LBL (d_blocks d1) LBL1 x k R R1 ND1 M0); [| exact I1].
    rewrite L0, L1. reflexivity. }
  exact (K2 x e k L1 L2 M1).
Qed.
