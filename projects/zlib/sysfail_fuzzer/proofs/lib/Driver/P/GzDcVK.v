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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSRefileP GzCallP GzKeepSeqP.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation BLs := (list (N * (bptr * Z))).

 
Lemma brems_lookup_notin : forall (F : list N) (bl : BLs) x, ~ In x F ->
  blk_lookup x (LibBlkMap.brems F bl) = blk_lookup x bl.
Proof.
  induction F as [|b F IH]; intros bl x NI; [reflexivity|].
  cbn [LibBlkMap.brems]. rewrite IH by (intros H; apply NI; right; exact H).
  rewrite LibBlkMap.brem_remove. apply GzKeepSeqP.lookup_remove_ne_k.
  intros E. apply NI. left. symmetry. exact E.
Qed.

Section KeepRes.
  Context {St : Type}.
  Variable dmalloc : Z -> Monad.M St (option bptr).
  Variable dfree : bptr -> Monad.M St unit.
  #[local] Abbreviation GH := (gzhooks zgS).

  Lemma zliftS_okeep_res : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n : Z) (d : DS) (own : list N)
      (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS)
      (es : list ZHooksD.zev),
    m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    List.NoDup own -> incl own (map fst (d_blocks d)) ->
    List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
    implM segs (zliftS dmalloc dfree garb m d) s
      (fun r s' ms' => Q r s' ms' /\ fst r = a
         /\ (forall x e, blk_lookup x (d_blocks d) = Some e -> ~ In x own -> blk_lookup x (d_blocks (snd r)) = Some e))
      ms.
  Proof.
    intros segs A garb m n d own s Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H.
    destruct (GzKeepSeqP.perm_split_incl_k own (map fst (d_blocks d)) NDO ND INC) as (others & Pown).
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
    unfold ZliftSRefileP.rf_post in HPOST. destruct HPOST as [_ (F & nb & rest & PF & _ & _ & FR & EB & _)].
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
    change (evt segs (Q (a, ZliftSKitP.zexit gh' D') s') ms') in H'.
    change (evt segs (fun ms0 => Q (a, ZliftSKitP.zexit gh' D') s' ms0 /\ fst (a, ZliftSKitP.zexit gh' D') = a
              /\ (forall x e, blk_lookup x (d_blocks d) = Some e -> ~ In x own ->
                    blk_lookup x (d_blocks (snd (a, ZliftSKitP.zexit gh' D'))) = Some e)) ms').
    eapply evt_mono; [exact H'|]. intros ms0 HQ. split; [exact HQ|]. split; [reflexivity|].
    assert (EB' : d_blocks (ZliftSKitP.zexit gh' D') = d_blocks D') by reflexivity.
    intros x e Hl NIo. cbn [snd]. rewrite EB', EB.
    assert (Hx : Z.of_N x < d_alloc_n d).
    { pose proof (GzKeepSeqP.lookup_some_in_k (d_blocks d) x e Hl) as Hin. apply in_map_iff in Hin.
      destruct Hin as [[y pq] [Ey Hy]]. cbn in Ey. subst y. rewrite Forall_forall in LT. exact (LT _ Hy). }
    assert (NIn : ~ In x (map fst nb)) by (intros Hin; pose proof (FR x Hin); lia).
    rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn).
    rewrite brems_lookup_notin; [exact Hl|].
    intros HF. apply NIo. eapply Permutation_in; [exact (Permutation_sym PF)|]. apply in_or_app. left. exact HF.
  Qed.
End KeepRes.
