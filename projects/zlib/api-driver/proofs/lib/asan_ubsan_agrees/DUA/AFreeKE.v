(* mmap-port (K), the reuse code: the events side 2's recycling free raises on its
   good paths (DUA/AFreeK.gevents). The class side raises only AEvents.EV_A's fixed maps; large_dealloc raises a madvise
   and the munmap of the chunk it recycles. Which chunks are recycled is decided by the queues only, so the caller
   names a predicate CU on the chunks recycle may take (for the free: the chunk's range is clear of the must-avoid list
   that stays). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt AsanQTot.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import AStot AEvents AFreeK.
Import ListNotations.
Open Scope Z_scope.

(** the class records' address facts every fixed map of the allocator needs *)
Definition Jc (st : astate) : Prop :=
  0 <= a_space_beg st /\ forall c, 1 <= c <= 31 -> 0 <= c_mapped_user (get_cls st c) /\ 0 <= c_mapped_free_array (get_cls st c).

Lemma Jc_put : forall st c r, Jc st -> 0 <= c_mapped_user r -> 0 <= c_mapped_free_array r -> Jc (put_cls c r st).
Proof.
  intros st c r [J1 J2] H1 H2. split; [exact J1|]. intros c' Hc'.
  destruct (Z.eq_dec c c') as [<-|NE]; [rewrite get_put_eq; split; assumption| rewrite get_put_ne by exact NE; apply J2; exact Hc'].
Qed.

Lemma Jc_init_cache : forall st, Jc st -> Jc (init_cache st).
Proof.
  intros st [J1 J2]. unfold init_cache. destruct (a_cinit st); [split; assumption|].
  split; [exact J1| intros c Hc; apply J2; exact Hc].
Qed.

Lemma Jc_rkeep_cls : forall st st', a_space_beg st' = a_space_beg st -> a_cls st' = a_cls st -> Jc st -> Jc st'.
Proof. intros st st' E1 E2 [J1 J2]. split; [rewrite E1; exact J1| intros c Hc; unfold get_cls; rewrite E2; apply J2; exact Hc]. Qed.

Section GW. Context {rc : runConstT}.
Variable AV : list (Z * Z).
Variable EV : aev -> Prop.
Hypothesis EVA : forall e, EV_A e -> EV e.
Local Notation GE := (gevents AV EV).

Lemma ge_aundef : forall R w (k : AM R), GE (aundef_ w k).
Proof. intros. unfold aundef_. cbn [gevents]. split; [apply EVA; exact I| intros z []]. Qed.

Lemma ensure_gev : forall R st c nf (k : astate -> bool -> AM R), Jc st -> 1 <= c <= 31 ->
  (forall st' b, Jc st' -> rkeep st st' -> GE (k st' b)) -> GE (ensure_free_array st c nf k).
Proof.
  intros R st c nf k HJ Hc Hk. pose proof HJ as [HJ1 HJ2]. unfold ensure_free_array. cbv zeta.
  destruct (Z.leb_spec (nf * 4) (c_mapped_free_array (get_cls st c))).
  - apply Hk; [exact HJ| apply rkeep_refl].
  - destruct (Z.ltb_spec K_FREEARR_MAX (rup (nf * 4) K_FREEARR_MAP)); [apply ge_aundef|].
    pose proof (rup_ge (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)).
    destruct (HJ2 c Hc) as [Hu Hf].
    assert (Hb : 0 < region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))
      by (unfold region_beg, K_REGION, K_FREEARR_OFF; nia).
    unfold ev. cbn [gevents]. split.
    + apply EVA. cbn [EV_A]. split; [reflexivity|]. split; [unfold K_FREEARR_MAX in *; lia|]. right. split; [lia| reflexivity].
    + intros a Ha. cbn [good_answer] in Ha.
      destruct (Z.eqb_spec (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) 0) as [E0|_]; [lia|].
      destruct Ha as [-> Herr]. rewrite fixed_answer_ok_self. cbn [negb]. rewrite Herr.
      apply Hk; [|apply rkeep_put]. apply Jc_put; [exact HJ| exact Hu| cbn; unfold K_FREEARR_MAP in *; lia].
Qed.

Lemma cache_dealloc_gev : forall R st c (k : astate -> AM R), Jc st -> 1 <= c <= 31 ->
  (forall st', Jc st' -> rkeep st st' -> GE (k st')) -> GE (cache_dealloc st c k).
Proof.
  intros R st c k HJ Hc Hk. unfold cache_dealloc. cbv zeta.
  pose proof (Jc_init_cache st HJ) as HJ'. pose proof (rkeep_init_cache st) as RK0.
  destruct (_ =? _).
  - apply ensure_gev; [exact HJ'| exact Hc|]. intros st' b HJ2 RK. destruct b; cbn [negb]; [|apply ge_aundef].
    destruct HJ2 as [J1 J2]. destruct (J2 c Hc) as [Hu Hf].
    apply Hk; [apply Jc_put; [split; assumption| exact Hu| exact Hf]|].
    eapply rkeep_trans; [exact RK0|]. eapply rkeep_trans; [exact RK| apply rkeep_put].
  - destruct HJ' as [J1 J2]. destruct (J2 c Hc) as [Hu Hf].
    apply Hk; [apply Jc_put; [split; assumption| exact Hu| exact Hf]|].
    eapply rkeep_trans; [exact RK0| apply rkeep_put].
Qed.

Lemma populate_gev : forall R st c req (k : astate -> bool -> AM R), Jc st -> 1 <= c <= 31 ->
  (forall st' b, Jc st' -> rkeep st st' -> GE (k st' b)) -> GE (populate_free_array st c req k).
Proof.
  intros R st c req k HJ Hc Hk. pose proof HJ as [HJ1 HJ2]. unfold populate_free_array. cbv zeta.
  assert (AM : forall st1, Jc st1 -> rkeep st st1 ->
      GE (ensure_free_array st1 c
            (c_num_freed (get_cls st1 c) + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c)
            (fun st2 ok =>
               if negb ok then k st2 false
               else k (put_cls c (cls_set_allocated_user
                                    (c_allocated_user (get_cls st2 c)
                                     + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c
                                       * size_of_class c)
                                    (cls_set_num_freed (c_num_freed (get_cls st1 c)
                                       + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c)
                                       (get_cls st2 c))) st2) true))).
  { intros st1 HJ1' RK1. apply ensure_gev; [exact HJ1'| exact Hc|]. intros st2 b HJ2' RK2. destruct b; cbn [negb].
    - destruct HJ2' as [J1 J2]. destruct (J2 c Hc) as [Hu Hf].
      apply Hk; [apply Jc_put; [split; assumption| exact Hu| exact Hf]|].
      eapply rkeep_trans; [exact RK1|]. eapply rkeep_trans; [exact RK2| apply rkeep_put].
    - apply Hk; [exact HJ2'|]. eapply rkeep_trans; [exact RK1| exact RK2]. }
  destruct (Z.leb_spec (c_allocated_user (get_cls st c) + req * size_of_class c) (c_mapped_user (get_cls st c))) as [_|GTU]; [apply AM; [exact HJ| apply rkeep_refl]|].
  destruct (Z.ltb_spec K_FREEARR_OFF (c_mapped_user (get_cls st c) + rup (c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) K_USER_MAP)); [apply ge_aundef|].
  destruct (_ <? _); [apply ge_aundef|].
  destruct (HJ2 c Hc) as [Hu Hf].
  match goal with |- GE (ev (AMmap _ (rup ?x K_USER_MAP) _ _) _) =>
    pose proof (rup_ge x K_USER_MAP ltac:(unfold K_USER_MAP; lia)) as RG end.
  assert (Hb : 0 < region_beg st c + c_mapped_user (get_cls st c) \/ region_beg st c + c_mapped_user (get_cls st c) = 0)
    by (unfold region_beg, K_REGION in *; nia).
  unfold ev. cbn [gevents]. split.
  - apply EVA. cbn [EV_A]. split; [reflexivity|].
    split; [| right; split; [unfold region_beg, K_REGION in *; nia| reflexivity]].
    split; [lia| unfold K_FREEARR_OFF in *; lia].
  - intros a Ha. cbn [good_answer] in Ha.
    destruct (Z.eqb (region_beg st c + c_mapped_user (get_cls st c)) 0) eqn:E0.
    + destruct Ha as (_ & Herr & _). destruct (negb (fixed_answer_ok _ a)); [apply ge_aundef|]. rewrite Herr.
      apply AM; [apply Jc_put; [exact HJ| cbn; lia| exact Hf]| apply rkeep_put].
    + destruct Ha as [-> Herr]. rewrite fixed_answer_ok_self. cbn [negb]. rewrite Herr.
      apply AM; [apply Jc_put; [exact HJ| cbn; lia| exact Hf]| apply rkeep_put].
Qed.

Lemma cache_alloc_gev : forall R st c (k : astate -> bool -> AM R), Jc st -> 1 <= c <= 31 ->
  (forall st' b, Jc st' -> rkeep st st' -> GE (k st' b)) -> GE (cache_alloc st c k).
Proof.
  intros R st c k HJ Hc Hk. unfold cache_alloc. cbv zeta.
  pose proof (Jc_init_cache st HJ) as HJ'. pose proof (rkeep_init_cache st) as RK0.
  assert (TK : forall st2, Jc st2 -> rkeep st st2 ->
      GE (if c_num_freed (get_cls st2 c) <? max_count (init_cache st) c / 2
          then aundef_ (UCheck 229) (k st2 false)
          else k (put_cls c (cls_set_count (max_count (init_cache st) c / 2 - 1)
                                           (cls_set_num_freed (c_num_freed (get_cls st2 c) - max_count (init_cache st) c / 2)
                                              (get_cls st2 c))) st2) true)).
  { intros st2 HJ2 RK2. destruct (_ <? _); [apply ge_aundef|].
    destruct HJ2 as [J1 J2]. destruct (J2 c Hc) as [Hu Hf].
    apply Hk; [apply Jc_put; [split; assumption| exact Hu| exact Hf]| eapply rkeep_trans; [exact RK2| apply rkeep_put]]. }
  destruct (0 <? _).
  - pose proof HJ as [J1 J2]. destruct (J2 c Hc) as [Hu Hf].
    apply Hk; [apply Jc_put; [exact HJ| exact Hu| exact Hf]| apply rkeep_put].
  - destruct (_ <=? _); [apply TK; [exact HJ'| exact RK0]|].
    apply populate_gev; [exact HJ'| exact Hc|]. intros st2 b HJ2 RK2. destruct b; [|apply Hk; [exact HJ2| eapply rkeep_trans; [exact RK0| exact RK2]]].
    apply TK; [exact HJ2| eapply rkeep_trans; [exact RK0| exact RK2]].
Qed.

(** the chunks a recycle may take, and what each must meet *)
Variable CU : achunk -> Prop.
Hypothesis CU_prim : forall c n, CU (CPrim c n) -> 1 <= c <= 31.
Hypothesis CU_sec : forall mb ms n, CU (CSec mb ms n) -> EV (AMunmap mb ms).
Hypothesis EV_adv : forall a l adv, EV (AMadvise a l adv).

Lemma large_dealloc_gev : forall R st mb ms n (k : astate -> AM R), CU (CSec mb ms n) ->
  GE (k (large_dealloc_st st)) -> GE (large_dealloc st mb ms k).
Proof.
  intros R st mb ms n k HC Hk. unfold large_dealloc, poison0, release_shadow, large_dealloc_st in *. cbv zeta.
  assert (U : GE (ev (AMunmap mb ms) (fun r =>
                if r =? 0 then k (set_nsec (a_nsec st - 1) st)
                else if is_err r then aundef_ USpin (k (set_nsec (a_nsec st - 1) st))
                else aundef_ UBadAnswer (k (set_nsec (a_nsec st - 1) st))))).
  { unfold ev. cbn [gevents]. split; [exact (CU_sec mb ms n HC)|]. intros a Ha. cbn in Ha. subst a. cbn. exact Hk. }
  destruct (_ <? _); [|exact U].
  unfold ev at 1. cbn [gevents]. split; [apply EV_adv| intros _ _; exact U].
Qed.

Lemma recycle_chunk_gev : forall R st ch (k : astate -> AM R), Jc st -> CU ch ->
  (forall st', Jc st' -> a_space_beg st' = a_space_beg st -> GE (k st')) -> GE (recycle_chunk st ch k).
Proof.
  intros R st ch k HJ HC Hk. destruct ch as [c n|mb ms n]; cbn [recycle_chunk].
  - apply cache_dealloc_gev; [exact HJ| exact (CU_prim c n HC)|]. intros st' HJ' RK. apply Hk; [exact HJ'| apply RK].
  - apply (large_dealloc_gev R st mb ms n k HC). apply Hk; [|reflexivity].
    apply (Jc_rkeep_cls st); [reflexivity| reflexivity| exact HJ].
Qed.

Lemma recycle_chunks_gev : forall R l st (k : astate -> AM R), Jc st -> Forall CU l ->
  (forall st', Jc st' -> GE (k st')) -> GE (recycle_chunks st l k).
Proof.
  induction l as [|ch l IH]; intros st k HJ HF Hk; cbn [recycle_chunks]; [apply Hk; exact HJ|].
  apply Forall_cons_iff in HF as [H1 H2].
  apply recycle_chunk_gev; [exact HJ| exact H1|]. intros st' HJ' _. apply IH; assumption.
Qed.

Lemma do_recycle_gev : forall R bs st (k : astate -> AM R), Jc st -> Forall CU (flat_map b_chunks bs) ->
  (forall st', Jc st' -> GE (k st')) -> GE (do_recycle st bs k).
Proof.
  induction bs as [|b bs IH]; intros st k HJ HF Hk; cbn [do_recycle]; [apply Hk; exact HJ|].
  cbn [flat_map] in HF. apply Forall_app in HF as [H1 H2].
  apply recycle_chunks_gev; [exact HJ| rewrite Forall_forall in H1 |- *; intros x Hx; apply H1; apply in_rev; exact Hx|].
  intros st1 HJ1. apply cache_dealloc_gev; [exact HJ1| unfold K_BATCH_CLASS; lia|].
  intros st2 HJ2 _. apply IH; assumption.
Qed.

Lemma recycle_gev : forall R st min_size (k : astate -> AM R), Jc st ->
  Forall CU (flat_map b_chunks (recycled_batches st min_size)) ->
  (forall st', Jc st' -> GE (k st')) -> GE (recycle st min_size k).
Proof.
  intros R st min_size k HJ HF Hk. revert HF. unfold recycle, recycled_batches, recycle_split. cbv zeta.
  destruct (a_qglob_bytes st <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st))); [intros _; apply ge_aundef|].
  destruct (if _ && _ then _ else _) as [[gl ex] exb].
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min_size) as [[taken rest] b2].
  cbn [snd]. intros HF. destruct (_ <? _); [apply ge_aundef|].
  apply do_recycle_gev; [apply (Jc_rkeep_cls st); [reflexivity| reflexivity| exact HJ]| exact HF| exact Hk].
Qed.

Lemma drain_gev : forall R st (k : astate -> AM R), Jc st ->
  (Q_MAX < a_qglob_bytes st + a_qloc_bytes st -> Forall CU (flat_map b_chunks (recycled_batches (drain_xfer st) Q_MIN))) ->
  (forall st', Jc st' -> GE (k st')) -> GE (drain st k).
Proof.
  intros R st k HJ HF Hk. unfold drain. cbv zeta. fold (drain_xfer st).
  assert (HJx : Jc (drain_xfer st)) by (apply (Jc_rkeep_cls st); [reflexivity| reflexivity| exact HJ]).
  change (a_qglob_bytes (drain_xfer st)) with (a_qglob_bytes st + a_qloc_bytes st).
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes st + a_qloc_bytes st)) as [OV|NO].
  - apply recycle_gev; [exact HJx| exact (HF OV)| exact Hk].
  - apply Hk. exact HJx.
Qed.

(** enqueue: the batch class's maps, then the continuation at a state whose queues are enq_q's *)
Lemma enqueue_gev : forall R st ch (k : astate -> AM R), Jc st ->
  (forall st', Jc st' -> a_qloc st' = fst (enq_q st ch) -> a_qloc_bytes st' = snd (enq_q st ch) ->
     a_qglob st' = a_qglob st -> a_qglob_bytes st' = a_qglob_bytes st -> a_live st' = a_live st -> GE (k st')) ->
  GE (enqueue st ch k).
Proof.
  intros R st ch k HJ Hk. unfold enqueue. cbv zeta.
  assert (NB : enq_q st ch = (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]],
                              a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES) ->
               GE (cache_alloc st K_BATCH_CLASS (fun st1 ok =>
                 if negb ok then aundef_ USpin (k st1)
                 else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                  (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))).
  { intros ENQ. apply cache_alloc_gev; [exact HJ| unfold K_BATCH_CLASS; lia|].
    intros st1 b HJ1 RK. destruct b; cbn [negb]; [|apply ge_aundef].
    destruct RK as (_ & _ & _ & K4 & _ & K6 & K7 & K8 & K9).
    apply Hk; cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes a_live set_qloc]; rewrite ?K4, ?K6, ?K7, ?K8, ?K9, ?ENQ;
      [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    exact HJ1. }
  destruct (rev (a_qloc st)) as [|b rl] eqn:ER; [apply NB; unfold enq_q; rewrite ER; reflexivity|].
  destruct (b_count b =? Q_BATCH) eqn:EF; [apply NB; unfold enq_q; rewrite ER, EF; reflexivity|].
  apply Hk; cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes a_live set_qloc]; try reflexivity.
  - exact HJ.
  - unfold enq_q. rewrite ER, EF. reflexivity.
  - unfold enq_q. rewrite ER, EF. reflexivity.
Qed.

(** free: the chunks its drain may recycle are those of afree_qs's split; under CU for them its good paths raise only
    EV's events *)
Theorem afree_gev : forall st id ch, Jc st -> (a_live st) !! id = Some ch ->
  (let s1 := set_live (delete id (a_live st)) st in
   let s2 := set_qloc (fst (enq_q s1 ch)) (snd (enq_q s1 ch)) s1 in
   Q_CACHE < a_qloc_bytes s2 -> Q_MAX < a_qglob_bytes s2 + a_qloc_bytes s2 ->
   Forall CU (flat_map b_chunks (recycled_batches (drain_xfer s2) Q_MIN))) ->
  GE (afree st (Some id)).
Proof.
  intros st id ch HJ Hlive HF. cbv zeta in HF. unfold afree. rewrite Hlive. cbv zeta.
  destruct (chunk_size ch <=? Q_MAX); [|apply ge_aundef].
  apply enqueue_gev; [apply (Jc_rkeep_cls st); [reflexivity| reflexivity| exact HJ]|].
  intros st2 HJ2 QL2 QLB2 G2 GB2 HL2.
  destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [QC|QC]; [| exact I].
  apply drain_gev; [exact HJ2| | intros; exact I].
  intros OV. cbn [a_qglob a_qglob_bytes set_live] in G2, GB2.
  assert (E : recycled_batches (drain_xfer st2) Q_MIN
              = recycled_batches (drain_xfer (set_qloc (fst (enq_q (set_live (delete id (a_live st)) st) ch))
                                                       (snd (enq_q (set_live (delete id (a_live st)) st) ch))
                                                       (set_live (delete id (a_live st)) st))) Q_MIN).
  { unfold recycled_batches, recycle_split, drain_xfer. cbn [a_qglob a_qglob_bytes a_qloc a_qloc_bytes set_qglob set_qloc set_live].
    rewrite QL2, QLB2, G2, GB2. reflexivity. }
  rewrite E. apply HF; cbn [a_qglob_bytes a_qloc_bytes set_qloc set_live]; [rewrite <- QLB2; exact QC| rewrite <- QLB2, <- GB2; exact OV].
Qed.

End GW.
