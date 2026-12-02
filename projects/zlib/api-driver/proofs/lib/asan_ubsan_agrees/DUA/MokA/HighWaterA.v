(*         (side-2 MODEL-OK piece HighWaterA,                  item 4; r0           , statements FIT YES by          
         , and their proofs): the ASan allocator model's (Spec/AsanCtrl) per-class conservation and the high water it
   gives at a carve.
   - [ahwx] / [ahw]: class c's carved user bytes (c_allocated_user) are EXACTLY its chunks times the class size: those in
     the free array (c_num_freed), in the cache (c_count), and those held (AsanQTot.held: live, quarantined, and for
     the batch class K_BATCH_CLASS = 24 the quarantine batches; with [xs] / [nb] in flight). AsanQTot.acap's cls_cap is
     the <= half; this is the equality.
   - [hw_ok H]: class c's user mapping is at most (H c + max_cached c / 2) * size_of_class c + K_USER_MAP, for a cap H
     on the chunks class c holds whenever it carves. A carve (populate_free_array's AMmap at AsanCtrl.v:295) happens in
     cache_alloc with an empty cache, and maps no more than the shortfall of a cache refill rounded up to K_USER_MAP;
     by [ahw] the bytes carved before it are the held and free chunks, so the new c_mapped_user stays under the bound.
   - Kept by amalloc and afree beside AsanQTotM.amalloc_keeps / afree_keeps (same premises, plus [ahw], [hw_ok H] and
     the cap at the one class that can carve: the allocated chunk's class for amalloc, the batch class for afree,
     whose enqueue may take a new batch). recycle / drain never carve (cache_dealloc and ensure_free_array leave
     c_mapped_user and c_allocated_user alone).
   Proofs below: each model function's paths under good answers (gpart: partial correctness, no fuel) hand their
   continuation the AsanCtrlSt state or the exact class record; conjoined with AsanQTotM's gtotal by gpart_and. NEW. *)
(*          r2 port (             ): tree T's text          with one change, Proof using. on the 17 lemmas of Section Part (the variable use Set Suggest Proof Using printed: none beyond each statement), so the closed statements stay T's. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
Import ListNotations.
Local Open Scope Z_scope.

(** conservation per primary class, with chunks [xs] and [nb] batches in flight (AsanQTot.held's convention) *)
Definition ahwx (st : astate) (xs : list achunk) (nb : Z) : Prop :=
  forall c, 1 <= c <= 31 ->
    c_allocated_user (get_cls st c)
    = (c_num_freed (get_cls st c) + c_count (get_cls st c) + held st xs nb c) * size_of_class c.

Definition ahw (st : astate) : Prop := ahwx st [] 0.

(** the high water under a cap [H] on what a class holds when it carves *)
Definition hw_ok (H : Z -> Z) (st : astate) : Prop :=
  forall c, 1 <= c <= 31 -> c_mapped_user (get_cls st c) <= (H c + max_cached c / 2) * size_of_class c + K_USER_MAP.

Section HW.
Variable AV : list (Z * Z).
Variable ATOP : Z.

(** at start-up nothing is carved *)
Definition HW_INIT : Prop :=
  forall sb pa, ahw (ainit sb pa) /\ (forall H, (forall c, 0 <= H c) -> hw_ok H (ainit sb pa)).

(** malloc keeps both, given the cap at the class it allocates from (the held count before the call) *)
Definition HW_MALLOC : Prop :=
  forall RESV st n H,
    akeep st -> ahw st -> hw_ok H st -> 0 <= n ->
    (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))
                            /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n))) ->
    (is_primary n = false -> sec_room st /\ AV = RESV ++ asec_ranges st
                             /\ exists a, good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a) ->
    gtotal AV ATOP (fun r => akeep (fst r) /\ ahw (fst r) /\ hw_ok H (fst r)) (amalloc ATOP RESV st n) 3.

(** free keeps both, given the cap at the batch class (its enqueue may take a new batch) *)
Definition HW_FREE : Prop :=
  forall st id ch H,
    akeep st -> ahw st -> hw_ok H st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
    cls_room (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
    exists n, gtotal AV ATOP (fun st' => akeep st' /\ incl (asec_ranges st') (asec_ranges st)
                                         /\ ahw st' /\ hw_ok H st') (afree st (Some id)) n.
End HW.

(* ================================================================================================================== *)
(** * Proofs *)
(* ================================================================================================================== *)

(** ** conservation on the recycle side's states (the twins of AsanQTot's acapx lemmas, with an equality) *)

Lemma ahwx_move : forall st st' xs nb xs' nb',
  (forall c, get_cls st' c = get_cls st c) ->
  Permutation (achunks st ++ xs) (achunks st' ++ xs') -> nbat st + nb = nbat st' + nb' ->
  ahwx st xs nb -> ahwx st' xs' nb'.
Proof.
  intros st st' xs nb xs' nb' HC HP HB A c Hc. rewrite HC.
  replace (held st' xs' nb' c) with (held st xs nb c); [apply A; exact Hc|].
  unfold held. rewrite (nprim_perm c _ _ HP). destruct (c =? K_BATCH_CLASS); lia.
Qed.

Lemma ahwx_nb : forall st xs nb nb', nb = nb' -> ahwx st xs nb -> ahwx st xs nb'.
Proof. intros st xs nb nb' -> A. exact A. Qed.

(** a chunk of class c (or a batch, for the batch class) goes back into its cache: allocated stays, free + cache gains
    one, held loses one *)
Lemma ahwx_cache_dealloc : forall st c xs nb xs' nb',
  1 <= c <= 31 -> ahwx st xs nb ->
  (forall c', held st xs nb c' = held st xs' nb' c' + (if c' =? c then 1 else 0)) ->
  ahwx (cache_dealloc_st st c) xs' nb'.
Proof.
  intros st c xs nb xs' nb' Hc A HH c' Hc'.
  pose proof (rkeep_cache_dealloc st c) as RK.
  assert (HS : held (cache_dealloc_st st c) xs' nb' c' = held st xs' nb' c')
    by (unfold held; rewrite (achunks_rkeep _ _ RK), (nbat_rkeep _ _ RK); reflexivity).
  rewrite HS. specialize (HH c'). specialize (A c' Hc').
  destruct (Z.eq_dec c c') as [<-|NE].
  - pose proof (get_cls_cache_dealloc_eq st c) as (G1 & G2 & _). cbv zeta in G1, G2.
    rewrite Z.eqb_refl in HH. rewrite G2, A.
    replace (c_num_freed (get_cls (cache_dealloc_st st c) c) + c_count (get_cls (cache_dealloc_st st c) c)
             + held st xs' nb' c)
      with (c_num_freed (get_cls st c) + c_count (get_cls st c) + held st xs nb c) by lia.
    reflexivity.
  - rewrite get_cls_cache_dealloc_ne by exact NE.
    replace (c' =? c) with false in HH by (symmetry; apply Z.eqb_neq; lia). rewrite Z.add_0_r in HH.
    rewrite <- HH. exact A.
Qed.

Lemma ahwx_large_dealloc : forall st mb ms n xs nb,
  ahwx st (CSec mb ms n :: xs) nb -> ahwx (large_dealloc_st st) xs nb.
Proof.
  intros st mb ms n xs nb A c Hc. specialize (A c Hc). unfold large_dealloc_st.
  change (get_cls (set_nsec (a_nsec st - 1) st) c) with (get_cls st c).
  replace (held (set_nsec (a_nsec st - 1) st) xs nb c) with (held st (CSec mb ms n :: xs) nb c); [exact A|].
  unfold held. change (achunks (set_nsec (a_nsec st - 1) st)) with (achunks st).
  change (nbat (set_nsec (a_nsec st - 1) st)) with (nbat st).
  rewrite !nprim_app, nprim_cons. cbn [cprim]. lia.
Qed.

Lemma ahwx_recycle_chunk : forall st ch xs nb,
  chunk_ok ch -> ahwx st (ch :: xs) nb -> ahwx (recycle_chunk_st st ch) xs nb.
Proof.
  intros st [c n|mb ms n] xs nb Hok A; cbn [recycle_chunk_st].
  - cbn [chunk_ok] in Hok. apply (ahwx_cache_dealloc st c (CPrim c n :: xs) nb); [exact Hok| exact A|].
    intros c'. unfold held. rewrite !nprim_app, nprim_cons. cbn [cprim].
    destruct (Z.eqb_spec c c'), (Z.eqb_spec c' c); cbv beta iota; lia.
  - eapply ahwx_large_dealloc. exact A.
Qed.

Lemma ahwx_recycle_chunks : forall l st xs nb,
  Forall chunk_ok l -> ahwx st (l ++ xs) nb -> ahwx (recycle_chunks_st st l) xs nb.
Proof.
  induction l as [|ch l IH]; intros st xs nb F A; cbn [recycle_chunks_st]; [exact A|].
  apply Forall_cons_iff in F as [F1 F2]. apply IH; [exact F2|]. apply ahwx_recycle_chunk; [exact F1| exact A].
Qed.

Lemma ahwx_do_recycle : forall bs st xs nb,
  Forall chunk_ok (flat_map b_chunks bs) ->
  ahwx st (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + nb) -> ahwx (do_recycle_st st bs) xs nb.
Proof.
  induction bs as [|b bs IH]; intros st xs nb F A; cbn [do_recycle_st].
  - eapply ahwx_nb; [| exact A]. cbn [length Z.of_nat]. lia.
  - cbn [flat_map] in F, A. apply Forall_app in F as [F1 F2]. apply IH; [exact F2|].
    apply (ahwx_cache_dealloc _ K_BATCH_CLASS (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb));
      [unfold K_BATCH_CLASS; lia| |].
    + apply ahwx_recycle_chunks; [eapply Permutation_Forall; [apply Permutation_rev| exact F1]|].
      apply (ahwx_move st st ((b_chunks b ++ flat_map b_chunks bs) ++ xs) (Z.of_nat (length (b :: bs)) + nb)); [reflexivity| | | exact A].
      * apply Permutation_app_head. rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_tail.
        apply Permutation_rev.
      * cbn [length]. lia.
    + intros c'. unfold held. destruct (c' =? K_BATCH_CLASS); lia.
Qed.

(** recycle's split moves chunks and batches, whatever the byte counts *)
Lemma recycle_split_perm : forall st min rest b2 bs,
  recycle_split st min = (rest, b2, bs) ->
  Permutation (flat_map b_chunks (a_qglob st)) (flat_map b_chunks rest ++ flat_map b_chunks bs)
  /\ length (a_qglob st) = (length rest + length bs)%nat.
Proof.
  intros st min rest b2 bs E. unfold recycle_split in E. cbv zeta in E.
  assert (MS : forall gl ex exb,
      (if (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <? a_qglob_bytes st)
          && (a_qglob_bytes st * 100 <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) * 200)
       then match a_qglob st with [] => ([], [], 0) | b :: rest0 => merge_batches b rest0 end
       else (a_qglob st, [], 0)) = (gl, ex, exb) ->
      Permutation (flat_map b_chunks (a_qglob st)) (flat_map b_chunks gl) /\ flat_map b_chunks ex = []
      /\ (length gl + length ex = length (a_qglob st))%nat).
  { intros gl ex exb EM. destruct (_ && _).
    - destruct (a_qglob st) as [|b0 rest0] eqn:EQ.
      + inversion EM; subst. cbn. repeat split; apply Permutation_refl.
      + destruct (merge_batches_facts rest0 b0 gl ex exb EM) as (P1 & F1 & L1 & _ & _).
        split; [exact P1|]. split; [exact F1| exact L1].
    - inversion EM; subst. cbn [flat_map length]. rewrite Nat.add_0_r. repeat split; auto; apply Permutation_refl. }
  destruct (if _ && _ then _ else _) as [[gl ex] exb] eqn:EM.
  destruct (MS gl ex exb eq_refl) as (P1 & F1 & L1).
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min) as [[taken rest1] b21] eqn:ED. inversion E; subst.
  destruct (dequeue_while_facts _ _ _ _ _ _ ED) as (T1 & _ & _).
  split.
  - eapply Permutation_trans; [exact P1|]. rewrite <- T1, flat_map_app, flat_map_app, F1. cbn [app].
    apply Permutation_app_comm.
  - rewrite <- L1, <- T1, !length_app. lia.
Qed.

Lemma ahw_recycle_st : forall st min, Forall chunk_ok (achunks st) -> ahw st -> ahw (recycle_st st min).
Proof.
  intros st min F A. rewrite recycle_st_eq. destruct (recycle_split st min) as [[rest b2] bs] eqn:ES. cbn [fst snd].
  destruct (recycle_split_perm st min rest b2 bs ES) as (P1 & L1).
  assert (PA : Permutation (achunks st ++ []) (achunks (set_qglob rest b2 st) ++ (flat_map b_chunks bs ++ []))).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qglob]. rewrite !app_nil_r, !flat_map_app, <- !app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. exact P1. }
  apply ahwx_do_recycle.
  - assert (FA : Forall chunk_ok (achunks (set_qglob rest b2 st) ++ (flat_map b_chunks bs ++ [])))
      by (eapply Permutation_Forall; [exact PA| rewrite app_nil_r; exact F]).
    apply Forall_app in FA as [_ FA]. rewrite app_nil_r in FA. exact FA.
  - apply (ahwx_move st _ [] 0); [reflexivity| exact PA| | exact A].
    unfold nbat. cbn [a_qloc a_qglob set_qglob]. rewrite !length_app, L1. lia.
Qed.

Lemma ahw_drain_st : forall st, Forall chunk_ok (achunks st) -> ahw st -> ahw (drain_st st).
Proof.
  intros st F A.
  assert (A1 : ahw (drain_xfer st)).
  { apply (ahwx_move st (drain_xfer st) [] 0 [] 0); [reflexivity| | | exact A].
    - rewrite !app_nil_r. apply achunks_xfer.
    - rewrite nbat_xfer. lia. }
  assert (F1 : Forall chunk_ok (achunks (drain_xfer st))) by (eapply Permutation_Forall; [apply achunks_xfer| exact F]).
  unfold drain_st. cbv zeta. destruct (_ <? _); [apply ahw_recycle_st; assumption| exact A1].
Qed.

(** the recycle side never touches a class's user mapping *)
Definition mkeep (st st' : astate) : Prop := forall c, c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c).

Lemma mkeep_cache_dealloc : forall st c, mkeep st (cache_dealloc_st st c).
Proof.
  intros st c c'. destruct (Z.eq_dec c c') as [<-|NE].
  - pose proof (get_cls_cache_dealloc_eq st c) as (_ & _ & G3 & _). exact G3.
  - rewrite get_cls_cache_dealloc_ne by exact NE. reflexivity.
Qed.

Lemma mkeep_recycle_chunks : forall l st, mkeep st (recycle_chunks_st st l).
Proof.
  induction l as [|ch l IH]; intros st c; cbn [recycle_chunks_st]; [reflexivity|].
  rewrite IH. destruct ch as [c0 n|mb ms n]; cbn [recycle_chunk_st]; [apply mkeep_cache_dealloc| reflexivity].
Qed.

Lemma mkeep_do_recycle : forall bs st, mkeep st (do_recycle_st st bs).
Proof.
  induction bs as [|b bs IH]; intros st c; cbn [do_recycle_st]; [reflexivity|].
  rewrite IH, mkeep_cache_dealloc. apply mkeep_recycle_chunks.
Qed.

Lemma mkeep_drain : forall st, mkeep st (drain_st st).
Proof.
  intros st c. unfold drain_st. cbv zeta. destruct (_ <? _); [|reflexivity].
  rewrite recycle_st_eq. rewrite mkeep_do_recycle. reflexivity.
Qed.

Lemma hw_ok_mkeep : forall H st st', mkeep st st' -> hw_ok H st -> hw_ok H st'.
Proof. intros H st st' M HW c Hc. rewrite M. apply HW. exact Hc. Qed.

(** ** one chunk out of a class: cache_alloc's effect on the class record *)

(** the free array + cache lose one chunk, the carved bytes follow the carved chunks; the user mapping is unchanged,
    or (an empty cache refilled past the free array) at most the shortfall of a refill rounded up *)
Definition CARel (c : Z) (r r' : aclass) : Prop :=
  c_allocated_user r' + (c_num_freed r + c_count r) * size_of_class c
    = c_allocated_user r + (c_num_freed r' + c_count r' + 1) * size_of_class c
  /\ (c_mapped_user r' = c_mapped_user r
      \/ (c_count r = 0 /\ c_mapped_user r' <= c_allocated_user r + (max_cached c / 2 - c_num_freed r) * size_of_class c
                                               + K_USER_MAP)).

(** conservation after one chunk of class c leaves the free array + cache for the held chunks *)
Lemma ahwx_out : forall st st' xs nb xs' nb' c r',
  1 <= c <= 31 -> ahwx st xs nb -> get_cls st' c = r' -> (forall c0, c0 <> c -> get_cls st' c0 = get_cls st c0) ->
  CARel c (get_cls st c) r' ->
  (forall c0, held st' xs' nb' c0 = held st xs nb c0 + (if c0 =? c then 1 else 0)) ->
  ahwx st' xs' nb'.
Proof.
  intros st st' xs nb xs' nb' c r' Hc A E1 E2 (R1 & _) HH c0 Hc0. rewrite HH.
  destruct (Z.eq_dec c0 c) as [->|NE].
  - rewrite Z.eqb_refl, E1. specialize (A c Hc). nia.
  - replace (c0 =? c) with false by (symmetry; apply Z.eqb_neq; exact NE). rewrite Z.add_0_r, E2 by exact NE.
    apply A. exact Hc0.
Qed.

(** the high water after it *)
Lemma hw_ok_out : forall H st st' xs nb c r',
  1 <= c <= 31 -> hw_ok H st -> ahwx st xs nb -> held st xs nb c <= H c -> get_cls st' c = r' ->
  (forall c0, c0 <> c -> get_cls st' c0 = get_cls st c0) -> CARel c (get_cls st c) r' -> hw_ok H st'.
Proof.
  intros H st st' xs nb c r' Hc HW A Hcap E1 E2 (_ & R2) c0 Hc0.
  destruct (Z.eq_dec c0 c) as [->|NE].
  - rewrite E1. pose proof (size_of_class_ge32 c Hc) as S32. specialize (HW c Hc). specialize (A c Hc).
    destruct R2 as [R2|(C0 & R2)]; [rewrite R2; exact HW|]. rewrite C0 in A. nia.
  - rewrite E2 by exact NE. apply HW. exact Hc0.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** partial correctness over good answers: what every path the kernel can answer leaves                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section Part.
Variable AV : list (Z * Z).
Variable ATOP : Z.

Fixpoint gpart {R} (P : R -> Prop) (t : AM R) {struct t} : Prop :=
  match t with
  | SRet r => P r
  | SVis e k => forall a, good_answer AV ATOP e a -> gpart P (k a)
  end.

Lemma gpart_and : forall R (P Q : R -> Prop) t n,
  gtotal AV ATOP P t n -> gpart Q t -> gtotal AV ATOP (fun r => P r /\ Q r) t n.
Proof using.
  intros R P Q t. induction t as [r|e k IH]; intros n Ht Hp; cbn [gtotal gpart] in *.
  - split; assumption.
  - destruct n as [|n]; [destruct Ht|]. destruct Ht as [Hex Hall]. split; [exact Hex|].
    intros a Ha. apply IH; [apply Hall; exact Ha| apply Hp; exact Ha].
Qed.

Lemma gpart_undef : forall R (P : R -> Prop) w (k : AM R), gpart P (aundef_ w k).
Proof using. intros R P w k. unfold aundef_. cbn [gpart]. intros a Ha. cbn in Ha. destruct Ha. Qed.

Lemma good_map_noerr : forall addr len p f a, good_answer AV ATOP (AMmap addr len p f) a -> is_err a = false.
Proof using. intros addr len p f a H. cbn [good_answer] in H. destruct (addr =? 0); tauto. Qed.

Lemma ensure_part : forall R (P : R -> Prop) st c nf (k : astate -> bool -> AM R),
  gpart P (k (ensure_st st c nf) true) -> gpart P (ensure_free_array st c nf k).
Proof using.
  intros R P st c nf k Hk. unfold ensure_free_array, ensure_st in *. cbv zeta in *.
  destruct (nf * 4 <=? c_mapped_free_array (get_cls st c)); [exact Hk|].
  destruct (K_FREEARR_MAX <? rup (nf * 4) K_FREEARR_MAP); [apply gpart_undef|].
  unfold ev. cbn [gpart]. intros a Ha. rewrite (good_map_noerr _ _ _ _ _ Ha).
  destruct (negb (fixed_answer_ok _ a)); [apply gpart_undef| exact Hk].
Qed.

Lemma cache_dealloc_part : forall R (P : R -> Prop) st c (k : astate -> AM R),
  gpart P (k (cache_dealloc_st st c)) -> gpart P (cache_dealloc st c k).
Proof using.
  intros R P st c k. unfold cache_dealloc, cache_dealloc_st. cbv zeta.
  destruct (c_count (get_cls (init_cache st) c) =? max_count (init_cache st) c); intros Hk; [|exact Hk].
  apply ensure_part. cbn [negb]. exact Hk.
Qed.

Lemma large_dealloc_part : forall R (P : R -> Prop) st mb ms (k : astate -> AM R),
  gpart P (k (large_dealloc_st st)) -> gpart P (large_dealloc st mb ms k).
Proof using.
  intros R P st mb ms k Hk. unfold large_dealloc, poison0, release_shadow, large_dealloc_st in *. cbv zeta.
  assert (U : gpart P (ev (AMunmap mb ms) (fun r =>
                if r =? 0 then k (set_nsec (a_nsec st - 1) st)
                else if is_err r then aundef_ USpin (k (set_nsec (a_nsec st - 1) st))
                else aundef_ UBadAnswer (k (set_nsec (a_nsec st - 1) st))))).
  { unfold ev. cbn [gpart]. intros a Ha. cbn in Ha. subst a. exact Hk. }
  destruct (_ <? _); [unfold ev at 1; cbn [gpart]; intros _ _; exact U| exact U].
Qed.

Lemma recycle_chunk_part : forall R (P : R -> Prop) st ch (k : astate -> AM R),
  gpart P (k (recycle_chunk_st st ch)) -> gpart P (recycle_chunk st ch k).
Proof using.
  intros R P st [c n|mb ms n] k H; cbn [recycle_chunk recycle_chunk_st] in *;
    [apply cache_dealloc_part| apply large_dealloc_part]; exact H.
Qed.

Lemma recycle_chunks_part : forall R (P : R -> Prop) l st (k : astate -> AM R),
  gpart P (k (recycle_chunks_st st l)) -> gpart P (recycle_chunks st l k).
Proof using.
  induction l as [|ch l IH]; intros st k H; cbn [recycle_chunks recycle_chunks_st] in *; [exact H|].
  apply recycle_chunk_part. apply IH. exact H.
Qed.

Lemma do_recycle_part : forall R (P : R -> Prop) bs st (k : astate -> AM R),
  gpart P (k (do_recycle_st st bs)) -> gpart P (do_recycle st bs k).
Proof using.
  induction bs as [|b bs IH]; intros st k H; cbn [do_recycle do_recycle_st] in *; [exact H|].
  apply recycle_chunks_part. apply cache_dealloc_part. apply IH. exact H.
Qed.

Lemma recycle_part : forall R (P : R -> Prop) st min (k : astate -> AM R),
  gpart P (k (recycle_st st min)) -> gpart P (recycle st min k).
Proof using.
  intros R P st min k. unfold recycle, recycle_st, recycle_split. cbv zeta.
  destruct (a_qglob_bytes st <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st))); [intros _; apply gpart_undef|].
  destruct (if _ && _ then _ else _) as [[gl ex] exb].
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min) as [[taken rest] b2].
  destruct (min <? b2); [intros _; apply gpart_undef|].
  intros H. apply do_recycle_part. exact H.
Qed.

Lemma drain_part : forall R (P : R -> Prop) st (k : astate -> AM R),
  gpart P (k (drain_st st)) -> gpart P (drain st k).
Proof using.
  intros R P st k. unfold drain, drain_st, drain_xfer. cbv zeta.
  destruct (Q_MAX <? _); intros H; [apply recycle_part|]; exact H.
Qed.

(** populate_free_array: the free count and the carved bytes grow by the same chunks; a carve maps at most the
    shortfall rounded up *)
Definition PopRel (size req : Z) (r r' : aclass) : Prop :=
  exists q, c_num_freed r' = c_num_freed r + q /\ c_allocated_user r' = c_allocated_user r + q * size
    /\ c_count r' = c_count r
    /\ (c_mapped_user r' = c_mapped_user r \/ c_mapped_user r' <= c_allocated_user r + req * size + K_USER_MAP).

Lemma populate_part : forall R (P : R -> Prop) st c req (k : astate -> bool -> AM R),
  (forall r', PopRel (size_of_class c) req (get_cls st c) r' -> gpart P (k (put_cls c r' st) true)) ->
  gpart P (populate_free_array st c req k).
Proof using.
  intros R P st c req k Hk. unfold populate_free_array. cbv zeta.
  set (r := get_cls st c) in *. set (size := size_of_class c) in *.
  assert (AM : forall st1 (r1 : aclass),
      get_cls st1 c = r1 -> (forall r'', put_cls c r'' st1 = put_cls c r'' st) ->
      c_count r1 = c_count r -> c_num_freed r1 = c_num_freed r -> c_allocated_user r1 = c_allocated_user r ->
      (c_mapped_user r1 = c_mapped_user r \/ c_mapped_user r1 <= c_allocated_user r + req * size + K_USER_MAP) ->
      gpart P (ensure_free_array st1 c (c_num_freed (get_cls st1 c)
                + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size)
               (fun st2 ok =>
                  if negb ok then k st2 false
                  else k (put_cls c (cls_set_allocated_user
                                       (c_allocated_user (get_cls st2 c)
                                        + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size * size)
                                       (cls_set_num_freed (c_num_freed (get_cls st1 c)
                                          + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size)
                                          (get_cls st2 c))) st2) true))).
  { intros st1 r1 E1 HP C1 N1 A1 M1. rewrite E1.
    set (q := (c_mapped_user r1 - c_allocated_user r1) / size).
    apply ensure_part. cbn [negb]. rewrite put_cls_ensure, HP.
    destruct (get_cls_ensure_eq st1 c (c_num_freed r1 + q)) as (G1 & G2 & G3 & G4 & _). rewrite E1 in G1, G2, G3, G4.
    apply Hk. exists q.
    cbn [c_num_freed c_count c_allocated_user c_mapped_user cls_set_allocated_user cls_set_num_freed].
    rewrite G2, G3, G4. split; [lia|]. split; [lia|]. split; [lia|]. exact M1. }
  destruct (Z.leb_spec (c_allocated_user r + req * size) (c_mapped_user r)).
  - apply (AM st r); auto.
  - destruct (K_FREEARR_OFF <? _); [apply gpart_undef|]. destruct (UWIN <? _); [apply gpart_undef|].
    unfold ev. cbn [gpart]. intros a Ha. rewrite (good_map_noerr _ _ _ _ _ Ha).
    destruct (negb (fixed_answer_ok _ a)); [apply gpart_undef|].
    apply (AM (put_cls c (cls_set_mapped_user (c_mapped_user r + rup (c_allocated_user r + req * size - c_mapped_user r)
                                                                    K_USER_MAP) r) st)
              (cls_set_mapped_user (c_mapped_user r + rup (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP) r)).
    + apply get_put_eq.
    + intros r''. apply put_put.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + right. cbn [c_mapped_user cls_set_mapped_user].
      pose proof (rup_le (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP ltac:(unfold K_USER_MAP; lia)).
      lia.
Qed.

Lemma cache_alloc_part : forall R (P : R -> Prop) st c (k : astate -> bool -> AM R),
  0 <= c_count (get_cls st c) ->
  (forall st1 r', (st1 = st \/ st1 = init_cache st) -> CARel c (get_cls st c) r' -> gpart P (k (put_cls c r' st1) true)) ->
  gpart P (cache_alloc st c k).
Proof using.
  intros R P st c k Hc0 Hk. unfold cache_alloc. cbv zeta.
  rewrite ?max_count_init_cache, ?get_cls_init_cache.
  destruct (Z.ltb_spec 0 (c_count (get_cls st c))) as [Hpos|Hz].
  - apply Hk; [left; reflexivity|]. unfold CARel.
    cbn [c_allocated_user c_num_freed c_count c_mapped_user cls_set_count]. split; [lia| left; reflexivity].
  - assert (C0 : c_count (get_cls st c) = 0) by lia.
    destruct (Z.leb_spec (max_cached c / 2) (c_num_freed (get_cls st c))) as [Hle|Hgt].
    + destruct (Z.ltb_spec (c_num_freed (get_cls st c)) (max_cached c / 2)); [lia|].
      apply Hk; [right; reflexivity|]. unfold CARel.
      cbn [c_allocated_user c_num_freed c_count c_mapped_user cls_set_count cls_set_num_freed].
      split; [rewrite C0; lia| left; reflexivity].
    + apply populate_part. intros r2 (q & Q1 & Q2 & Q3 & Q4). rewrite get_cls_init_cache in Q1, Q2, Q3, Q4.
      cbv beta iota. rewrite get_put_eq.
      destruct (Z.ltb_spec (c_num_freed r2) (max_cached c / 2)); [apply gpart_undef|].
      rewrite put_put. apply Hk; [right; reflexivity|]. unfold CARel.
      cbn [c_allocated_user c_num_freed c_count c_mapped_user cls_set_count cls_set_num_freed].
      split; [rewrite Q1, Q2, C0; lia|].
      destruct Q4 as [Q4|Q4]; [left; exact Q4| right; split; [exact C0| exact Q4]].
Qed.

(** large_alloc: the class records never move *)
Lemma large_alloc_part : forall R (P : R -> Prop) RESV st n (k : astate -> option achunk -> AM R),
  (forall st1 mb, (st1 = set_nsec (a_nsec st + 1) st
                   \/ st1 = set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st)) ->
     gpart P (k st1 (Some (CSec mb (sec_map_size n) n)))) ->
  gpart P (large_alloc ATOP RESV st n k).
Proof using.
  intros R P RESV st n k Hk. unfold large_alloc. cbv zeta. unfold ev. cbn [gpart]. intros mb Hmb.
  destruct (negb (mmap_answer_ok _ _ mb)); [apply gpart_undef|]. rewrite (good_map_noerr _ _ _ _ _ Hmb).
  destruct (negb (avoids_all _ _ _)); [apply gpart_undef|].
  destruct (a_nsec st =? a_nres st).
  - destruct (K_PTRARR_RESERVE <? _); [apply gpart_undef|]. cbn [gpart]. intros a Ha.
    destruct (negb (fixed_answer_ok _ a)); [apply gpart_undef|]. rewrite (good_map_noerr _ _ _ _ _ Ha).
    apply Hk. right. reflexivity.
  - apply Hk. left. reflexivity.
Qed.

(** ** malloc *)
Lemma amalloc_part : forall RESV st n H,
  ahw st -> hw_ok H st -> nfresh st -> 0 <= n ->
  (is_primary n = true -> 0 <= c_count (get_cls st (class_id (needed_size n)))
                          /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n))) ->
  gpart (fun r => ahw (fst r) /\ hw_ok H (fst r)) (amalloc ATOP RESV st n).
Proof using.
  intros RESV st n H A HW Hfr Hn Hprim. unfold amalloc. cbv zeta.
  destruct ((2^40 <? n) || (2^40 <? needed_size n)); [cbn; split; assumption|].
  destruct (is_primary n) eqn:Hp.
  - destruct (Hprim eq_refl) as [Hc0 Hcap].
    pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. destruct F as (F1 & _).
    set (c := class_id (needed_size n)) in *.
    apply cache_alloc_part; [exact Hc0|]. intros st1 r' E1 HR. cbv beta iota. cbn [gpart fst].
    set (s1 := put_cls c r' st1).
    assert (GC : forall c0, c0 <> c -> get_cls s1 c0 = get_cls st c0)
      by (intros c0 NE; unfold s1; rewrite get_put_ne by (intros E; apply NE; symmetry; exact E);
          destruct E1 as [->| ->]; [reflexivity| apply get_cls_init_cache]).
    assert (RK : rkeep st s1)
      by (unfold s1; eapply rkeep_trans; [destruct E1 as [->| ->]; [apply rkeep_refl| apply rkeep_init_cache]|
                                          apply rkeep_put]).
    assert (Fr1 : nfresh s1)
      by (destruct RK as (_ & _ & _ & K4 & K5 & _); intros i ch Hi; rewrite K5; rewrite K4 in Hi; exact (Hfr i ch Hi)).
    pose proof (achunks_finish s1 (CPrim c n) Fr1) as PA. rewrite (achunks_rkeep _ _ RK) in PA.
    assert (HH : forall c0, held (set_next (N.succ (a_next s1)) (set_live (<[a_next s1 := CPrim c n]> (a_live s1)) s1)) [] 0 c0
                            = held st [] 0 c0 + (if c0 =? c then 1 else 0)).
    { intros c0. unfold held. rewrite <- (nprim_perm c0 _ _ PA). rewrite !nprim_app, nprim_cons. cbn [cprim].
      rewrite nprim_nil. unfold nbat. cbn [a_qloc a_qglob set_next set_live].
      destruct RK as (_ & _ & _ & _ & _ & K6 & _ & K8 & _). rewrite K6, K8.
      destruct (Z.eqb_spec c c0), (Z.eqb_spec c0 c); try lia; destruct (c0 =? K_BATCH_CLASS); lia. }
    split.
    + apply (ahwx_out st _ [] 0 [] 0 c r'); [lia| exact A| unfold s1; apply get_put_eq| exact GC| exact HR| exact HH].
    + apply (hw_ok_out H st _ [] 0 c r'); [lia| exact HW| exact A| exact Hcap| unfold s1; apply get_put_eq| exact GC|
                                            exact HR].
  - apply large_alloc_part. intros st1 mb E1. cbv beta iota. unfold poison0. cbn [gpart fst].
    assert (S1 : (forall c0, get_cls st1 c0 = get_cls st c0) /\ a_live st1 = a_live st /\ a_next st1 = a_next st
                 /\ a_qloc st1 = a_qloc st /\ a_qglob st1 = a_qglob st)
      by (destruct E1 as [-> | ->]; repeat split; reflexivity).
    destruct S1 as (GC & L1 & N1 & QL1 & QG1).
    assert (Fr1 : nfresh st1) by (intros i ch Hi; rewrite N1; rewrite L1 in Hi; exact (Hfr i ch Hi)).
    pose proof (achunks_finish st1 (CSec mb (sec_map_size n) n) Fr1) as PA.
    assert (AC : achunks st1 = achunks st) by (unfold achunks; rewrite L1, QL1, QG1; reflexivity).
    rewrite AC in PA.
    split.
    + assert (A' : ahwx st [CSec mb (sec_map_size n) n] 0).
      { intros c0 Hc0. replace (held st [CSec mb (sec_map_size n) n] 0 c0) with (held st [] 0 c0); [apply A; exact Hc0|].
        unfold held. rewrite !nprim_app, nprim_cons, nprim_nil. cbn [cprim]. lia. }
      apply (ahwx_move st _ [CSec mb (sec_map_size n) n] 0 [] 0); [intros c0; cbn [set_next set_live]; apply GC| exact PA| |
                                                                    exact A'].
      destruct E1 as [-> | ->]; reflexivity.
    + intros c0 Hc0. destruct E1 as [-> | ->]; exact (HW c0 Hc0).
Qed.

(** ** free *)
Lemma after_part : forall H (st2 : astate),
  Forall chunk_ok (achunks st2) -> ahw st2 -> hw_ok H st2 ->
  gpart (fun st' => ahw st' /\ hw_ok H st')
        (if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2).
Proof using.
  intros H st2 F A HW. destruct (Q_CACHE <? a_qloc_bytes st2).
  - apply drain_part. cbn [gpart aret]. split; [apply ahw_drain_st; assumption|].
    eapply hw_ok_mkeep; [apply mkeep_drain| exact HW].
  - cbn [gpart aret]. split; assumption.
Qed.

Lemma afree_part : forall st id ch H,
  ahw st -> hw_ok H st -> Forall chunk_ok (achunks st) -> (a_live st) !! id = Some ch ->
  0 <= c_count (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
  gpart (fun st' => ahw st' /\ hw_ok H st') (afree st (Some id)).
Proof using.
  intros st id ch H A HW F Hlive Hc0 Hcap. unfold afree. rewrite Hlive. cbv zeta.
  set (s1 := set_live (delete id (a_live st)) st).
  assert (PL : Permutation (achunks st ++ []) (achunks s1 ++ [ch])).
  { unfold achunks, s1. cbn [a_live a_qloc a_qglob set_live]. rewrite app_nil_r.
    pose proof (map_to_list_delete (a_live st) id ch Hlive) as PM.
    apply (Permutation_map snd) in PM. cbn [map snd] in PM.
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_sym; exact PM|].
    cbn [app]. rewrite app_assoc. apply Permutation_cons_append. }
  assert (A1 : ahwx s1 [ch] 0) by (apply (ahwx_move st s1 [] 0); [reflexivity| exact PL| reflexivity| exact A]).
  assert (F1 : Forall chunk_ok (achunks s1 ++ [ch])) by (eapply Permutation_Forall; [exact PL| rewrite app_nil_r; exact F]).
  assert (HB : held s1 [ch] 0 K_BATCH_CLASS = held st [] 0 K_BATCH_CLASS).
  { unfold held. rewrite <- (nprim_perm _ _ _ PL). reflexivity. }
  destruct (chunk_size ch <=? Q_MAX); [|apply gpart_undef].
  unfold enqueue. cbv zeta.
  (* a new batch: one chunk of the batch class leaves its cache *)
  assert (NB : gpart (fun st' => ahw st' /\ hw_ok H st')
                 (cache_alloc s1 K_BATCH_CLASS (fun st1 ok =>
                    if negb ok then aundef_ USpin
                      (if Q_CACHE <? a_qloc_bytes st1 then drain st1 (fun st3 => aret st3) else aret st1)
                    else (fun st2 => if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2)
                           (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                     (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))).
  { apply cache_alloc_part; [exact Hc0|]. intros st1 r' E1 HR. cbn [negb]. cbv beta.
    set (s3 := put_cls K_BATCH_CLASS r' st1).
    set (nbt := mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]).
    assert (RK : rkeep s1 st1) by (destruct E1 as [->| ->]; [apply rkeep_refl| apply rkeep_init_cache]).
    pose proof RK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    assert (GC : forall c0, c0 <> K_BATCH_CLASS ->
                 get_cls (set_qloc (a_qloc s3 ++ [nbt]) (a_qloc_bytes s3 + chunk_size ch + Q_BATCH_BYTES) s3) c0
                 = get_cls s1 c0).
    { intros c0 NE. change (get_cls (set_qloc _ _ s3) c0) with (get_cls s3 c0). unfold s3.
      rewrite get_put_ne by (intros E; apply NE; symmetry; exact E).
      destruct E1 as [->| ->]; [reflexivity| apply get_cls_init_cache]. }
    assert (PA : Permutation (achunks s1 ++ [ch])
                   (achunks (set_qloc (a_qloc s3 ++ [nbt]) (a_qloc_bytes s3 + chunk_size ch + Q_BATCH_BYTES) s3) ++ [])).
    { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc s3 put_cls set_cls]. rewrite K4, K6, K8, app_nil_r.
      rewrite <- app_assoc. apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map b_chunks nbt app].
      rewrite <- !app_assoc. apply Permutation_app_head. cbn [app]. apply Permutation_sym, Permutation_cons_append. }
    assert (HH : forall c0, held (set_qloc (a_qloc s3 ++ [nbt]) (a_qloc_bytes s3 + chunk_size ch + Q_BATCH_BYTES) s3) [] 0 c0
                            = held s1 [ch] 0 c0 + (if c0 =? K_BATCH_CLASS then 1 else 0)).
    { intros c0. unfold held. rewrite <- (nprim_perm c0 _ _ PA). unfold nbat.
      cbn [a_qloc a_qglob set_qloc s3 put_cls set_cls]. rewrite K6, K8, !length_app. cbn [length].
      destruct (c0 =? K_BATCH_CLASS); lia. }
    apply after_part.
    - rewrite <- (app_nil_r (achunks _)). eapply Permutation_Forall; [exact PA| exact F1].
    - apply (ahwx_out s1 _ [ch] 0 [] 0 K_BATCH_CLASS r'); [unfold K_BATCH_CLASS; lia| exact A1| | exact GC| | exact HH].
      + change (get_cls (set_qloc _ _ s3) K_BATCH_CLASS) with (get_cls s3 K_BATCH_CLASS). unfold s3. apply get_put_eq.
      + change (get_cls s1 K_BATCH_CLASS) with (get_cls st K_BATCH_CLASS). exact HR.
    - apply (hw_ok_out H s1 _ [ch] 0 K_BATCH_CLASS r'); [unfold K_BATCH_CLASS; lia| exact HW| exact A1| rewrite HB; exact Hcap|
                                                         | exact GC|].
      + change (get_cls (set_qloc _ _ s3) K_BATCH_CLASS) with (get_cls s3 K_BATCH_CLASS). unfold s3. apply get_put_eq.
      + change (get_cls s1 K_BATCH_CLASS) with (get_cls st K_BATCH_CLASS). exact HR. }
  destruct (rev (a_qloc s1)) as [|b rl] eqn:ER; [exact NB|].
  destruct (b_count b =? Q_BATCH); [exact NB|].
  (* appended to the last batch: no class record moves *)
  assert (QL : a_qloc s1 = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc s1)), ER; reflexivity).
  set (b' := mkABatch (b_count b + 1) (b_size b + chunk_size ch) (ch :: b_chunks b)).
  assert (PA : Permutation (achunks s1 ++ [ch]) (achunks (set_qloc (rev (b' :: rl)) (a_qloc_bytes s1 + chunk_size ch) s1) ++ [])).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc rev]. rewrite QL, app_nil_r, <- app_assoc.
    apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map]. unfold b'. cbn [b_chunks].
    rewrite !app_nil_r, <- !app_assoc. cbn [app]. apply Permutation_app_head.
    rewrite app_assoc. apply Permutation_sym, Permutation_cons_append. }
  apply after_part.
  - rewrite <- (app_nil_r (achunks _)). eapply Permutation_Forall; [exact PA| exact F1].
  - apply (ahwx_move s1 _ [ch] 0 [] 0); [reflexivity| exact PA| | exact A1].
    unfold nbat. cbn [a_qloc a_qglob set_qloc rev]. rewrite QL, !length_app. cbn [length]. lia.
  - intros c0 Hc1. change (get_cls (set_qloc _ _ s1) c0) with (get_cls st c0). apply HW. exact Hc1.
Qed.

End Part.

(** ** the statements *)

Theorem hw_init : HW_INIT.
Proof.
  intros sb pa. split.
  - intros c Hc. unfold held, nbat, achunks, get_cls. cbn [ainit a_cls a_live a_qloc a_qglob app flat_map].
    rewrite lookup_empty, map_to_list_empty. cbn. destruct (c =? K_BATCH_CLASS); reflexivity.
  - intros H HP c Hc. unfold get_cls. cbn [ainit a_cls]. rewrite lookup_empty. cbn [default c_mapped_user aclass0].
    pose proof (size_of_class_ge32 c Hc). pose proof (HP c). pose proof (max_cached_range c).
    assert (0 <= max_cached c / 2) by (apply Z.div_pos; lia). unfold K_USER_MAP. nia.
Qed.

Theorem hw_malloc : forall AV ATOP, HW_MALLOC AV ATOP.
Proof.
  intros AV ATOP RESV st n H HK A HW Hn Hprim Hsec.
  pose proof (amalloc_keeps AV ATOP RESV st n HK Hn (fun E => proj1 (Hprim E)) Hsec) as G.
  pose proof HK as (_ & (_ & _ & _ & _ & _ & W6) & _ & _ & Hfr).
  assert (Pt : gpart AV ATOP (fun r => ahw (fst r) /\ hw_ok H (fst r)) (amalloc ATOP RESV st n)).
  { apply amalloc_part; [exact A| exact HW| exact Hfr| exact Hn|].
    intros Hp. destruct (Hprim Hp) as [_ Hcap]. split; [|exact Hcap].
    pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. destruct F as (F1 & _).
    destruct (W6 (class_id (needed_size n)) ltac:(lia)) as (_ & _ & _ & C4 & _). lia. }
  pose proof (gpart_and AV ATOP _ _ _ _ _ G Pt) as GG.
  exact (gtotal_mono AV ATOP _ _ _ _ 3 3 (fun r Hr => Hr) (le_n 3) GG).
Qed.

Theorem hw_free : forall AV ATOP, HW_FREE AV ATOP.
Proof.
  intros AV ATOP st id ch H HK A HW Hlive Hn Hroom Hcap.
  destruct (afree_keeps AV ATOP st id ch HK Hlive Hn Hroom) as [m G].
  pose proof HK as (_ & (_ & _ & _ & _ & _ & W6) & _ & (C1 & _) & _).
  assert (Pt : gpart AV ATOP (fun st' => ahw st' /\ hw_ok H st') (afree st (Some id))).
  { apply (afree_part AV ATOP st id ch); [exact A| exact HW| rewrite app_nil_r in C1; exact C1| exact Hlive| | exact Hcap].
    destruct (W6 K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS; lia)) as (_ & _ & _ & C4 & _). lia. }
  exists m. pose proof (gpart_and AV ATOP _ _ _ _ _ G Pt) as GG.
  exact (gtotal_mono AV ATOP _ _ _ _ m m (fun r Hr => match Hr with conj (conj X1 X2) YZ => conj X1 (conj X2 YZ) end) (le_n m) GG).
Qed.
