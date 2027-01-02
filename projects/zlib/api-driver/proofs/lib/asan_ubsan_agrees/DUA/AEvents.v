(*           (ASan row, 7a' / 7b'; trial, union library e1/envuni): the events the ASan allocator model raises on its
   malloc / free paths (Spec/AsanCtrl, lines 270 / 294 / 355: fixed read-write maps; 345: one anonymous read-write map
   at hint 0; AUndef), so DUA/AStot.amembed_stot's kernel obligation is owed only for these. Each map carries the
   representability facts the kernel side needs (a positive length below 2^63, a non-negative fixed address); they hold
   under the class / pointer-array facts the lemmas take, which the allocator's room invariants (AsanCtrlProps.cls_room,
   addr_ok, sec_room) imply. No munmap: the model's quarantine never recycles (drain refuses past Q_MAX, AsanCtrl 458),
   so large_dealloc is unreachable from afree. Structural lemmas in the style of Spec/AsanCtrlProps' tdepth lemmas.
   mmap-port (K),             under M2 drain recycles, so drain_ev / afree_ev were false and are removed; the free's
   events (its munmaps and madvises included) are DUA/AFreeKE's good-path ones. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import AStot.
Import ListNotations.
Open Scope Z_scope.

Definition EV_A (e : aev) : Prop :=
  match e with
  | AMmap ad l p f => p = PROT_RW /\ 0 < l < 2^63 /\ ((ad = 0 /\ f = F_ANON) \/ (0 <= ad /\ f = F_FIXED))
  | AUndef _ => True
  | _ => False
  end.

#[local] Notation TE := (tevents EV_A).

Lemma te_ret : forall R (r : R), TE (SRet r).
Proof. intros; exact I. Qed.

Ltac te_peel :=
  lazymatch goal with
  | |- True => exact I
  | |- forall _, _ => intros ?
  | |- _ /\ _ => split
  | |- EV_A _ => cbn [EV_A]; first [exact I | split; [reflexivity|]; split; [try unfold K_PTRARR_COMMIT; lia|];
                                    first [left; split; reflexivity | right; split; [lia|reflexivity]]]
  | |- TE (poison0 _ _ _) => unfold poison0
  | |- TE (SRet _) => exact I
  | |- TE (aundef_ _ _) => unfold aundef_; cbn [tevents]
  | |- TE (SVis _ _) => cbn [tevents]
  | |- TE (ev _ _) => unfold ev at 1; cbn [tevents]
  | |- TE (aret _) => exact I
  | |- TE (if ?b then _ else _) => destruct b
  | |- TE (match ?x with _ => _ end) => destruct x
  | |- TE (let '(_, _) := ?x in _) => destruct x as [[? ?] ?]
  end.
Ltac te_crush H := cbv beta iota zeta; repeat first [ solve [apply H] | te_peel ].
Ltac if_eqn E := match goal with |- TE (if ?b then _ else _) => destruct b eqn:E end.

Lemma ensure_free_array_ev : forall R st c nf (k : astate -> bool -> AM R),
  0 <= region_beg st c -> 0 <= c_mapped_free_array (get_cls st c) ->
  (forall st' b, TE (k st' b)) -> TE (ensure_free_array st c nf k).
Proof.
  intros R st c nf k Hb Hf H. unfold ensure_free_array. cbv zeta.
  if_eqn E1; [apply H|]. if_eqn E2; [te_crush H|].
  apply Z.leb_gt in E1. apply Z.ltb_ge in E2.
  pose proof (rup_ge (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)).
  unfold ev at 1. cbn [tevents]. split.
  - cbn [EV_A]. unfold K_FREEARR_MAX, K_FREEARR_OFF in *. split; [reflexivity|]. split; [lia|]. right. split; [lia|reflexivity].
  - intros a. te_crush H.
Qed.

Lemma populate_ev : forall R st c rq (k : astate -> bool -> AM R),
  0 <= region_beg st c -> 0 <= c_mapped_user (get_cls st c) -> 0 <= c_mapped_free_array (get_cls st c) ->
  (forall st' b, TE (k st' b)) -> TE (populate_free_array st c rq k).
Proof.
  intros R st c rq k Hb Hu Hf H. unfold populate_free_array. cbv zeta.
  if_eqn E1; [apply ensure_free_array_ev; [exact Hb| exact Hf| intros; te_crush H]|].
  if_eqn E2; [te_crush H|]. if_eqn E3; [te_crush H|].
  apply Z.leb_gt in E1. apply Z.ltb_ge in E2. apply Z.ltb_ge in E3.
  match goal with |- TE (ev (AMmap _ (rup ?x K_USER_MAP) _ _) _) =>
    pose proof (rup_ge x K_USER_MAP ltac:(unfold K_USER_MAP; lia)) end.
  unfold ev at 1. cbn [tevents]. split.
  - cbn [EV_A]. unfold UWIN, K_USER_MAP in *. split; [reflexivity|]. split; [lia|]. right. split; [lia|reflexivity].
  - intros a. if_eqn E4; [te_crush H|]. if_eqn E5; [apply H|].
    apply ensure_free_array_ev; [rewrite region_beg_put; exact Hb| rewrite get_put_eq; exact Hf| intros; te_crush H].
Qed.

Lemma cache_alloc_ev : forall R st c (k : astate -> bool -> AM R),
  0 <= region_beg st c -> 0 <= c_mapped_user (get_cls st c) -> 0 <= c_mapped_free_array (get_cls st c) ->
  (forall st' b, TE (k st' b)) -> TE (cache_alloc st c k).
Proof.
  intros R st c k Hb Hu Hf H. unfold cache_alloc. cbv zeta.
  if_eqn E1; [apply H|]. if_eqn E2; [te_crush H|].
  apply populate_ev; [rewrite region_beg_init_cache; exact Hb| rewrite get_cls_init_cache; exact Hu|
                      rewrite get_cls_init_cache; exact Hf| intros; te_crush H].
Qed.

Lemma large_alloc_ev : forall R ATOP RESV st m (k : astate -> option achunk -> AM R),
  0 < sec_map_size m < 2^63 -> 0 <= a_ptr_array st + 8 * a_nres st ->
  (forall st' o, TE (k st' o)) -> TE (large_alloc ATOP RESV st m k).
Proof. intros R ATOP RESV st m k Hm Hp H. unfold large_alloc. te_crush H. Qed.

Lemma rz_size_nonneg : forall n, 0 <= rz_size n.
Proof.
  intros n. unfold rz_size. rewrite Z.shiftl_mul_pow2 by (pose proof (rz_log_range n); lia).
  apply Z.mul_nonneg_nonneg; [lia| apply Z.pow_nonneg; lia].
Qed.

(** malloc: the class facts of every class (cls_room gives them) and the pointer array's next slot address *)
Lemma amalloc_ev : forall ATOP RESV st n,
  0 <= n -> 0 <= a_space_beg st -> 0 <= a_ptr_array st + 8 * a_nres st ->
  (forall c, 0 <= c_mapped_user (get_cls st c) /\ 0 <= c_mapped_free_array (get_cls st c)) ->
  TE (amalloc ATOP RESV st n).
Proof.
  intros ATOP RESV st n Hn Hs Hp Hc. unfold amalloc. cbv zeta.
  if_eqn E0; [exact I|]. apply Bool.orb_false_iff in E0 as [_ E0]. apply Z.ltb_ge in E0.
  destruct (is_primary n) eqn:Hpr.
  - pose proof (primary_class_facts n Hn Hpr) as F. cbv zeta in F. destruct F as ([F1 _] & _).
    destruct (Hc (class_id (needed_size n))) as [Hu Hf].
    apply cache_alloc_ev; [unfold region_beg, K_REGION; lia| exact Hu| exact Hf|].
    intros st' b. destruct b; [|exact I]. te_crush te_ret.
  - assert (Hns : 65536 < needed_size n).
    { unfold needed_size. rewrite Hpr. unfold is_primary, K_MAX_SIZE in Hpr. apply Z.leb_gt in Hpr.
      pose proof (rz_size_nonneg n). lia. }
    pose proof (rup_ge (needed_size n) PG ltac:(unfold PG; lia)). pose proof (rup_le (needed_size n) PG ltac:(unfold PG; lia)).
    apply large_alloc_ev; [unfold sec_map_size, PG in *; lia| exact Hp|].
    intros st' [ch|]; [|exact I]. te_crush te_ret.
Qed.

Lemma enqueue_ev : forall R st ch (k : astate -> AM R),
  0 <= region_beg st K_BATCH_CLASS -> 0 <= c_mapped_user (get_cls st K_BATCH_CLASS) ->
  0 <= c_mapped_free_array (get_cls st K_BATCH_CLASS) ->
  (forall st', TE (k st')) -> TE (enqueue st ch k).
Proof.
  intros R st ch k Hb Hu Hf H. unfold enqueue. cbv zeta.
  assert (NB : TE (cache_alloc st K_BATCH_CLASS (fun st1 ok =>
                 if negb ok then aundef_ USpin (k st1)
                 else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                  (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))).
  { apply cache_alloc_ev; [exact Hb| exact Hu| exact Hf| intros; te_crush H]. }
  destruct (rev (a_qloc st)) as [|b rl]; [exact NB|]. destruct (b_count b =? Q_BATCH); [exact NB| apply H].
Qed.

