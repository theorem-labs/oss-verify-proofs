(*         (side-2 MODEL-OK, HighWaterA's companion r1,           ; for          's MokInvA `within`, note       ):
   each class's FREE ARRAY stays within 4 bytes a carved chunk plus a refill and one map unit -
   [fa_ok st]: c_mapped_free_array <= 4 * (c_allocated_user / size_of_class c + 8) + K_FREEARR_MAP - kept by amalloc
   and afree beside HighWaterA (statements HW_MALLOC_FA / HW_FREE_FA), and with hw_ok the bound a class's whole
   carving (user bytes + free array) obeys ([cls_carved_le]). ensure_free_array maps rup (4 * nf, 256 KiB) for the
   free count nf it grows to; by HighWaterA's conservation nf * size <= c_allocated_user, which only grows. The walks
   reuse HighWaterA's gpart lemmas; populate / cache_alloc get their twins with the free array in the relation. NEW. *)
(*          r2 port (             ): tree T's text          with one change, Proof using. on the 5 lemmas of Section Part2 (the variable use Set Suggest Proof Using printed: none beyond each statement), so the closed statements stay T's. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require Import HighWaterA.
Import ListNotations.
Local Open Scope Z_scope.

(** each class's free array: 4 bytes a carved chunk, a refill's slack, one map unit *)
Definition fa_ok (st : astate) : Prop :=
  forall c, 1 <= c <= 31 ->
    c_mapped_free_array (get_cls st c) <= 4 * (c_allocated_user (get_cls st c) / size_of_class c + 8) + K_FREEARR_MAP.

(** a class's whole carving under a cap H (HighWaterA.hw_ok's bound, and the free array for it) *)
Definition cls_carve_max (H : Z -> Z) (c : Z) : Z :=
  let u := (H c + max_cached c / 2) * size_of_class c + K_USER_MAP in
  u + 4 * (u / size_of_class c + 8) + K_FREEARR_MAP.

Section FA.
Variable AV : list (Z * Z).
Variable ATOP : Z.

Definition HW_MALLOC_FA : Prop :=
  forall RESV st n H,
    akeep st -> ahw st -> hw_ok H st -> fa_ok st -> 0 <= n ->
    (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))
                            /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n))) ->
    (is_primary n = false -> sec_room st /\ AV = RESV ++ asec_ranges st
                             /\ exists a, good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a) ->
    gtotal AV ATOP (fun r => akeep (fst r) /\ ahw (fst r) /\ hw_ok H (fst r) /\ fa_ok (fst r))
      (amalloc ATOP RESV st n) 3.

Definition HW_FREE_FA : Prop :=
  forall st id ch H,
    akeep st -> ahw st -> hw_ok H st -> fa_ok st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
    cls_room (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
    exists n, gtotal AV ATOP (fun st' => akeep st' /\ incl (asec_ranges st') (asec_ranges st)
                                         /\ ahw st' /\ hw_ok H st' /\ fa_ok st') (afree st (Some id)) n.
End FA.

(* ================================================================================================================== *)
(** * Proofs *)

(** the counts stay non-negative on the recycle side (awf's, for states the walk passes through) *)
Definition cnt_ok (st : astate) : Prop := forall c, 1 <= c <= 31 -> 0 <= c_count (get_cls st c).
Definition cf (st : astate) : Prop := cnt_ok st /\ fa_ok st.

Lemma rup_fa : forall x a s, 0 < s -> x <= a / s + 8 ->
  rup (x * 4) K_FREEARR_MAP <= 4 * (a / s + 8) + K_FREEARR_MAP.
Proof. intros x a s Hs Hx. pose proof (rup_le (x * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)). lia. Qed.

Lemma fa_mono : forall m a a' s, 0 < s -> a <= a' -> m <= 4 * (a / s + 8) + K_FREEARR_MAP ->
  m <= 4 * (a' / s + 8) + K_FREEARR_MAP.
Proof. intros m a a' s Hs Ha Hm. pose proof (Z.div_le_mono a a' s Hs Ha). lia. Qed.

(** conservation gives the free count below the carved bytes *)
Lemma nf_le_alloc : forall st xs nb c, 1 <= c <= 31 -> 0 <= nb -> ahwx st xs nb -> 0 <= c_count (get_cls st c) ->
  c_num_freed (get_cls st c) * size_of_class c <= c_allocated_user (get_cls st c).
Proof.
  intros st xs nb c Hc Hnb A C. specialize (A c Hc). pose proof (size_of_class_ge32 c Hc).
  assert (0 <= held st xs nb c)
    by (unfold held, nbat; pose proof (nprim_nonneg c (achunks st ++ xs)); destruct (c =? K_BATCH_CLASS); lia).
  rewrite A. nia.
Qed.

Lemma cnt_cache_dealloc_eq : forall st c, 0 <= c_count (get_cls st c) ->
  0 <= c_count (get_cls (cache_dealloc_st st c) c).
Proof.
  intros st c H. unfold cache_dealloc_st. cbv zeta. rewrite !get_cls_init_cache, !max_count_init_cache.
  pose proof (max_cached_range c) as MC.
  destruct (Z.eqb_spec (c_count (get_cls st c)) (max_cached c)) as [FULL|NF].
  - rewrite get_put_eq. cbn [c_count cls_set_count cls_set_num_freed].
    destruct (get_cls_ensure_eq (init_cache st) c (c_num_freed (get_cls st c) + max_cached c / 2)) as (_ & E2 & _).
    rewrite !get_cls_init_cache in E2. rewrite E2.
    assert (max_cached c / 2 <= max_cached c) by (apply Z.div_le_upper_bound; lia). lia.
  - rewrite get_put_eq. cbn [c_count cls_set_count]. lia.
Qed.

Lemma cf_cache_dealloc : forall st c xs nb, 1 <= c <= 31 -> 0 <= nb -> ahwx st xs nb -> cf st ->
  cf (cache_dealloc_st st c).
Proof.
  intros st c xs nb Hc Hnb A (C & Fo).
  pose proof (nf_le_alloc st xs nb c Hc Hnb A (C c Hc)) as NF.
  pose proof (size_of_class_ge32 c Hc) as S32. pose proof (max_cached_range c) as MC.
  pose proof (get_cls_cache_dealloc_eq st c) as (_ & G2 & _ & _ & _ & _ & G7). cbv zeta in G2, G7.
  split; intros c' Hc'; (destruct (Z.eq_dec c c') as [<-|NE]; [| rewrite get_cls_cache_dealloc_ne by exact NE]).
  - apply cnt_cache_dealloc_eq. apply C. exact Hc.
  - apply C. exact Hc'.
  - rewrite G2. destruct G7 as [G7|G7]; rewrite G7; [apply Fo; exact Hc|].
    apply rup_fa; [lia|].
    assert (c_num_freed (get_cls st c) <= c_allocated_user (get_cls st c) / size_of_class c)
      by (apply Z.div_le_lower_bound; lia).
    assert (max_cached c / 2 <= 8) by (apply Z.div_le_upper_bound; lia). lia.
  - apply Fo. exact Hc'.
Qed.

Lemma cf_large_dealloc : forall st, cf st -> cf (large_dealloc_st st).
Proof. intros st H. exact H. Qed.

Lemma cf_recycle_chunks : forall l st xs nb,
  Forall chunk_ok l -> 0 <= nb -> ahwx st (l ++ xs) nb -> cf st -> cf (recycle_chunks_st st l).
Proof.
  induction l as [|ch l IH]; intros st xs nb F Hnb A H; cbn [recycle_chunks_st]; [exact H|].
  apply Forall_cons_iff in F as [F1 F2]. apply (IH _ xs nb F2 Hnb).
  - apply ahwx_recycle_chunk; [exact F1| exact A].
  - destruct ch as [c n|mb ms n]; cbn [recycle_chunk_st].
    + cbn [chunk_ok] in F1. apply (cf_cache_dealloc st c (CPrim c n :: l ++ xs) nb); assumption.
    + apply cf_large_dealloc. exact H.
Qed.

Lemma cf_do_recycle : forall bs st xs nb,
  Forall chunk_ok (flat_map b_chunks bs) -> 0 <= nb ->
  ahwx st (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + nb) -> cf st -> cf (do_recycle_st st bs).
Proof.
  induction bs as [|b bs IH]; intros st xs nb F Hnb A H; cbn [do_recycle_st]; [exact H|].
  cbn [flat_map] in F, A. apply Forall_app in F as [F1 F2].
  assert (A0 : ahwx st (rev (b_chunks b) ++ (flat_map b_chunks bs ++ xs)) (Z.of_nat (length bs) + 1 + nb)).
  { apply (ahwx_move st st ((b_chunks b ++ flat_map b_chunks bs) ++ xs) (Z.of_nat (length (b :: bs)) + nb));
      [reflexivity| | | exact A].
    - apply Permutation_app_head. rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_tail.
      apply Permutation_rev.
    - cbn [length]. lia. }
  assert (FR : Forall chunk_ok (rev (b_chunks b))) by (eapply Permutation_Forall; [apply Permutation_rev| exact F1]).
  set (s1 := recycle_chunks_st st (rev (b_chunks b))).
  assert (A1 : ahwx s1 (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb))
    by (apply ahwx_recycle_chunks; assumption).
  assert (H1 : cf s1) by (apply (cf_recycle_chunks _ st (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb));
                          [exact FR| lia| exact A0| exact H]).
  apply (IH _ xs nb F2 Hnb).
  - apply (ahwx_cache_dealloc _ K_BATCH_CLASS (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb));
      [unfold K_BATCH_CLASS; lia| exact A1|].
    intros c'. unfold held. destruct (c' =? K_BATCH_CLASS); lia.
  - apply (cf_cache_dealloc s1 K_BATCH_CLASS (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb));
      [unfold K_BATCH_CLASS; lia| lia| exact A1| exact H1].
Qed.

Lemma cf_recycle_st : forall st min, Forall chunk_ok (achunks st) -> ahw st -> cf st -> cf (recycle_st st min).
Proof.
  intros st min F A H. rewrite recycle_st_eq. destruct (recycle_split st min) as [[rest b2] bs] eqn:ES. cbn [fst snd].
  destruct (recycle_split_perm st min rest b2 bs ES) as (P1 & L1).
  assert (PA : Permutation (achunks st ++ []) (achunks (set_qglob rest b2 st) ++ (flat_map b_chunks bs ++ []))).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qglob]. rewrite !app_nil_r, !flat_map_app, <- !app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. exact P1. }
  apply (cf_do_recycle bs _ [] 0).
  - assert (FA : Forall chunk_ok (achunks (set_qglob rest b2 st) ++ (flat_map b_chunks bs ++ [])))
      by (eapply Permutation_Forall; [exact PA| rewrite app_nil_r; exact F]).
    apply Forall_app in FA as [_ FA]. rewrite app_nil_r in FA. exact FA.
  - lia.
  - apply (ahwx_move st _ [] 0); [reflexivity| exact PA| | exact A].
    unfold nbat. cbn [a_qloc a_qglob set_qglob]. rewrite !length_app, L1. lia.
  - exact H.
Qed.

Lemma cf_drain_st : forall st, Forall chunk_ok (achunks st) -> ahw st -> cf st -> cf (drain_st st).
Proof.
  intros st F A H.
  assert (A1 : ahw (drain_xfer st)).
  { apply (ahwx_move st (drain_xfer st) [] 0 [] 0); [reflexivity| | | exact A].
    - rewrite !app_nil_r. apply achunks_xfer.
    - rewrite nbat_xfer. lia. }
  assert (F1 : Forall chunk_ok (achunks (drain_xfer st))) by (eapply Permutation_Forall; [apply achunks_xfer| exact F]).
  unfold drain_st. cbv zeta. destruct (_ <? _); [apply cf_recycle_st; assumption| exact H].
Qed.

(** cache_alloc's record, with the free array: the count stays >= 0, the carved bytes only grow, and the free array
    is unchanged or within the bound at the new carved bytes *)
Definition CARel2 (c : Z) (r r' : aclass) : Prop :=
  CARel c r r' /\ 0 <= c_count r' /\ c_allocated_user r <= c_allocated_user r'
  /\ (c_mapped_free_array r' = c_mapped_free_array r
      \/ c_mapped_free_array r' <= 4 * (c_allocated_user r' / size_of_class c + 8) + K_FREEARR_MAP).

Lemma cf_out : forall st st' c r', 1 <= c <= 31 -> cf st -> get_cls st' c = r' ->
  (forall c0, c0 <> c -> get_cls st' c0 = get_cls st c0) -> CARel2 c (get_cls st c) r' -> cf st'.
Proof.
  intros st st' c r' Hc (C & Fo) E1 E2 (_ & R1 & R2 & R3).
  split; intros c0 Hc0; (destruct (Z.eq_dec c0 c) as [->|NE]; [| rewrite E2 by exact NE]).
  - rewrite E1. exact R1.
  - apply C. exact Hc0.
  - rewrite E1. destruct R3 as [R3|R3]; [|exact R3]. rewrite R3.
    eapply fa_mono; [pose proof (size_of_class_ge32 c Hc); lia| exact R2| apply Fo; exact Hc].
  - apply Fo. exact Hc0.
Qed.

Section Part2.
Variable AV : list (Z * Z).
Variable ATOP : Z.
#[local] Abbreviation gpart := (HighWaterA.gpart AV ATOP).

Definition PopRel2 (size req : Z) (r r' : aclass) : Prop :=
  exists q, 0 <= q /\ c_num_freed r' = c_num_freed r + q /\ c_allocated_user r' = c_allocated_user r + q * size
    /\ c_count r' = c_count r
    /\ (c_mapped_user r' = c_mapped_user r \/ c_mapped_user r' <= c_allocated_user r + req * size + K_USER_MAP)
    /\ (c_mapped_free_array r' = c_mapped_free_array r
        \/ c_mapped_free_array r' <= 4 * (c_allocated_user r' / size + 8) + K_FREEARR_MAP).

Lemma populate_part2 : forall R (P : R -> Prop) st c req (k : astate -> bool -> AM R),
  1 <= c <= 31 -> c_num_freed (get_cls st c) * size_of_class c <= c_allocated_user (get_cls st c) ->
  c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c) ->
  (forall r', PopRel2 (size_of_class c) req (get_cls st c) r' -> gpart P (k (put_cls c r' st) true)) ->
  gpart P (populate_free_array st c req k).
Proof using.
  intros R P st c req k Hc NF AM0 Hk. pose proof (size_of_class_ge32 c Hc) as S32.
  unfold populate_free_array. cbv zeta.
  set (r := get_cls st c) in *. set (size := size_of_class c) in *.
  assert (AM : forall st1 (r1 : aclass),
      get_cls st1 c = r1 -> (forall r'', put_cls c r'' st1 = put_cls c r'' st) ->
      c_count r1 = c_count r -> c_num_freed r1 = c_num_freed r -> c_allocated_user r1 = c_allocated_user r ->
      c_mapped_free_array r1 = c_mapped_free_array r -> c_mapped_user r <= c_mapped_user r1 ->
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
  { intros st1 r1 E1 HP C1 N1 A1 F1 M1 M2. rewrite E1.
    set (q := (c_mapped_user r1 - c_allocated_user r1) / size).
    assert (Q0 : 0 <= q) by (apply Z.div_pos; lia).
    assert (QS : q * size <= c_mapped_user r1 - c_allocated_user r1)
      by (unfold q; rewrite Z.mul_comm; apply Z.mul_div_le; lia).
    apply ensure_part. cbn [negb]. rewrite put_cls_ensure, HP.
    destruct (get_cls_ensure_eq st1 c (c_num_freed r1 + q)) as (G1 & G2 & G3 & G4 & G5). rewrite E1 in G1, G2, G3, G4, G5.
    apply Hk. exists q.
    cbn [c_num_freed c_count c_allocated_user c_mapped_user c_mapped_free_array cls_set_allocated_user cls_set_num_freed].
    rewrite G2, G3, G4. split; [exact Q0|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact M2|].
    destruct G5 as [G5|G5]; [left; rewrite G5; exact F1| right; rewrite G5].
    apply rup_fa; [lia|].
    assert (c_num_freed r1 + q <= (c_allocated_user r1 + q * size) / size); [|lia].
    apply Z.div_le_lower_bound; [lia|]. rewrite N1, A1. nia. }
  destruct (Z.leb_spec (c_allocated_user r + req * size) (c_mapped_user r)).
  - apply (AM st r); [reflexivity| intros; reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| lia|
                      left; reflexivity].
  - destruct (K_FREEARR_OFF <? _); [apply gpart_undef|]. destruct (UWIN <? _); [apply gpart_undef|].
    unfold ev. cbn [HighWaterA.gpart]. intros a Ha. rewrite (good_map_noerr _ _ _ _ _ _ _ Ha).
    destruct (negb (fixed_answer_ok _ a)); [apply gpart_undef|].
    apply (AM (put_cls c (cls_set_mapped_user (c_mapped_user r + rup (c_allocated_user r + req * size - c_mapped_user r)
                                                                    K_USER_MAP) r) st)
              (cls_set_mapped_user (c_mapped_user r + rup (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP) r)).
    + apply get_put_eq.
    + intros r''. apply put_put.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + cbn [c_mapped_user cls_set_mapped_user].
      pose proof (rup_ge (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP ltac:(unfold K_USER_MAP; lia)).
      lia.
    + right. cbn [c_mapped_user cls_set_mapped_user].
      pose proof (rup_le (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP ltac:(unfold K_USER_MAP; lia)).
      lia.
Qed.

Lemma cache_alloc_part2 : forall R (P : R -> Prop) st c (k : astate -> bool -> AM R),
  1 <= c <= 31 -> 0 <= c_count (get_cls st c) ->
  c_num_freed (get_cls st c) * size_of_class c <= c_allocated_user (get_cls st c) ->
  c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c) ->
  (forall st1 r', (st1 = st \/ st1 = init_cache st) -> CARel2 c (get_cls st c) r' -> gpart P (k (put_cls c r' st1) true)) ->
  gpart P (cache_alloc st c k).
Proof using.
  intros R P st c k Hc Hc0 NF AM0 Hk. unfold cache_alloc. cbv zeta.
  rewrite ?max_count_init_cache, ?get_cls_init_cache.
  pose proof (max_cached_range c) as MC.
  assert (MH : 1 <= max_cached c / 2) by (apply Z.div_le_lower_bound; lia).
  destruct (Z.ltb_spec 0 (c_count (get_cls st c))) as [Hpos|Hz].
  - apply Hk; [left; reflexivity|]. unfold CARel2, CARel.
    cbn [c_allocated_user c_num_freed c_count c_mapped_user c_mapped_free_array cls_set_count].
    split; [split; [lia| left; reflexivity]|]. split; [lia|]. split; [lia| left; reflexivity].
  - assert (C0 : c_count (get_cls st c) = 0) by lia.
    destruct (Z.leb_spec (max_cached c / 2) (c_num_freed (get_cls st c))) as [Hle|Hgt].
    + destruct (Z.ltb_spec (c_num_freed (get_cls st c)) (max_cached c / 2)); [lia|].
      apply Hk; [right; reflexivity|]. unfold CARel2, CARel.
      cbn [c_allocated_user c_num_freed c_count c_mapped_user c_mapped_free_array cls_set_count cls_set_num_freed].
      split; [split; [rewrite C0; lia| left; reflexivity]|]. split; [lia|]. split; [lia| left; reflexivity].
    + apply populate_part2; [exact Hc| rewrite get_cls_init_cache; exact NF| rewrite get_cls_init_cache; exact AM0|].
      intros r2 (q & Q0 & Q1 & Q2 & Q3 & Q4 & Q5). rewrite get_cls_init_cache in Q1, Q2, Q3, Q4, Q5.
      cbv beta iota. rewrite get_put_eq.
      destruct (Z.ltb_spec (c_num_freed r2) (max_cached c / 2)); [apply gpart_undef|].
      rewrite put_put. apply Hk; [right; reflexivity|]. unfold CARel2, CARel.
      cbn [c_allocated_user c_num_freed c_count c_mapped_user c_mapped_free_array cls_set_count cls_set_num_freed].
      split; [split; [rewrite Q1, Q2, C0; lia|
                      destruct Q4 as [Q4|Q4]; [left; exact Q4| right; split; [exact C0| exact Q4]]]|].
      split; [lia|]. split; [pose proof (size_of_class_ge32 c Hc); nia| exact Q5].
Qed.

(** ** malloc *)
Lemma amalloc_cf_part : forall RESV st n,
  awf st -> ahw st -> fa_ok st -> 0 <= n ->
  gpart (fun r => fa_ok (fst r)) (amalloc ATOP RESV st n).
Proof using.
  intros RESV st n Hwf A Fo Hn. pose proof Hwf as (_ & _ & _ & _ & _ & W6).
  assert (C : cnt_ok st) by (intros c Hc; destruct (W6 c Hc) as (_ & _ & _ & C4 & _); lia).
  unfold amalloc. cbv zeta.
  destruct ((2^40 <? n) || (2^40 <? needed_size n)); [cbn; exact Fo|].
  destruct (is_primary n) eqn:Hp.
  - pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. destruct F as (F1 & _).
    set (c := class_id (needed_size n)) in *.
    destruct (W6 c ltac:(lia)) as (W1 & _).
    apply cache_alloc_part2; [lia| apply C; lia| apply (nf_le_alloc st [] 0); [lia| lia| exact A| apply C; lia]| lia|].
    intros st1 r' E1 HR. cbv beta iota. cbn [HighWaterA.gpart fst].
    apply (cf_out st _ c r'); [lia| split; [exact C| exact Fo]| | | exact HR].
    + exact (get_put_eq st1 c r').
    + intros c0 NE. transitivity (get_cls (put_cls c r' st1) c0); [reflexivity|].
      rewrite get_put_ne by (intros E; apply NE; symmetry; exact E).
      destruct E1 as [->| ->]; [reflexivity| apply get_cls_init_cache].
  - apply large_alloc_part. intros st1 mb E1. cbv beta iota. unfold poison0. cbn [HighWaterA.gpart fst].
    destruct E1 as [-> | ->]; exact Fo.
Qed.

(** ** free *)
Lemma after_cf_part : forall (st2 : astate),
  Forall chunk_ok (achunks st2) -> ahw st2 -> cf st2 ->
  gpart (fun st' => fa_ok st')
        (if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2).
Proof using.
  intros st2 F A H. destruct (Q_CACHE <? a_qloc_bytes st2).
  - apply drain_part. cbn [HighWaterA.gpart aret]. apply cf_drain_st; assumption.
  - cbn [HighWaterA.gpart aret]. exact (proj2 H).
Qed.

Lemma afree_cf_part : forall st id ch,
  awf st -> ahw st -> fa_ok st -> Forall chunk_ok (achunks st) -> (a_live st) !! id = Some ch ->
  gpart (fun st' => fa_ok st') (afree st (Some id)).
Proof using.
  intros st id ch Hwf A Fo F Hlive. pose proof Hwf as (_ & _ & _ & _ & _ & W6).
  assert (C : cnt_ok st) by (intros c Hc; destruct (W6 c Hc) as (_ & _ & _ & C4 & _); lia).
  unfold afree. rewrite Hlive. cbv zeta.
  set (s1 := set_live (delete id (a_live st)) st).
  assert (PL : Permutation (achunks st ++ []) (achunks s1 ++ [ch])).
  { unfold achunks, s1. cbn [a_live a_qloc a_qglob set_live]. rewrite app_nil_r.
    pose proof (map_to_list_delete (a_live st) id ch Hlive) as PM.
    apply (Permutation_map snd) in PM. cbn [map snd] in PM.
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_sym; exact PM|].
    cbn [app]. rewrite app_assoc. apply Permutation_cons_append. }
  assert (A1 : ahwx s1 [ch] 0) by (apply (ahwx_move st s1 [] 0); [reflexivity| exact PL| reflexivity| exact A]).
  assert (F1 : Forall chunk_ok (achunks s1 ++ [ch])) by (eapply Permutation_Forall; [exact PL| rewrite app_nil_r; exact F]).
  assert (H1 : cf s1) by (split; [exact C| exact Fo]).
  destruct (chunk_size ch <=? Q_MAX); [|apply gpart_undef].
  unfold enqueue. cbv zeta.
  assert (KB : 1 <= K_BATCH_CLASS <= 31) by (unfold K_BATCH_CLASS; lia).
  destruct (W6 K_BATCH_CLASS KB) as (WB1 & _).
  assert (NB : gpart (fun st' => fa_ok st')
                 (cache_alloc s1 K_BATCH_CLASS (fun st1 ok =>
                    if negb ok then aundef_ USpin
                      (if Q_CACHE <? a_qloc_bytes st1 then drain st1 (fun st3 => aret st3) else aret st1)
                    else (fun st2 => if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2)
                           (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                     (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))).
  { apply cache_alloc_part2; [exact KB| exact (C K_BATCH_CLASS KB)|
                              apply (nf_le_alloc s1 [ch] 0); [exact KB| lia| exact A1| exact (C K_BATCH_CLASS KB)]|
                              exact (proj2 WB1)|].
    intros st1 r' E1 HR. cbn [negb]. cbv beta.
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
    apply after_cf_part.
    - rewrite <- (app_nil_r (achunks _)). eapply Permutation_Forall; [exact PA| exact F1].
    - apply (ahwx_out s1 _ [ch] 0 [] 0 K_BATCH_CLASS r'); [exact KB| exact A1| | exact GC| exact (proj1 HR)| exact HH].
      change (get_cls (set_qloc _ _ s3) K_BATCH_CLASS) with (get_cls s3 K_BATCH_CLASS). unfold s3. apply get_put_eq.
    - apply (cf_out s1 _ K_BATCH_CLASS r'); [exact KB| exact H1| | exact GC| exact HR].
      change (get_cls (set_qloc _ _ s3) K_BATCH_CLASS) with (get_cls s3 K_BATCH_CLASS). unfold s3. apply get_put_eq. }
  destruct (rev (a_qloc s1)) as [|b rl] eqn:ER; [exact NB|].
  destruct (b_count b =? Q_BATCH); [exact NB|].
  assert (QL : a_qloc s1 = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc s1)), ER; reflexivity).
  set (b' := mkABatch (b_count b + 1) (b_size b + chunk_size ch) (ch :: b_chunks b)).
  assert (PA : Permutation (achunks s1 ++ [ch]) (achunks (set_qloc (rev (b' :: rl)) (a_qloc_bytes s1 + chunk_size ch) s1) ++ [])).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc rev]. rewrite QL, app_nil_r, <- app_assoc.
    apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map]. unfold b'. cbn [b_chunks].
    rewrite !app_nil_r, <- !app_assoc. cbn [app]. apply Permutation_app_head.
    rewrite app_assoc. apply Permutation_sym, Permutation_cons_append. }
  apply after_cf_part.
  - rewrite <- (app_nil_r (achunks _)). eapply Permutation_Forall; [exact PA| exact F1].
  - apply (ahwx_move s1 _ [ch] 0 [] 0); [reflexivity| exact PA| | exact A1].
    unfold nbat. cbn [a_qloc a_qglob set_qloc rev]. rewrite QL, !length_app. cbn [length]. lia.
  - exact H1.
Qed.

End Part2.

(** ** the statements *)

Lemma fa_init : forall sb pa, fa_ok (ainit sb pa).
Proof.
  intros sb pa c Hc. unfold get_cls. cbn [ainit a_cls]. rewrite lookup_empty.
  cbn [default c_mapped_free_array c_allocated_user aclass0].
  pose proof (size_of_class_ge32 c Hc). rewrite Z.div_0_l by lia. unfold K_FREEARR_MAP. lia.
Qed.

(** a class's whole carving: hw_ok's user bytes and the free array they bound *)
Lemma cls_carved_le : forall H st c, akeep st -> hw_ok H st -> fa_ok st -> 1 <= c <= 31 ->
  c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c) <= cls_carve_max H c.
Proof.
  intros H st c HK HW Fo Hc. pose proof HK as (_ & (_ & _ & _ & _ & _ & W6) & _).
  destruct (W6 c Hc) as (W1 & _). specialize (HW c Hc). specialize (Fo c Hc).
  pose proof (size_of_class_ge32 c Hc) as S32. unfold cls_carve_max. cbv zeta.
  assert (D : c_allocated_user (get_cls st c) / size_of_class c
              <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c)
    by (apply Z.div_le_mono; lia).
  lia.
Qed.

Theorem hw_malloc_fa : forall AV ATOP, HW_MALLOC_FA AV ATOP.
Proof.
  intros AV ATOP RESV st n H HK A HW Fo Hn Hprim Hsec.
  pose proof (hw_malloc AV ATOP RESV st n H HK A HW Hn Hprim Hsec) as G.
  pose proof HK as (_ & Hwf & _).
  pose proof (amalloc_cf_part AV ATOP RESV st n Hwf A Fo Hn) as Pt.
  pose proof (gpart_and AV ATOP _ _ _ _ _ G Pt) as GG.
  exact (gtotal_mono AV ATOP _ _ _ _ 3 3
           (fun r Hr => match Hr with conj (conj X1 (conj X2 X3)) Y => conj X1 (conj X2 (conj X3 Y)) end) (le_n 3) GG).
Qed.

Theorem hw_free_fa : forall AV ATOP, HW_FREE_FA AV ATOP.
Proof.
  intros AV ATOP st id ch H HK A HW Fo Hlive Hn Hroom Hcap.
  destruct (hw_free AV ATOP st id ch H HK A HW Hlive Hn Hroom Hcap) as [m G].
  pose proof HK as (_ & Hwf & _ & (C1 & _) & _).
  pose proof (afree_cf_part AV ATOP st id ch Hwf A Fo ltac:(rewrite app_nil_r in C1; exact C1) Hlive) as Pt.
  exists m. pose proof (gpart_and AV ATOP _ _ _ _ _ G Pt) as GG.
  exact (gtotal_mono AV ATOP _ _ _ _ m m
           (fun r Hr => match Hr with conj (conj X1 (conj X2 (conj X3 X4))) Y => conj X1 (conj X2 (conj X3 (conj X4 Y))) end)
           (le_n m) GG).
Qed.
