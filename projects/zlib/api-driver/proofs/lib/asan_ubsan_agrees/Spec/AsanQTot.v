(*               r2 port (claim                      ;            /        team            ,     /     source rule): tree T's text
            (= tree A1's), with ONE proof-only speed edit (    ): in the populate branch's `apply Hk` sentence, the third
   bracket's `cbn; nia` (4.7 s u) becomes a rewrite to the linear form + lia over H2 (the carve equation). Nothing else changes. *)
(* mmap-port (Q), the reuse code: side 2's free is
   total WITHOUT the quarantine premise once drain recycles (M2). Where Spec/AsanCtrlProps.afree_total_norecycle needed
   `a_qglob_bytes + a_qloc_bytes + n + Q_BATCH_BYTES <= Q_MAX`, afree_total needs the quarantine's own numbers (qinv,
   ARepQ.qnum's text) and the allocator's capacity (acap): per class, the free array, the cache and the chunks held
   (live, quarantined, and for the batch class the batches) fit in the user bytes carved so far, and the secondary
   chunks held are at most a_nsec. Both are kept by free (and by malloc). NEW.
           (              , on mmap-port's word        and          's route       ): the accounting is EXACT (cls_cap's
   carved bytes = (free + cached + held) * size; a_nsec = the secondaries held), the batches have their shape (qshape:
   b_size = Q_BATCH_BYTES + the chunks' sizes, b_count = their number <= Q_BATCH), and free's post says what it carves
   (carve_ok: a carve leaves the class within K_MAX_SIZE + K_USER_MAP of its held bytes, and less than one chunk
   mapped beyond its carved bytes) and that a_nres stays (afree_total_x; afree_total is its corollary). The
   quarantine's class memory per class is at most 29 / 8 of its bytes (qmem_le), and its secondaries at most its bytes
   / 64513 (qsec_le), for chunks of achunk_wf's shape. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the invariants                                                                                                 *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** the quarantine's numbers: ARepQ.qnum's text, on the model side *)
Definition qinv (st : astate) : Prop :=
     a_qloc_bytes st = batches_bytes (a_qloc st) /\ a_qglob_bytes st = batches_bytes (a_qglob st)
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)
  /\ a_qloc_bytes st <= Q_CACHE /\ a_qglob_bytes st <= Q_MAX.

Definition cprim (c : Z) (ch : achunk) : bool := match ch with CPrim c' _ => c' =? c | CSec _ _ _ => false end.
Definition csec (ch : achunk) : bool := match ch with CSec _ _ _ => true | CPrim _ _ => false end.
Definition nprim (c : Z) (l : list achunk) : Z := Z.of_nat (length (List.filter (cprim c) l)).
Definition nsecs (l : list achunk) : Z := Z.of_nat (length (List.filter csec l)).
Definition chunk_ok (ch : achunk) : Prop := match ch with CPrim c _ => 1 <= c <= 31 | CSec _ _ _ => True end.

Definition nbat (st : astate) : Z := Z.of_nat (length (a_qloc st ++ a_qglob st)).

(** the chunks class [c] holds: in the state, in flight ([xs], [nb] batches) *)
Definition held (st : astate) (xs : list achunk) (nb c : Z) : Z :=
  nprim c (achunks st ++ xs) + (if c =? K_BATCH_CLASS then nbat st + nb else 0).

(**          the carved user bytes are EXACTLY the free, cached and held chunks *)
Definition cls_cap (r : aclass) (h size : Z) : Prop :=
  (c_num_freed r + c_count r + h) * size = c_allocated_user r
  /\ c_mapped_user r + 64 <= UWIN /\ c_mapped_free_array r <= K_FREEARR_MAX.

(** the capacity, with chunks [xs] and [nb] batches in flight (taken out of the state, not yet given back);         
    a_nsec counts exactly the secondaries held *)
Definition acapx (st : astate) (xs : list achunk) (nb : Z) : Prop :=
     Forall chunk_ok (achunks st ++ xs) /\ nsecs (achunks st ++ xs) = a_nsec st /\ 0 <= nb
  /\ forall c, 1 <= c <= 31 -> cls_cap (get_cls st c) (held st xs nb c) (size_of_class c).

Definition acap (st : astate) : Prop := acapx st [] 0.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** counting                                                                                                       *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma filter_perm_len : forall (f : achunk -> bool) l l', Permutation l l' ->
  length (List.filter f l) = length (List.filter f l').
Proof.
  intros f l l' H. induction H; cbn [List.filter]; try destruct (f x); try destruct (f y); cbn [length]; lia.
Qed.

Lemma nprim_app : forall c l1 l2, nprim c (l1 ++ l2) = nprim c l1 + nprim c l2.
Proof. intros. unfold nprim. rewrite List.filter_app, length_app. lia. Qed.
Lemma nprim_cons : forall c ch l, nprim c (ch :: l) = (if cprim c ch then 1 else 0) + nprim c l.
Proof. intros. unfold nprim. cbn [List.filter]. destruct (cprim c ch); cbn [length]; lia. Qed.
Lemma nprim_nil : forall c, nprim c [] = 0.
Proof. reflexivity. Qed.
Lemma nprim_nonneg : forall c l, 0 <= nprim c l.
Proof. intros. unfold nprim. lia. Qed.
Lemma nprim_perm : forall c l l', Permutation l l' -> nprim c l = nprim c l'.
Proof. intros. unfold nprim. f_equal. apply filter_perm_len. exact H. Qed.

Lemma nsecs_app : forall l1 l2, nsecs (l1 ++ l2) = nsecs l1 + nsecs l2.
Proof. intros. unfold nsecs. rewrite List.filter_app, length_app. lia. Qed.
Lemma nsecs_cons : forall ch l, nsecs (ch :: l) = (if csec ch then 1 else 0) + nsecs l.
Proof. intros. unfold nsecs. cbn [List.filter]. destruct (csec ch); cbn [length]; lia. Qed.
Lemma nsecs_nonneg : forall l, 0 <= nsecs l.
Proof. intros. unfold nsecs. lia. Qed.
Lemma nsecs_perm : forall l l', Permutation l l' -> nsecs l = nsecs l'.
Proof. intros. unfold nsecs. f_equal. apply filter_perm_len. exact H. Qed.

Lemma held_perm : forall st xs xs' nb c, Permutation xs xs' -> held st xs nb c = held st xs' nb c.
Proof. intros. unfold held. rewrite (nprim_perm c (achunks st ++ xs) (achunks st ++ xs')); [reflexivity|]. apply Permutation_app_head. exact H. Qed.

Lemma acapx_perm : forall st xs xs' nb, Permutation xs xs' -> acapx st xs nb -> acapx st xs' nb.
Proof.
  intros st xs xs' nb HP (A1 & A2 & A3 & A4). split; [|split; [|split]].
  - eapply Permutation_Forall; [|exact A1]. apply Permutation_app_head. exact HP.
  - rewrite <- (nsecs_perm (achunks st ++ xs)); [exact A2|]. apply Permutation_app_head. exact HP.
  - exact A3.
  - intros c Hc. rewrite <- (held_perm st xs xs' nb c HP). apply A4. exact Hc.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** class facts                                                                                                    *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma size_of_class_ge32 : forall c, 1 <= c <= 31 -> 32 <= size_of_class c.
Proof.
  intros c Hc. assert (H : forallb (fun c => 32 <=? size_of_class c) (zseq 1 31) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Z.leb_le. apply H. apply zseq_spec. lia.
Qed.

Lemma max_cached_range : forall c, 2 <= max_cached c <= 16.
Proof. intros c. unfold max_cached. lia. Qed.

Lemma cls_wf_mono : forall mc mc' r, mc <= mc' -> cls_wf mc r -> cls_wf mc' r.
Proof. unfold cls_wf. intros. lia. Qed.

Lemma max_count_le : forall st c, 0 <= max_count st c <= max_cached c.
Proof. intros. unfold max_count. pose proof (max_cached_range c). destruct (a_cinit st); lia. Qed.

(** the free array has room for a class's free and cached chunks, whatever it holds *)
Lemma cap_room : forall r h mc size, cls_cap r h size -> cls_wf mc r -> 0 <= h -> 32 <= size ->
  4 * (c_num_freed r + c_count r + 8) + K_FREEARR_MAP <= K_FREEARR_MAX.
Proof.
  intros r h mc size (C1 & C2 & C3) (W1 & W2 & W3 & W4 & _) Hh Hs.
  assert (E : (c_num_freed r + c_count r) * 32 <= (c_num_freed r + c_count r + h) * size) by nia.
  unfold UWIN, K_FREEARR_MAP, K_FREEARR_MAX in *. lia.
Qed.

Lemma rup_mod : forall x a, 0 < a -> rup x a mod a = 0.
Proof. intros. unfold rup. apply Z.mod_mul. lia. Qed.

(**          a populate carves at most half a cache's worth, which is at most K_MAX_SIZE *)
Lemma half_cached_le_max : forall c, 1 <= c <= 31 -> max_cached c / 2 * size_of_class c <= K_MAX_SIZE.
Proof.
  intros c Hc. assert (H : forallb (fun c => max_cached c / 2 * size_of_class c <=? K_MAX_SIZE) (zseq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Z.leb_le. apply H. apply zseq_spec. lia.
Qed.

(**          what a step may do to a class's carved and mapped user bytes: the carved bytes stay within
    K_MAX_SIZE + K_USER_MAP of the bytes its chunks held take (allocated - (free + cached) * size, which is held * size
    under cls_cap), or do not grow; and the mapped bytes beyond the carved ones stay below one chunk, or do not grow *)
Definition carve_ok (size : Z) (r r' : aclass) : Prop :=
     c_allocated_user r'
       <= Z.max (c_allocated_user r) (c_allocated_user r - (c_num_freed r + c_count r) * size + K_MAX_SIZE + K_USER_MAP)
  /\ c_mapped_user r' - c_allocated_user r' <= Z.max (c_mapped_user r - c_allocated_user r) size.

Lemma carve_ok_same : forall size r r',
  c_allocated_user r' = c_allocated_user r -> c_mapped_user r' = c_mapped_user r -> carve_ok size r r'.
Proof. intros size r r' A M. unfold carve_ok. rewrite A, M. split; apply Z.le_max_l. Qed.

Lemma carve_ok_then_same : forall size r r' r'', carve_ok size r r' ->
  c_allocated_user r'' = c_allocated_user r' -> c_mapped_user r'' = c_mapped_user r' -> carve_ok size r r''.
Proof. intros size r r' r'' C A M. unfold carve_ok in *. rewrite A, M. exact C. Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** what the recycle side's states keep                                                                            *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma achunks_rkeep : forall st st', rkeep st st' -> achunks st' = achunks st.
Proof. intros st st' (_ & _ & _ & K4 & _ & K6 & _ & K8 & _). unfold achunks. rewrite K4, K6, K8. reflexivity. Qed.

Lemma nbat_rkeep : forall st st', rkeep st st' -> nbat st' = nbat st.
Proof. intros st st' (_ & _ & _ & _ & _ & K6 & _ & K8 & _). unfold nbat. rewrite K6, K8. reflexivity. Qed.

Lemma addr_ok_rkeep : forall st st', rkeep st st' -> addr_ok st' <-> addr_ok st.
Proof. intros st st' (K1 & K2 & _). unfold addr_ok. rewrite K1, K2. tauto. Qed.

Lemma get_cls_ensure_ne : forall st c nf c', c <> c' -> get_cls (ensure_st st c nf) c' = get_cls st c'.
Proof. intros. unfold ensure_st. destruct (_ <=? _); [reflexivity| apply get_put_ne; exact H]. Qed.

Lemma get_cls_ensure_eq : forall st c nf,
  c_num_freed (get_cls (ensure_st st c nf) c) = c_num_freed (get_cls st c)
  /\ c_count (get_cls (ensure_st st c nf) c) = c_count (get_cls st c)
  /\ c_allocated_user (get_cls (ensure_st st c nf) c) = c_allocated_user (get_cls st c)
  /\ c_mapped_user (get_cls (ensure_st st c nf) c) = c_mapped_user (get_cls st c)
  /\ (c_mapped_free_array (get_cls (ensure_st st c nf) c) = c_mapped_free_array (get_cls st c)
      \/ c_mapped_free_array (get_cls (ensure_st st c nf) c) = rup (nf * 4) K_FREEARR_MAP).
Proof.
  intros. unfold ensure_st. destruct (_ <=? _).
  - repeat split; auto.
  - rewrite get_put_eq. cbn. repeat split; auto.
Qed.

Lemma max_count_ensure : forall st c nf c', max_count (ensure_st st c nf) c' = max_count st c'.
Proof. intros. unfold ensure_st. destruct (_ <=? _); reflexivity. Qed.

Lemma cinit_cache_dealloc : forall st c, a_cinit (cache_dealloc_st st c) = true.
Proof.
  intros. unfold cache_dealloc_st, ensure_st, init_cache. cbv zeta.
  destruct (a_cinit st) eqn:E; repeat (destruct (_ =? _) || destruct (_ <=? _)); cbn; auto.
Qed.

Lemma max_count_cache_dealloc : forall st c c', max_count (cache_dealloc_st st c) c' = max_cached c'.
Proof. intros. unfold max_count. rewrite cinit_cache_dealloc. reflexivity. Qed.

Lemma get_cls_cache_dealloc_ne : forall st c c', c <> c' -> get_cls (cache_dealloc_st st c) c' = get_cls st c'.
Proof.
  intros st c c' H. unfold cache_dealloc_st. cbv zeta. destruct (_ =? _).
  - rewrite get_put_ne by exact H. rewrite get_cls_ensure_ne by exact H. apply get_cls_init_cache.
  - rewrite get_put_ne by exact H. apply get_cls_init_cache.
Qed.

(** the class record cache_dealloc leaves: one more chunk in the free array + cache, the free array big enough *)
Lemma get_cls_cache_dealloc_eq : forall st c,
  let r := get_cls st c in let r' := get_cls (cache_dealloc_st st c) c in
  c_num_freed r' + c_count r' = c_num_freed r + c_count r + 1
  /\ c_allocated_user r' = c_allocated_user r /\ c_mapped_user r' = c_mapped_user r
  /\ c_num_freed r <= c_num_freed r'
  /\ (c_count r < max_cached c -> c_count r' = c_count r + 1)
  /\ (c_count r = max_cached c -> c_count r' = c_count r - max_cached c / 2 + 1)
  /\ (c_mapped_free_array r' = c_mapped_free_array r
      \/ c_mapped_free_array r' = rup ((c_num_freed r + max_cached c / 2) * 4) K_FREEARR_MAP).
Proof.
  intros st c r r'. subst r r'. unfold cache_dealloc_st. cbv zeta.
  rewrite !get_cls_init_cache, !max_count_init_cache.
  pose proof (max_cached_range c) as MC.
  destruct (Z.eqb_spec (c_count (get_cls st c)) (max_cached c)) as [FULL|NF].
  - rewrite get_put_eq. cbn.
    destruct (get_cls_ensure_eq (init_cache st) c (c_num_freed (get_cls st c) + max_cached c / 2)) as (E1 & E2 & E3 & E4 & E5).
    rewrite !get_cls_init_cache in E1, E2, E3, E4, E5. rewrite E1, E2, E3, E4.
    assert (1 <= max_cached c / 2) by (apply Z.div_le_lower_bound; lia).
    repeat split; try lia; try (destruct E5 as [E5|E5]; [left| right]; exact E5).
  - rewrite get_put_eq. cbn. repeat split; try lia; try (left; reflexivity).
Qed.

Lemma rkeep_nsec_cache_dealloc : forall st c, a_nsec (cache_dealloc_st st c) = a_nsec st /\ a_nres (cache_dealloc_st st c) = a_nres st.
Proof.
  intros. unfold cache_dealloc_st, ensure_st, init_cache. cbv zeta.
  destruct (a_cinit st); repeat (destruct (_ =? _) || destruct (_ <=? _)); cbn; auto.
Qed.

(**          the recycle side never carves: every class keeps its carved and mapped user bytes *)
Definition ukeep (st st' : astate) : Prop :=
  forall c, c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c)
            /\ c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c).

Lemma ukeep_refl : forall st, ukeep st st.
Proof. intros st c. split; reflexivity. Qed.

Lemma ukeep_trans : forall a b c, ukeep a b -> ukeep b c -> ukeep a c.
Proof. intros a b c H1 H2 x. destruct (H1 x) as [A1 M1]. destruct (H2 x) as [A2 M2]. split; congruence. Qed.

Lemma ukeep_cache_dealloc : forall st c, ukeep st (cache_dealloc_st st c).
Proof.
  intros st c c'. destruct (Z.eq_dec c c') as [<-|NE].
  - pose proof (get_cls_cache_dealloc_eq st c) as (_ & G2 & G3 & _). cbv zeta in G2, G3. split; assumption.
  - rewrite get_cls_cache_dealloc_ne by exact NE. split; reflexivity.
Qed.

Lemma ukeep_recycle_chunks : forall l st, ukeep st (recycle_chunks_st st l).
Proof.
  induction l as [|ch l IH]; intros st; [apply ukeep_refl|]. cbn [recycle_chunks_st].
  eapply ukeep_trans; [|apply IH]. destruct ch as [c n|mb ms n]; cbn [recycle_chunk_st]; [apply ukeep_cache_dealloc|].
  intros c. split; reflexivity.
Qed.

Lemma ukeep_do_recycle : forall bs st, ukeep st (do_recycle_st st bs).
Proof.
  induction bs as [|b bs IH]; intros st; [apply ukeep_refl|]. rewrite do_recycle_st_cons.
  eapply ukeep_trans; [|apply IH]. eapply ukeep_trans; [apply ukeep_recycle_chunks| apply ukeep_cache_dealloc].
Qed.

Lemma ukeep_drain : forall st, ukeep st (drain_st st) /\ a_nres (drain_st st) = a_nres st.
Proof.
  intros st. unfold drain_st. cbv zeta. destruct (_ <? _); [|split; [intros c; split; reflexivity| reflexivity]].
  rewrite recycle_st_eq. split.
  - eapply ukeep_trans; [|apply ukeep_do_recycle]. intros c. split; reflexivity.
  - pose proof (rkeep_do_recycle (snd (recycle_split (drain_xfer st) Q_MIN))
                  (set_qglob (fst (fst (recycle_split (drain_xfer st) Q_MIN)))
                             (snd (fst (recycle_split (drain_xfer st) Q_MIN))) (drain_xfer st))) as (_ & _ & K3 & _).
    rewrite K3. reflexivity.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** one chunk back                                                                                                 *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** a primary chunk of class c (or, with [bat], a batch of the batch class) goes back into its cache *)
Lemma acapx_cache_dealloc : forall st c xs nb xs' nb',
  addr_ok st -> awf st -> 1 <= c <= 31 -> acapx st xs nb ->
  (forall c', held st xs nb c' = held st xs' nb' c' + (if c' =? c then 1 else 0)) ->
  Forall chunk_ok xs' -> nsecs xs' = nsecs xs -> 0 <= nb' ->
  addr_ok (cache_dealloc_st st c) /\ awf (cache_dealloc_st st c) /\ acapx (cache_dealloc_st st c) xs' nb'
  /\ 4 * (c_num_freed (get_cls st c) + 8) + K_FREEARR_MAP <= K_FREEARR_MAX.
Proof.
  intros st c xs nb xs' nb' Hao Hwf Hc (A1 & A2 & A3 & A4) HH Hok' Hns Hnb'.
  pose proof (rkeep_cache_dealloc st c) as RK.
  pose proof (proj2 (addr_ok_rkeep st _ RK) Hao) as Hao'.
  pose proof (achunks_rkeep st _ RK) as AC. pose proof (nbat_rkeep st _ RK) as NB.
  pose proof (rkeep_nsec_cache_dealloc st c) as [NS NR].
  destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6).
  pose proof (W6 c Hc) as WFc. pose proof (A4 c Hc) as CAPc.
  pose proof (size_of_class_ge32 c Hc) as S32.
  assert (Hh : 0 <= held st xs' nb' c) by (unfold held; pose proof (nprim_nonneg c (achunks st ++ xs')); destruct (c =? K_BATCH_CLASS); unfold nbat in *; lia).
  pose proof (cap_room _ _ _ _ CAPc WFc ltac:(specialize (HH c); rewrite Z.eqb_refl in HH; lia) S32) as ROOM.
  pose proof (get_cls_cache_dealloc_eq st c) as (G1 & G2 & G3 & G4 & G5 & G6 & G7). cbv zeta in G1, G2, G3, G4, G5, G6, G7.
  pose proof (max_cached_range c) as MC. pose proof (max_count_le st c) as MCL.
  assert (MHALF : 1 <= max_cached c / 2 <= 8) by (split; [apply Z.div_le_lower_bound| apply Z.div_le_upper_bound]; lia).
  assert (MHALF2 : 2 * (max_cached c / 2) <= max_cached c) by (apply Z.mul_div_le; lia).
  pose proof WFc as WFc0. unfold cls_wf in WFc0.
  split; [exact Hao'|]. split; [|split; [|lia]].
  - unfold awf. rewrite NS, NR.
    destruct RK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9). rewrite K7, K9, K2.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
    intros c' Hc'. rewrite max_count_cache_dealloc.
    destruct (Z.eq_dec c c') as [<-|NE].
    + destruct WFc as (F1 & F2 & F3 & F4 & F5 & F6). destruct CAPc as (_ & _ & C3).
      unfold cls_wf. rewrite G2, G3. split; [lia|]. split; [lia|].
      split; [destruct G7 as [G7|G7]; rewrite G7; [lia| unfold rup, K_FREEARR_MAP; apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia]|].
      split; [destruct (Z.eq_dec (c_count (get_cls st c)) (max_cached c)) as [E|E];
              [rewrite (G6 E)| rewrite (G5 ltac:(lia))]; lia|].
      split; [exact F5|]. destruct G7 as [G7|G7]; rewrite G7; [exact F6| apply rup_mod; unfold K_FREEARR_MAP; lia].
    + rewrite get_cls_cache_dealloc_ne by exact NE. eapply cls_wf_mono; [|apply W6; exact Hc'].
      apply max_count_le.
  - unfold acapx. rewrite AC, NS. split; [|split; [|split]].
    + apply Forall_app. apply Forall_app in A1 as [A11 _]. split; [exact A11| exact Hok'].
    + rewrite nsecs_app in A2 |- *. lia.
    + exact Hnb'.
    + intros c' Hc'. specialize (HH c').
      assert (HS : held (cache_dealloc_st st c) xs' nb' c' = held st xs' nb' c') by (unfold held; rewrite AC, NB; reflexivity).
      rewrite HS. destruct (Z.eq_dec c c') as [<-|NE].
      * rewrite Z.eqb_refl in HH. destruct CAPc as (C1 & C2 & C3). unfold cls_cap. rewrite G2, G3. split; [rewrite <- C1; f_equal; lia|]. split; [exact C2|].
        destruct G7 as [G7|G7]; rewrite G7; [exact C3|].
        pose proof (rup_freearr_bounds ((c_num_freed (get_cls st c) + max_cached c / 2) * 4)
                      ltac:(destruct WFc as (_ & F2 & _); lia)) as RB.
        destruct WFc as (_ & _ & _ & F4 & _). lia.
      * rewrite get_cls_cache_dealloc_ne by exact NE. replace (c' =? c) with false in HH by (symmetry; apply Z.eqb_neq; lia).
        rewrite Z.add_0_r in HH. rewrite <- HH. apply A4. exact Hc'.
Qed.

(** a secondary chunk goes back to the kernel *)
Lemma acapx_large_dealloc : forall st mb ms n xs nb,
  addr_ok st -> awf st -> acapx st (CSec mb ms n :: xs) nb ->
  addr_ok (large_dealloc_st st) /\ awf (large_dealloc_st st) /\ acapx (large_dealloc_st st) xs nb.
Proof.
  intros st mb ms n xs nb Hao (W1 & W2 & W3 & W4 & W5 & W6) (A1 & A2 & A3 & A4).
  unfold large_dealloc_st.
  rewrite nsecs_app, nsecs_cons in A2. cbn [csec] in A2.
  pose proof (nsecs_nonneg (achunks st)). pose proof (nsecs_nonneg xs).
  split; [exact Hao|]. split.
  - unfold awf. refine (conj W1 (conj _ (conj W3 (conj W4 (conj W5 _))))); cbn [a_nsec set_nsec]; [lia|].
    intros c Hc. exact (W6 c Hc).
  - unfold acapx. split; [|split; [|split]].
    + apply Forall_app in A1 as [A11 A12]. apply Forall_cons_iff in A12 as [_ A13]. apply Forall_app. split; assumption.
    + change (achunks (set_nsec (a_nsec st - 1) st)) with (achunks st). rewrite nsecs_app. cbn [a_nsec set_nsec]. lia.
    + exact A3.
    + intros c Hc. specialize (A4 c Hc).
      assert (HH : held (set_nsec (a_nsec st - 1) st) xs nb c = held st (CSec mb ms n :: xs) nb c).
      { unfold held. change (achunks (set_nsec (a_nsec st - 1) st)) with (achunks st).
        change (nbat (set_nsec (a_nsec st - 1) st)) with (nbat st).
        rewrite !nprim_app, nprim_cons. cbn [cprim]. lia. }
      rewrite HH. exact A4.
Qed.

(** the capacity moves with the chunks: same class records and a_nsec, the chunks a permutation, the batches counted *)
Lemma acapx_move : forall st st' xs nb xs' nb',
  (forall c, get_cls st' c = get_cls st c) -> a_nsec st' = a_nsec st ->
  Permutation (achunks st ++ xs) (achunks st' ++ xs') -> nbat st + nb = nbat st' + nb' -> 0 <= nb' ->
  acapx st xs nb -> acapx st' xs' nb'.
Proof.
  intros st st' xs nb xs' nb' HC HN HP HB Hnb (A1 & A2 & A3 & A4). split; [|split; [|split]].
  - eapply Permutation_Forall; [exact HP| exact A1].
  - rewrite HN, <- (nsecs_perm _ _ HP). exact A2.
  - exact Hnb.
  - intros c Hc. rewrite HC.
    replace (held st' xs' nb' c) with (held st xs nb c); [apply A4; exact Hc|].
    unfold held. rewrite (nprim_perm c _ _ HP). destruct (c =? K_BATCH_CLASS); lia.
Qed.

Lemma awf_cls : forall st c, awf st -> 1 <= c <= 31 ->
  0 <= c_num_freed (get_cls st c) /\ 0 <= c_mapped_free_array (get_cls st c) /\ 0 <= c_count (get_cls st c).
Proof. intros st c (_ & _ & _ & _ & _ & W) Hc. destruct (W c Hc) as (_ & F2 & F3 & F4 & _). lia. Qed.

Lemma acapx_mfa : forall st xs nb c, acapx st xs nb -> 1 <= c <= 31 -> c_mapped_free_array (get_cls st c) <= K_FREEARR_MAX.
Proof. intros st xs nb c (_ & _ & _ & A4) Hc. apply (A4 c Hc). Qed.

Lemma acapx_ok_tail : forall st xs nb, acapx st xs nb -> Forall chunk_ok xs.
Proof. intros st xs nb (A1 & _). apply Forall_app in A1 as [_ A]. exact A. Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** batches                                                                                                        *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma bb_cons : forall b l, batches_bytes (b :: l) = b_size b + batches_bytes l.
Proof. reflexivity. Qed.

Lemma bb_app : forall l1 l2, batches_bytes (l1 ++ l2) = batches_bytes l1 + batches_bytes l2.
Proof. induction l1 as [|b l1 IH]; intros l2; [reflexivity|]. rewrite <- app_comm_cons, !bb_cons, IH. lia. Qed.

Lemma bb_lb : forall l, Forall (fun b => Q_BATCH_BYTES <= b_size b) l -> Q_BATCH_BYTES * Z.of_nat (length l) <= batches_bytes l.
Proof.
  induction l as [|b l IH]; intros HF; [cbn; lia|].
  apply Forall_cons_iff in HF as [H1 H2]. specialize (IH H2). rewrite bb_cons. cbn [length]. lia.
Qed.

Definition nch (bs : list abatch) : nat := length (flat_map b_chunks bs).

(** the depth of do_recycle over [bs]: two events at most per chunk, one per batch *)
Fixpoint rcost (bs : list abatch) : nat :=
  match bs with [] => 0%nat | b :: bs' => (2 * length (b_chunks b) + 1 + rcost bs')%nat end.

Lemma rcost_eq : forall bs, rcost bs = (2 * nch bs + length bs)%nat.
Proof. induction bs as [|b bs IH]; [reflexivity|]. cbn [rcost length]. unfold nch in *. cbn [flat_map]. rewrite length_app, IH. lia. Qed.

Lemma merge_batches_facts : forall rest cur l ex exb,
  merge_batches cur rest = (l, ex, exb) ->
  Permutation (flat_map b_chunks (cur :: rest)) (flat_map b_chunks l)
  /\ flat_map b_chunks ex = [] /\ (length l + length ex = S (length rest))%nat
  /\ batches_bytes l + exb = batches_bytes (cur :: rest)
  /\ (Forall (fun b => Q_BATCH_BYTES <= b_size b) (cur :: rest) -> Forall (fun b => Q_BATCH_BYTES <= b_size b) l).
Proof.
  induction rest as [|nx rest IH]; intros cur l ex exb E; cbn [merge_batches] in E.
  - inversion E; subst. cbn [length]. repeat split; [apply Permutation_refl| lia| auto].
  - destruct (b_count cur + b_count nx <=? Q_BATCH).
    + destruct (merge_batches _ rest) as [[l1 ex1] exb1] eqn:E1. inversion E; subst.
      destruct (IH _ _ _ _ E1) as (P1 & F1 & L1 & B1 & W1). cbn [flat_map b_chunks] in *.
      split; [|split; [|split; [|split]]].
      * eapply Permutation_trans; [|exact P1]. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
      * exact F1.
      * cbn [length]. lia.
      * rewrite !bb_cons in *. cbn [b_size] in *. lia.
      * intros HF. apply W1. apply Forall_cons_iff in HF as [H1 H2]. apply Forall_cons_iff in H2 as [H3 H4].
        constructor; [cbn [b_size]; unfold Q_BATCH_BYTES in *; lia| exact H4].
    + destruct (merge_batches nx rest) as [[l1 ex1] exb1] eqn:E1. inversion E; subst.
      destruct (IH _ _ _ _ E1) as (P1 & F1 & L1 & B1 & W1). cbn [flat_map] in *.
      split; [|split; [|split; [|split]]].
      * apply Permutation_app_head. exact P1.
      * exact F1.
      * cbn [length]. lia.
      * rewrite !bb_cons in *. lia.
      * intros HF. apply Forall_cons_iff in HF as [H1 H2]. constructor; [exact H1| apply W1; exact H2].
Qed.

Lemma dequeue_while_facts : forall l bytes min taken rest bytes2,
  dequeue_while l bytes min = (taken, rest, bytes2) ->
  taken ++ rest = l /\ bytes2 = bytes - batches_bytes taken /\ (bytes2 <= min \/ rest = []).
Proof.
  induction l as [|b l IH]; intros bytes min taken rest bytes2 E; cbn [dequeue_while] in E.
  - inversion E; subst. cbn. repeat split; [lia| right; reflexivity].
  - destruct (Z.ltb_spec min bytes) as [LT|GE].
    + destruct (dequeue_while l (bytes - b_size b) min) as [[t1 r1] b1] eqn:E1. inversion E; subst.
      destruct (IH _ _ _ _ _ E1) as (T1 & B1 & D1). cbn [app]. rewrite T1. split; [reflexivity|].
      rewrite bb_cons. split; [lia| exact D1].
    + inversion E; subst. cbn. split; [reflexivity|]. split; [lia| left; lia].
Qed.

(** recycle's split under the quarantine's accounting: the chunks are kept between the batches that stay and those
    recycled, the batches that stay hold bytes2 <= min, and the recycled ones cost no more than the whole cache *)
Lemma recycle_split_facts : forall st min rest b2 bs,
  recycle_split st min = (rest, b2, bs) -> 0 <= min ->
  a_qglob_bytes st = batches_bytes (a_qglob st) -> Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qglob st) ->
  Permutation (flat_map b_chunks (a_qglob st)) (flat_map b_chunks rest ++ flat_map b_chunks bs)
  /\ length (a_qglob st) = (length rest + length bs)%nat
  /\ b2 = batches_bytes rest /\ b2 <= min
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) rest
  /\ (rcost bs <= rcost (a_qglob st))%nat.
Proof.
  intros st min rest b2 bs E Hmin HB HF. unfold recycle_split in E. cbv zeta in E.
  (* the merge step, in all three cases *)
  assert (MS : forall gl ex exb,
      (if (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <? a_qglob_bytes st)
          && (a_qglob_bytes st * 100 <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) * 200)
       then match a_qglob st with [] => ([], [], 0) | b :: rest0 => merge_batches b rest0 end
       else (a_qglob st, [], 0)) = (gl, ex, exb) ->
      Permutation (flat_map b_chunks (a_qglob st)) (flat_map b_chunks gl) /\ flat_map b_chunks ex = []
      /\ (length gl + length ex = length (a_qglob st))%nat /\ batches_bytes gl + exb = batches_bytes (a_qglob st)
      /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) gl).
  { intros gl ex exb EM. destruct (_ && _).
    - destruct (a_qglob st) as [|b0 rest0] eqn:EQ.
      + inversion EM; subst. cbn. repeat split; [apply Permutation_refl| constructor].
      + destruct (merge_batches_facts rest0 b0 gl ex exb EM) as (P1 & F1 & L1 & B1 & W1).
        repeat split; auto; try (cbn [length]; lia); try (apply W1; rewrite <- EQ; exact HF).
    - inversion EM; subst. cbn [flat_map length]. rewrite Nat.add_0_r. repeat split; auto; try apply Permutation_refl; try lia. }
  destruct (if _ && _ then _ else _) as [[gl ex] exb] eqn:EM.
  destruct (MS gl ex exb eq_refl) as (P1 & F1 & L1 & B1 & W1).
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min) as [[taken rest1] b21] eqn:ED. inversion E; subst.
  destruct (dequeue_while_facts _ _ _ _ _ _ ED) as (T1 & D1 & D2).
  assert (BR : b2 = batches_bytes rest).
  { rewrite D1. rewrite <- T1, bb_app in B1. lia. }
  split; [|split; [|split; [|split; [|split]]]].
  - eapply Permutation_trans; [exact P1|]. rewrite <- T1, flat_map_app, flat_map_app, F1. cbn [app].
    apply Permutation_app_comm.
  - rewrite <- L1, <- T1, !length_app. lia.
  - exact BR.
  - destruct D2 as [D2|D2]; [exact D2| subst rest; cbn in BR; lia].
  - rewrite <- T1 in W1. apply Forall_app in W1 as [_ W]. exact W.
  - rewrite !rcost_eq. unfold nch. rewrite <- L1, (Permutation_length P1), <- T1, !flat_map_app, F1, !length_app. cbn. lia.
Qed.

(** recycle, when neither of its checks refuses, is do_recycle over the split *)
Lemma recycle_eq : forall R st min_size (k : astate -> AM R),
  Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <= a_qglob_bytes st ->
  snd (fst (recycle_split st min_size)) <= min_size ->
  recycle st min_size k
  = do_recycle (set_qglob (fst (fst (recycle_split st min_size))) (snd (fst (recycle_split st min_size))) st)
               (snd (recycle_split st min_size)) k.
Proof.
  intros R st min_size k HO. unfold recycle, recycle_split. cbv zeta.
  destruct (Z.ltb_spec (a_qglob_bytes st) (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)))) as [LT|_]; [lia|].
  destruct (if _ && _ then _ else _) as [[gl ex] exb].
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min_size) as [[taken rest] b2].
  cbn [fst snd]. intros HB. destruct (Z.ltb_spec min_size b2); [lia| reflexivity].
Qed.

Lemma achunks_xfer : forall st, Permutation (achunks st) (achunks (drain_xfer st)).
Proof.
  intros st. unfold achunks, drain_xfer. cbn [a_live a_qloc a_qglob set_qglob set_qloc app].
  apply Permutation_app_head. rewrite !flat_map_app. apply Permutation_app_comm.
Qed.

(** (AsanCtrlProps' addr_ok_init_cache carries its Section's ATOP hypothesis) *)
Lemma addr_ok_ic : forall st, addr_ok (init_cache st) <-> addr_ok st.
Proof. intros. unfold init_cache. destruct (a_cinit st); unfold addr_ok; cbn; tauto. Qed.

Lemma nbat_xfer : forall st, nbat (drain_xfer st) = nbat st.
Proof. intros st. unfold nbat, drain_xfer. cbn [a_qloc a_qglob set_qglob set_qloc app]. rewrite !length_app. lia. Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** totality of the recycle side                                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section QTot.
Variable AV : list (Z * Z).
Variable ATOP : Z.
Local Notation gtot := (gtotal AV ATOP).

Lemma gmono : forall R (P : R -> Prop) t n n', (n <= n')%nat -> gtot P t n -> gtot P t n'.
Proof. intros R P t n n' Hle H. exact (gtotal_mono AV ATOP R P P t n n' (fun r x => x) Hle H). Qed.

Lemma ensure_total_st : forall R (P : R -> Prop) st c nf (k : astate -> bool -> AM R) m,
  addr_ok st -> 1 <= c <= 31 -> 0 <= nf ->
  0 <= c_mapped_free_array (get_cls st c) <= K_FREEARR_MAX ->
  4 * nf + K_FREEARR_MAP <= K_FREEARR_MAX ->
  gtot P (k (ensure_st st c nf) true) m ->
  gtot P (ensure_free_array st c nf k) (S m).
Proof.
  intros R P st c nf k m Hao Hc Hnf Hm Hroom Hk. unfold ensure_free_array. cbv zeta.
  destruct (Z.leb_spec (nf * 4) (c_mapped_free_array (get_cls st c))) as [LE|GT].
  - rewrite (ensure_st_have st c nf LE) in Hk. eapply gtotal_mono; [| |exact Hk]; auto.
  - rewrite (ensure_st_grow st c nf GT) in Hk.
    pose proof (rup_freearr_bounds (nf * 4) ltac:(lia)) as Hr.
    destruct (Z.ltb_spec K_FREEARR_MAX (rup (nf * 4) K_FREEARR_MAP)); [lia|].
    unfold ev. apply gtotal_vis.
    + apply good_fixed_exists. unfold addr_ok, region_beg, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, TWO64 in *. nia.
    + intros a Ha. apply fixed_addr_nonzero_good in Ha.
      2:{ unfold addr_ok, region_beg, K_REGION, K_FREEARR_OFF in *. nia. }
      destruct Ha as [-> Herr]. rewrite fixed_answer_ok_self. cbn [negb]. rewrite Herr. exact Hk.
Qed.

Lemma cache_dealloc_total : forall R (P : R -> Prop) st c (k : astate -> AM R) m,
  addr_ok st -> 1 <= c <= 31 -> 0 <= c_num_freed (get_cls st c) ->
  0 <= c_mapped_free_array (get_cls st c) <= K_FREEARR_MAX ->
  4 * (c_num_freed (get_cls st c) + 8) + K_FREEARR_MAP <= K_FREEARR_MAX ->
  gtot P (k (cache_dealloc_st st c)) m ->
  gtot P (cache_dealloc st c k) (S m).
Proof.
  intros R P st c k m Hao Hc Hnf Hmfa Hroom Hk. revert Hk. unfold cache_dealloc, cache_dealloc_st. cbv zeta.
  rewrite !get_cls_init_cache, !max_count_init_cache.
  pose proof (max_cached_range c) as MC.
  assert (MHALF : 0 <= max_cached c / 2 <= 8) by (split; [apply Z.div_pos| apply Z.div_le_upper_bound]; lia).
  destruct (c_count (get_cls st c) =? max_cached c).
  - intros Hk. apply ensure_total_st.
    + exact (proj2 (addr_ok_ic st) Hao).
    + exact Hc.
    + lia.
    + rewrite get_cls_init_cache. exact Hmfa.
    + lia.
    + cbn [negb]. exact Hk.
  - intros Hk. eapply gtotal_mono; [| |exact Hk]; auto.
Qed.

(** large_dealloc (M1): the shadow's madvise (any answer), then the munmap (answer 0) *)
Lemma large_dealloc_total : forall R (P : R -> Prop) st mb ms (k : astate -> AM R) m,
  gtot P (k (large_dealloc_st st)) m ->
  gtot P (large_dealloc st mb ms k) (2 + m).
Proof.
  intros R P st mb ms k m Hk. unfold large_dealloc, poison0, release_shadow, large_dealloc_st in *. cbv zeta.
  assert (U : gtot P (ev (AMunmap mb ms) (fun r =>
                if r =? 0 then k (set_nsec (a_nsec st - 1) st)
                else if is_err r then aundef_ USpin (k (set_nsec (a_nsec st - 1) st))
                else aundef_ UBadAnswer (k (set_nsec (a_nsec st - 1) st)))) (S m)).
  { unfold ev. apply gtotal_vis.
    - exists 0. reflexivity.
    - intros a Ha. cbn in Ha. subst a. cbn. exact Hk. }
  destruct (_ <? _).
  - unfold ev at 1. apply gtotal_vis.
    + exists 0. exact I.
    + intros _ _. exact U.
  - apply (gmono _ _ _ (S m)); [lia| exact U].
Qed.

Lemma recycle_chunk_total : forall R (P : R -> Prop) st ch xs nb (k : astate -> AM R) m,
  addr_ok st -> awf st -> acapx st (ch :: xs) nb ->
  (forall st', st' = recycle_chunk_st st ch -> addr_ok st' -> awf st' -> acapx st' xs nb -> gtot P (k st') m) ->
  gtot P (recycle_chunk st ch k) (2 + m).
Proof.
  intros R P st ch xs nb k m Hao Hwf Hcap Hk. pose proof Hcap as (A1 & A2 & A3 & A4).
  destruct ch as [c n|mb ms n]; cbn [recycle_chunk recycle_chunk_st] in *.
  - assert (Hc : 1 <= c <= 31).
    { apply Forall_app in A1 as [_ A12]. apply Forall_cons_iff in A12 as [A _]. exact A. }
    destruct (acapx_cache_dealloc st c (CPrim c n :: xs) nb xs nb Hao Hwf Hc Hcap) as (H1 & H2 & H3 & H4).
    + intros c'. unfold held. rewrite !nprim_app, nprim_cons. cbn [cprim].
      destruct (Z.eqb_spec c c'), (Z.eqb_spec c' c); cbv beta iota; lia.
    + apply Forall_app in A1 as [_ A12]. apply Forall_cons_iff in A12 as [_ A]. exact A.
    + rewrite nsecs_cons. cbn [csec]. lia.
    + exact A3.
    + destruct (awf_cls st c Hwf Hc) as (N1 & N2 & _).
      apply (gmono _ _ _ (S m)); [lia|]. apply cache_dealloc_total; [exact Hao| exact Hc| exact N1|
        split; [exact N2| exact (acapx_mfa _ _ _ c Hcap Hc)]| exact H4|].
      apply Hk; auto.
  - destruct (acapx_large_dealloc st mb ms n xs nb Hao Hwf Hcap) as (H1 & H2 & H3).
    apply large_dealloc_total. apply Hk; auto.
Qed.

Lemma recycle_chunks_total : forall R (P : R -> Prop) l st xs nb (k : astate -> AM R) m,
  addr_ok st -> awf st -> acapx st (l ++ xs) nb ->
  (forall st', st' = recycle_chunks_st st l -> addr_ok st' -> awf st' -> acapx st' xs nb -> gtot P (k st') m) ->
  gtot P (recycle_chunks st l k) (2 * length l + m).
Proof.
  induction l as [|ch l IH]; intros st xs nb k m Hao Hwf Hcap Hk; cbn [recycle_chunks length].
  - apply Hk; auto.
  - replace (2 * S (length l) + m)%nat with (2 + (2 * length l + m))%nat by lia.
    apply (recycle_chunk_total _ _ st ch (l ++ xs) nb); [exact Hao| exact Hwf| exact Hcap|].
    intros st1 E1 Hao1 Hwf1 Hcap1. apply (IH st1 xs nb); auto.
    intros st' E' Hao' Hwf' Hcap'. apply Hk; auto. cbn [recycle_chunks_st]. rewrite <- E1. exact E'.
Qed.

Lemma do_recycle_total : forall R (P : R -> Prop) bs st xs nb (k : astate -> AM R) m,
  addr_ok st -> awf st -> 0 <= nb -> acapx st (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + nb) ->
  (forall st', st' = do_recycle_st st bs -> addr_ok st' -> awf st' -> acapx st' xs nb -> gtot P (k st') m) ->
  gtot P (do_recycle st bs k) (rcost bs + m).
Proof.
  induction bs as [|b bs IH]; intros st xs nb k m Hao Hwf Hnb Hcap Hk; cbn [do_recycle rcost].
  - apply Hk; auto.
  - replace (2 * length (b_chunks b) + 1 + rcost bs + m)%nat
      with (2 * length (rev (b_chunks b)) + S (rcost bs + m))%nat by (rewrite length_rev; lia).
    apply (recycle_chunks_total _ _ (rev (b_chunks b)) st (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb));
      [exact Hao| exact Hwf| |].
    { replace (Z.of_nat (length bs) + 1 + nb) with (Z.of_nat (length (b :: bs)) + nb) by (cbn [length]; lia).
      eapply acapx_perm; [|exact Hcap]. cbn [flat_map]. rewrite <- app_assoc. apply Permutation_app_tail.
      apply Permutation_rev. }
    intros st1 E1 Hao1 Hwf1 Hcap1.
    destruct (acapx_cache_dealloc st1 K_BATCH_CLASS (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + 1 + nb)
                (flat_map b_chunks bs ++ xs) (Z.of_nat (length bs) + nb) Hao1 Hwf1 ltac:(unfold K_BATCH_CLASS; lia) Hcap1)
      as (H1 & H2 & H3 & H4).
    + intros c'. unfold held. destruct (Z.eqb_spec c' K_BATCH_CLASS); cbv beta iota; lia.
    + exact (acapx_ok_tail _ _ _ Hcap1).
    + lia.
    + lia.
    + destruct (awf_cls st1 K_BATCH_CLASS Hwf1 ltac:(unfold K_BATCH_CLASS; lia)) as (N1 & N2 & _).
      apply cache_dealloc_total; [exact Hao1| unfold K_BATCH_CLASS; lia| exact N1|
        split; [exact N2| exact (acapx_mfa _ _ _ K_BATCH_CLASS Hcap1 ltac:(unfold K_BATCH_CLASS; lia))]| exact H4|].
      apply (IH _ xs nb); auto.
      intros st' E' Hao' Hwf' Hcap'. apply Hk; auto. rewrite do_recycle_st_cons, <- E1. exact E'.
Qed.

Lemma recycle_total : forall R (P : R -> Prop) st min_size (k : astate -> AM R) m,
  addr_ok st -> awf st -> acap st -> 0 <= min_size ->
  a_qglob_bytes st = batches_bytes (a_qglob st) -> Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qglob st) ->
  (forall st', st' = recycle_st st min_size -> addr_ok st' -> awf st' -> acap st' ->
     a_qglob_bytes st' = batches_bytes (a_qglob st') -> Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qglob st') ->
     a_qglob_bytes st' <= min_size -> a_qloc st' = a_qloc st -> a_qloc_bytes st' = a_qloc_bytes st ->
     incl (achunks st') (achunks st) -> gtot P (k st') m) ->
  gtot P (recycle st min_size k) (rcost (a_qglob st) + m).
Proof.
  intros R P st min_size k m Hao Hwf Hcap Hmin HB HF Hk.
  destruct (recycle_split st min_size) as [[rest b2] bs] eqn:ES.
  destruct (recycle_split_facts st min_size rest b2 bs ES Hmin HB HF) as (P1 & L1 & B1 & B2 & W1 & C1).
  pose proof (bb_lb _ HF) as LB.
  rewrite recycle_eq by (rewrite ?ES; cbn [fst snd]; lia). rewrite ES. cbn [fst snd].
  assert (PA : Permutation (achunks st ++ []) (achunks (set_qglob rest b2 st) ++ (flat_map b_chunks bs ++ []))).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qglob]. rewrite !app_nil_r, !flat_map_app, <- !app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. exact P1. }
  apply (gmono _ _ _ (rcost bs + m)); [lia|].
  apply (do_recycle_total _ _ bs (set_qglob rest b2 st) [] 0); [exact Hao| | lia| |].
  - destruct Hwf as (W1' & W2' & W3' & W4' & W5' & W6'). unfold awf. cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qglob].
    pose proof (bb_lb _ W1). unfold Q_BATCH_BYTES in *. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5'|].
    intros c Hc. exact (W6' c Hc).
  - eapply acapx_move; [| | exact PA| | | exact Hcap]; [reflexivity| reflexivity| |lia].
    unfold nbat. cbn [a_qloc a_qglob set_qglob]. rewrite !length_app, L1. lia.
  - intros st' E' Hao' Hwf' Hcap'.
    pose proof (rkeep_do_recycle bs (set_qglob rest b2 st)) as RK. rewrite <- E' in RK.
    destruct RK as (_ & _ & _ & K4 & _ & K6 & K7 & K8 & K9). cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_qglob] in K6, K7, K8, K9.
    apply Hk; auto.
    + rewrite E'. unfold recycle_st. rewrite ES. reflexivity.
    + rewrite K8, K9. exact B1.
    + rewrite K8. exact W1.
    + rewrite K9. exact B2.
    + intros x Hx. rewrite <- (app_nil_r (achunks st)). apply (Permutation_in x (Permutation_sym PA)). apply in_or_app. left.
      unfold achunks in Hx |- *. rewrite K4, K6, K8 in Hx. exact Hx.
Qed.

(** drain (M2): the transfer, then the recycle at Q_MIN past Q_MAX; it leaves the quarantine's numbers whole *)
Lemma drain_total : forall R (P : R -> Prop) st (k : astate -> AM R) m,
  addr_ok st -> awf st -> acap st ->
  a_qloc_bytes st = batches_bytes (a_qloc st) -> a_qglob_bytes st = batches_bytes (a_qglob st) ->
  Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st) ->
  (forall st', st' = drain_st st -> addr_ok st' -> awf st' -> acap st' -> qinv st' -> incl (achunks st') (achunks st) ->
     gtot P (k st') m) ->
  gtot P (drain st k) (rcost (a_qglob st ++ a_qloc st) + m).
Proof.
  intros R P st k m Hao Hwf Hcap HL HG HF Hk. unfold drain. cbv zeta. fold (drain_xfer st).
  assert (Hao1 : addr_ok (drain_xfer st)) by exact Hao.
  assert (Hwf1 : awf (drain_xfer st)).
  { destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf, drain_xfer.
    cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qglob set_qloc].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|]. intros c Hc. exact (W6 c Hc). }
  assert (Hcap1 : acap (drain_xfer st)).
  { apply (acapx_move st (drain_xfer st) [] 0 [] 0); [reflexivity| reflexivity| | | | exact Hcap].
    - rewrite !app_nil_r. apply achunks_xfer.
    - rewrite nbat_xfer. lia.
    - lia. }
  assert (INC1 : incl (achunks (drain_xfer st)) (achunks st)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym (achunks_xfer st))). exact Hx. }
  apply Forall_app in HF as [HFl HFg].
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes (drain_xfer st))) as [OV|NO].
  - change (rcost (a_qglob st ++ a_qloc st)) with (rcost (a_qglob (drain_xfer st))).
    apply recycle_total; [exact Hao1| exact Hwf1| exact Hcap1| unfold Q_MIN; lia| | |].
    + unfold drain_xfer. cbn [a_qglob a_qglob_bytes set_qglob set_qloc]. rewrite bb_app. lia.
    + unfold drain_xfer. cbn [a_qglob set_qglob set_qloc]. apply Forall_app. split; assumption.
    + intros st' E' Hao' Hwf' Hcap' HB' HF' HM' QL' QLB' Hinc'. apply Hk; auto.
      * rewrite E'. symmetry. apply drain_st_rec. exact OV.
      * unfold drain_xfer in QL', QLB'. cbn [a_qloc a_qloc_bytes set_qglob set_qloc] in QL', QLB'.
        unfold qinv. rewrite QL', QLB'. cbn [app]. split; [reflexivity|]. split; [exact HB'|]. split; [exact HF'|].
        unfold Q_CACHE, Q_MIN, Q_MAX in *. lia.
      * intros x Hx. apply INC1. apply Hinc'. exact Hx.
  - apply (gmono _ _ _ m); [lia|]. apply Hk; [| exact Hao1| exact Hwf1| exact Hcap1| | exact INC1].
    + symmetry. apply drain_st_norec. unfold drain_xfer in NO. cbn [a_qglob_bytes set_qglob] in NO. exact NO.
    + unfold qinv, drain_xfer. cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_qglob set_qloc app].
      unfold drain_xfer in NO. cbn [a_qglob_bytes set_qglob] in NO.
      rewrite bb_app. split; [reflexivity|]. split; [lia|]. split; [apply Forall_app; split; assumption|].
      unfold Q_CACHE. lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** malloc's side, exactly: what populate and cache_alloc do to the class record                                  *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma addr_ok_pc : forall st c r, addr_ok (put_cls c r st) <-> addr_ok st.
Proof. intros. unfold addr_ok. cbn. tauto. Qed.

Lemma put_cls_ensure : forall st c nf r, put_cls c r (ensure_st st c nf) = put_cls c r st.
Proof. intros. unfold ensure_st. destruct (_ <=? _); [reflexivity| apply put_put]. Qed.

Lemma mod_plus_umap : forall x, (x + K_USER_MAP) mod K_USER_MAP = x mod K_USER_MAP.
Proof. intros x. replace (x + K_USER_MAP) with (x + 1 * K_USER_MAP) by lia. apply Z_mod_plus_full. Qed.

(** populate_free_array with the exact effect: the free count grows by the chunks carved, the carved user bytes by
    their size *)
Lemma populate_x : forall R (P : R -> Prop) st c req (k : astate -> bool -> AM R) m,
  addr_ok st -> 1 <= c <= 31 -> 0 <= req -> req * size_of_class c <= K_USER_MAP -> cls_room (get_cls st c) ->
  (forall r',
     c_num_freed r' >= c_num_freed (get_cls st c) + req ->
     (c_num_freed r' - c_num_freed (get_cls st c)) * size_of_class c = c_allocated_user r' - c_allocated_user (get_cls st c) ->
     c_count r' = c_count (get_cls st c) ->
     0 <= c_allocated_user r' <= c_mapped_user r' -> c_mapped_user r' + 64 <= UWIN ->
     0 <= c_mapped_free_array r' <= K_FREEARR_MAX ->
     (c_mapped_user (get_cls st c) mod K_USER_MAP = 0 -> c_mapped_user r' mod K_USER_MAP = 0) ->
     (c_mapped_free_array (get_cls st c) mod K_FREEARR_MAP = 0 -> c_mapped_free_array r' mod K_FREEARR_MAP = 0) ->
     (*          the carve's size, and less than one chunk left mapped beyond it *)
     c_allocated_user r' <= c_allocated_user (get_cls st c) + req * size_of_class c + K_USER_MAP ->
     c_mapped_user r' - c_allocated_user r' < size_of_class c ->
     gtot P (k (put_cls c r' st) true) m) ->
  gtot P (populate_free_array st c req k) (2 + m).
Proof.
  intros R P st c req k m Hao Hc Hreq Hrs Hr Hk.
  pose proof (size_of_class_ge32 c Hc) as Hsz.
  destruct Hr as (Hal & Hgap & Hnf & Hmfa & Hroom1 & Hroom2).
  unfold populate_free_array. cbv zeta.
  set (r := get_cls st c) in *. set (size := size_of_class c) in *.
  (* the carve and the free-array step, from either map state *)
  assert (AM : forall st1 (r1 : aclass),
      addr_ok st1 -> get_cls st1 c = r1 -> (forall r'', put_cls c r'' st1 = put_cls c r'' st) ->
      c_count r1 = c_count r -> c_num_freed r1 = c_num_freed r -> c_allocated_user r1 = c_allocated_user r ->
      c_mapped_free_array r1 = c_mapped_free_array r ->
      (c_mapped_user r1 = c_mapped_user r \/ c_mapped_user r1 = c_mapped_user r + K_USER_MAP) ->
      c_allocated_user r + req * size <= c_mapped_user r1 ->
      c_mapped_user r1 <= c_allocated_user r + req * size + K_USER_MAP ->
      gtot P (ensure_free_array st1 c (c_num_freed (get_cls st1 c)
                + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size)
               (fun st2 ok =>
                  if negb ok then k st2 false
                  else k (put_cls c (cls_set_allocated_user
                                       (c_allocated_user (get_cls st2 c)
                                        + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size * size)
                                       (cls_set_num_freed (c_num_freed (get_cls st1 c)
                                          + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size)
                                          (get_cls st2 c))) st2) true)) (S m)).
  { intros st1 r1 Hao1 E1 HP C1 N1 A1 F1 M1 Cv Mb. rewrite E1.
    pose proof (carve_facts (c_mapped_user r1 - c_allocated_user r1) size ltac:(lia) ltac:(destruct M1; lia)) as (Q0 & Q1 & Q2).
    pose proof (div_le_16384 (c_mapped_user r1 - c_allocated_user r1) size Hsz ltac:(unfold K_USER_MAP in *; destruct M1; lia)) as Q3.
    pose proof (carve_enough_nomap (c_mapped_user r1) (c_allocated_user r1) size req ltac:(lia) ltac:(lia) Hreq ltac:(lia)) as Q4.
    set (q := (c_mapped_user r1 - c_allocated_user r1) / size) in *.
    apply ensure_total_st; [exact Hao1| exact Hc| lia| rewrite E1; lia| unfold K_FREEARR_MAP, K_FREEARR_MAX in *; lia|].
    cbn [negb]. rewrite put_cls_ensure, HP.
    destruct (get_cls_ensure_eq st1 c (c_num_freed r1 + q)) as (G1 & G2 & G3 & G4 & G5). rewrite E1 in G1, G2, G3, G4, G5.
    apply Hk; cbn [c_num_freed c_count c_allocated_user c_mapped_user c_mapped_free_array cls_set_allocated_user cls_set_num_freed];
      rewrite ?G1, ?G2, ?G3, ?G4.
    - lia.
    - lia.
    - lia.
    - lia.
    - destruct M1; lia.
    - destruct G5 as [G5|G5]; rewrite G5; [lia|].
      pose proof (rup_freearr_bounds ((c_num_freed r1 + q) * 4) ltac:(lia)). unfold K_FREEARR_MAP, K_FREEARR_MAX in *. lia.
    - intros HM. destruct M1 as [M1|M1]; rewrite M1; [exact HM| rewrite mod_plus_umap; exact HM].
    - intros HM. destruct G5 as [G5|G5]; rewrite G5; [rewrite F1; exact HM| apply rup_mod; unfold K_FREEARR_MAP; lia].
    - lia.
    - lia. }
  destruct (Z.leb_spec (c_allocated_user r + req * size) (c_mapped_user r)).
  - apply (gmono _ _ _ (S m)); [lia|].
    apply (AM st r); auto. nia.
  - assert (Hums : rup (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP = K_USER_MAP).
    { apply rup_small; unfold K_USER_MAP in *; lia. }
    rewrite Hums.
    destruct (Z.ltb_spec K_FREEARR_OFF (c_mapped_user r + K_USER_MAP)); [unfold UWIN, K_FREEARR_OFF in *; lia|].
    destruct (Z.ltb_spec UWIN (c_mapped_user r + K_USER_MAP + 64)); [lia|].
    unfold ev. apply gtotal_vis.
    + apply good_fixed_exists. unfold addr_ok, region_beg, K_REGION, UWIN, K_USER_MAP, TWO64 in *. nia.
    + intros a Ha. apply fixed_addr_nonzero_good in Ha.
      2:{ unfold addr_ok, region_beg, K_REGION in *. nia. }
      destruct Ha as [-> Herr]. rewrite fixed_answer_ok_self. cbn [negb]. rewrite Herr.
      apply (AM (put_cls c (cls_set_mapped_user (c_mapped_user r + K_USER_MAP) r) st)
                (cls_set_mapped_user (c_mapped_user r + K_USER_MAP) r)).
      * apply addr_ok_pc. exact Hao.
      * apply get_put_eq.
      * intros r''. apply put_put.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * right. reflexivity.
      * cbn [c_mapped_user cls_set_mapped_user]. lia.
      * cbn [c_mapped_user cls_set_mapped_user]. lia.
Qed.

(** cache_alloc with the exact effect: one chunk leaves the class's free array + cache *)
Lemma cache_alloc_x : forall R (P : R -> Prop) st c (k : astate -> bool -> AM R) m,
  addr_ok st -> awf st -> 1 <= c <= 31 -> cls_room (get_cls st c) ->
  (forall st1 r', (st1 = st \/ st1 = init_cache st) -> cls_wf (max_count st1 c) r' ->
     (c_num_freed r' + c_count r' + 1) * size_of_class c + c_allocated_user (get_cls st c)
       = (c_num_freed (get_cls st c) + c_count (get_cls st c)) * size_of_class c + c_allocated_user r' ->
     c_mapped_user r' + 64 <= UWIN -> c_mapped_free_array r' <= K_FREEARR_MAX ->
     carve_ok (size_of_class c) (get_cls st c) r' ->                   
     gtot P (k (put_cls c r' st1) true) m) ->
  gtot P (cache_alloc st c k) (2 + m).
Proof.
  intros R P st c k m Hao Hwf Hc Hroom Hk.
  pose proof Hroom as (Hal & Hgap & Hnf & Hmfa & Hroom1 & Hroom2).
  pose proof Hwf as (_ & _ & _ & _ & _ & W6). pose proof (W6 c Hc) as WF. pose proof WF as (F1 & F2 & F3 & F4 & F5 & F6).
  pose proof (size_of_class_ge32 c Hc) as Hsz. pose proof (max_cached_range c) as MC.
  pose proof (max_count_le st c) as MCL.
  unfold cache_alloc. cbv zeta.
  destruct (Z.ltb_spec 0 (c_count (get_cls st c))).
  - apply (gmono _ _ _ m); [lia|]. apply Hk; [left; reflexivity| | cbn; lia| cbn; unfold K_USER_MAP in *; lia| exact (proj2 Hmfa)|
                                             apply carve_ok_same; reflexivity].
    unfold cls_wf. cbn. lia.
  - rewrite max_count_init_cache, get_cls_init_cache.
    assert (Hhalf : 1 <= max_cached c / 2 <= 8 /\ 2 * (max_cached c / 2) <= max_cached c).
    { split. split; [apply Z.div_le_lower_bound|apply Z.div_le_upper_bound]; lia. apply Z.mul_div_le; lia. }
    assert (C0 : c_count (get_cls st c) = 0) by lia.
    destruct (Z.leb_spec (max_cached c / 2) (c_num_freed (get_cls st c))).
    + destruct (Z.ltb_spec (c_num_freed (get_cls st c)) (max_cached c / 2)); [lia|].
      apply (gmono _ _ _ m); [lia|].
      apply Hk; [right; reflexivity| | cbn; lia| cbn; lia| cbn; lia| apply carve_ok_same; reflexivity].
      rewrite max_count_init_cache. unfold cls_wf. cbn. lia.
    + apply populate_x.
      * exact (proj2 (addr_ok_ic st) Hao).
      * exact Hc.
      * lia.
      * assert (max_cached c / 2 * size_of_class c <= K_USER_MAP).
        { assert (forallb (fun c => max_cached c / 2 * size_of_class c <=? K_USER_MAP) (zseq 1 31) = true) as HZ
            by (vm_compute; reflexivity).
          rewrite forallb_forall in HZ. apply Z.leb_le. apply HZ. apply zseq_spec. lia. }
        nia.
      * rewrite get_cls_init_cache. exact Hroom.
      * intros r' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. rewrite get_cls_init_cache in H1, H2, H3, H7, H8, H9. rewrite get_put_eq.
        destruct (Z.ltb_spec (c_num_freed r') (max_cached c / 2)); [lia|]. cbn [negb]. rewrite put_put.
        apply Hk; [right; reflexivity| | cbn; rewrite C0, Z.add_0_r;   (* r2 speed edit (    ): was `cbn; nia` *)
                     replace (c_num_freed r' - max_cached c / 2 + (max_cached c / 2 - 1) + 1) with (c_num_freed r') by lia;
                     rewrite Z.mul_sub_distr_r in H2; lia| cbn; lia| cbn; lia|
                   unfold carve_ok; cbn [c_allocated_user c_mapped_user cls_set_count cls_set_num_freed];
                   rewrite C0, Z.add_0_r; rewrite Z.mul_sub_distr_r in H9; pose proof (half_cached_le_max c Hc); split; lia].
        rewrite max_count_init_cache. unfold cls_wf. cbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact (H7 F5)| exact (H8 F6)].
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** free                                                                                                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** the quarantine's accounting (qinv without its two bounds) *)
Definition qacc (st : astate) : Prop :=
     a_qloc_bytes st = batches_bytes (a_qloc st) /\ a_qglob_bytes st = batches_bytes (a_qglob st)
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st).

Lemma qinv_qacc : forall st, qinv st -> qacc st.
Proof. intros st (Q1 & Q2 & Q3 & _). split; [exact Q1| split; [exact Q2| exact Q3]]. Qed.

Lemma rcost_app : forall l1 l2, rcost (l1 ++ l2) = (rcost l1 + rcost l2)%nat.
Proof. induction l1 as [|b l1 IH]; intros; [reflexivity|]. cbn [app rcost]. rewrite IH. lia. Qed.

(** the local cache enqueue leaves (its batches and bytes): it depends on the queues only, not on the class records *)
Definition enq_q (st : astate) (ch : achunk) : list abatch * Z :=
  let n := chunk_size ch in
  match rev (a_qloc st) with
  | [] => (a_qloc st ++ [mkABatch 1 (n + Q_BATCH_BYTES) [ch]], a_qloc_bytes st + n + Q_BATCH_BYTES)
  | b :: rl => if b_count b =? Q_BATCH then (a_qloc st ++ [mkABatch 1 (n + Q_BATCH_BYTES) [ch]], a_qloc_bytes st + n + Q_BATCH_BYTES)
               else (rev (mkABatch (b_count b + 1) (b_size b + n) (ch :: b_chunks b) :: rl), a_qloc_bytes st + n)
  end.

(** the queue a chunk joins: appended to the last batch, or a new batch of its own *)
Lemma enqueue_x : forall R (P : R -> Prop) st ch (k : astate -> AM R) m,
  addr_ok st -> awf st -> acapx st [ch] 0 -> 0 <= chunk_size ch -> qacc st -> cls_room (get_cls st K_BATCH_CLASS) ->
  (forall st', addr_ok st' -> awf st' -> acap st' -> qacc st' -> a_qglob st' = a_qglob st ->
     a_qglob_bytes st' = a_qglob_bytes st -> incl (achunks st') (ch :: achunks st) ->
     (rcost (a_qglob st' ++ a_qloc st') <= rcost (a_qglob st ++ a_qloc st) + 3)%nat ->
     a_live st' = a_live st -> a_next st' = a_next st ->
     a_qloc st' = fst (enq_q st ch) -> a_qloc_bytes st' = snd (enq_q st ch) ->
     (*          only the batch class moves, by a carve at most; a_nres stays *)
     (forall c, c <> K_BATCH_CLASS -> get_cls st' c = get_cls st c) ->
     carve_ok (size_of_class K_BATCH_CLASS) (get_cls st K_BATCH_CLASS) (get_cls st' K_BATCH_CLASS) ->
     a_nres st' = a_nres st ->
     gtot P (k st') m) ->
  gtot P (enqueue st ch k) (2 + m).
Proof.
  intros R P st ch k m Hao Hwf Hcap Hn Hq Hroom Hk.
  pose proof batch_class_facts as (Bsz & Bmc & _).
  destruct Hq as (Q1 & Q2 & Q3).
  unfold enqueue. cbv zeta.
  assert (NB : enq_q st ch = (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]],
                              a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES) ->
               gtot P (cache_alloc st K_BATCH_CLASS (fun st1 ok =>
                 if negb ok then aundef_ USpin (k st1)
                 else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                  (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1))) (2 + m)).
  { intros ENQ. apply cache_alloc_x; [exact Hao| exact Hwf| unfold K_BATCH_CLASS; lia| exact Hroom|].
    intros st1 r' E1 WF' EQ' M' F' CV'. cbn [negb].
    assert (S1 : (forall c, get_cls st1 c = get_cls st c) /\ (forall c, max_count st c <= max_count st1 c)
                 /\ a_nsec st1 = a_nsec st /\ rkeep st st1 /\ addr_ok st1).
    { destruct E1 as [-> | ->].
      - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [apply rkeep_refl| exact Hao].
      - split; [intros; apply get_cls_init_cache|]. split; [intros c; rewrite max_count_init_cache; apply max_count_le|].
        split; [unfold init_cache; destruct (a_cinit st); reflexivity|].
        split; [apply rkeep_init_cache| exact (proj2 (addr_ok_ic st) Hao)]. }
    destruct S1 as (SC & SM & SN & SK & SA).
    destruct SK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    set (nbt := mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]).
    assert (PA : Permutation (achunks st ++ [ch])
                   (achunks (set_qloc (a_qloc (put_cls K_BATCH_CLASS r' st1) ++ [nbt])
                       (a_qloc_bytes (put_cls K_BATCH_CLASS r' st1) + chunk_size ch + Q_BATCH_BYTES)
                       (put_cls K_BATCH_CLASS r' st1)))).
    { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc put_cls set_cls]. rewrite K4, K6, K8.
      rewrite <- app_assoc. apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map b_chunks nbt app].
      rewrite <- !app_assoc. apply Permutation_app_head. cbn [app]. apply Permutation_sym, Permutation_cons_append. }
    apply Hk.
    - apply (proj2 (addr_ok_pc _ _ _)). exact SA.
    - destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
      cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qloc put_cls set_cls].
      rewrite K3, SN, K7, K9, K2. unfold Q_BATCH_BYTES. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact W5|]. intros c Hc.
      change (max_count (set_qloc _ _ (put_cls K_BATCH_CLASS r' st1)) c) with (max_count st1 c).
      change (get_cls (set_qloc _ _ (put_cls K_BATCH_CLASS r' st1)) c) with (get_cls (put_cls K_BATCH_CLASS r' st1) c).
      destruct (Z.eq_dec K_BATCH_CLASS c) as [<-|NE].
      + rewrite get_put_eq. exact WF'.
      + rewrite get_put_ne by exact NE. rewrite SC. eapply cls_wf_mono; [apply SM| apply W6; exact Hc].
    - destruct Hcap as (A1 & A2 & A3 & A4). split; [|split; [|split]].
      + rewrite app_nil_r. eapply Permutation_Forall; [exact PA| exact A1].
      + rewrite app_nil_r. rewrite <- (nsecs_perm _ _ PA). cbn [a_nsec set_qloc put_cls set_cls]. rewrite SN. exact A2.
      + lia.
      + intros c Hc.
        change (get_cls (set_qloc _ _ (put_cls K_BATCH_CLASS r' st1)) c) with (get_cls (put_cls K_BATCH_CLASS r' st1) c).
        assert (HH : held (set_qloc (a_qloc (put_cls K_BATCH_CLASS r' st1) ++ [nbt])
                       (a_qloc_bytes (put_cls K_BATCH_CLASS r' st1) + chunk_size ch + Q_BATCH_BYTES)
                       (put_cls K_BATCH_CLASS r' st1)) [] 0 c
                     = held st [ch] 0 c + (if c =? K_BATCH_CLASS then 1 else 0)).
        { unfold held. rewrite app_nil_r, <- (nprim_perm c _ _ PA). unfold nbat.
          cbn [a_qloc a_qglob set_qloc put_cls set_cls]. rewrite K6, K8, !length_app. cbn [length].
          destruct (c =? K_BATCH_CLASS); lia. }
        rewrite HH. destruct (Z.eq_dec K_BATCH_CLASS c) as [<-|NE].
        * rewrite get_put_eq, Z.eqb_refl. specialize (A4 K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS; lia)).
          destruct A4 as (C1 & C2 & C3). rewrite Bsz in *.
          split; [lia|]. split; [exact M'| exact F'].
        * rewrite get_put_ne by exact NE. rewrite SC. replace (c =? K_BATCH_CLASS) with false by (symmetry; apply Z.eqb_neq; lia).
          rewrite Z.add_0_r. apply A4. exact Hc.
    - split; [|split].
      + cbn [a_qloc a_qloc_bytes set_qloc put_cls set_cls]. rewrite K6, K7, bb_app, Q1. cbn [nbt b_size batches_bytes fold_right]. lia.
      + cbn [a_qglob a_qglob_bytes set_qloc put_cls set_cls]. rewrite K8, K9. exact Q2.
      + cbn [a_qloc a_qglob set_qloc put_cls set_cls]. rewrite K6, K8. rewrite <- app_assoc.
        apply Forall_app in Q3 as [Q31 Q32]. apply Forall_app. split; [exact Q31|].
        constructor; [cbn [nbt b_size]; lia| exact Q32].
    - cbn [a_qglob set_qloc put_cls set_cls]. exact K8.
    - cbn [a_qglob_bytes set_qloc put_cls set_cls]. exact K9.
    - intros x Hx. apply (Permutation_in x (Permutation_sym PA)) in Hx. apply in_app_or in Hx as [Hx|[<-|[]]].
      + right. exact Hx.
      + left. reflexivity.
    - cbn [a_qloc a_qglob set_qloc put_cls set_cls]. rewrite K6, K8, !rcost_app. cbn [rcost nbt b_chunks length]. lia.
    - cbn [a_live set_qloc put_cls set_cls]. exact K4.
    - cbn [a_next set_qloc put_cls set_cls]. exact K5.
    - cbn [a_qloc set_qloc put_cls set_cls]. rewrite K6, ENQ. reflexivity.
    - cbn [a_qloc_bytes set_qloc put_cls set_cls]. rewrite K7, ENQ. reflexivity.
    - intros c NE. change (get_cls (set_qloc _ _ (put_cls K_BATCH_CLASS r' st1)) c) with (get_cls (put_cls K_BATCH_CLASS r' st1) c).
      rewrite get_put_ne by (intros E; apply NE; symmetry; exact E). apply SC.
    - change (get_cls (set_qloc _ _ (put_cls K_BATCH_CLASS r' st1)) K_BATCH_CLASS)
        with (get_cls (put_cls K_BATCH_CLASS r' st1) K_BATCH_CLASS). rewrite get_put_eq. exact CV'.
    - cbn [a_nres set_qloc put_cls set_cls]. exact K3. }
  destruct (rev (a_qloc st)) as [|b rl] eqn:ER; [apply NB; unfold enq_q; rewrite ER; reflexivity|].
  destruct (b_count b =? Q_BATCH) eqn:EF; [apply NB; unfold enq_q; rewrite ER, EF; reflexivity|].
  (* appended to the last batch *)
  assert (QL : a_qloc st = rev rl ++ [b]).
  { rewrite <- (rev_involutive (a_qloc st)), ER. reflexivity. }
  set (b' := mkABatch (b_count b + 1) (b_size b + chunk_size ch) (ch :: b_chunks b)).
  assert (PA : Permutation (achunks st ++ [ch])
                 (achunks (set_qloc (rev (b' :: rl)) (a_qloc_bytes st + chunk_size ch) st) ++ [])).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc rev]. rewrite QL, app_nil_r, <- app_assoc.
    apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map]. unfold b'. cbn [b_chunks].
    rewrite !app_nil_r, <- !app_assoc. cbn [app]. apply Permutation_app_head.
    rewrite app_assoc. apply Permutation_sym, Permutation_cons_append. }
  apply (gmono _ _ _ m); [lia|]. apply Hk.
  - exact Hao.
  - destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf. cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qloc].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|]. intros c Hc. exact (W6 c Hc).
  - apply (acapx_move st _ [ch] 0 [] 0); [reflexivity| reflexivity| exact PA| | lia| exact Hcap].
    unfold nbat. cbn [a_qloc a_qglob set_qloc rev]. rewrite QL, !length_app. cbn [length]. lia.
  - split; [|split].
    + cbn [a_qloc a_qloc_bytes set_qloc rev]. rewrite Q1, QL, !bb_app. cbn [b' b_size batches_bytes fold_right]. lia.
    + exact Q2.
    + cbn [a_qloc a_qglob set_qloc rev]. rewrite QL in Q3. rewrite <- !app_assoc in Q3 |- *.
      apply Forall_app in Q3 as [Q31 Q32]. apply Forall_cons_iff in Q32 as [Q33 Q34].
      apply Forall_app. split; [exact Q31|]. constructor; [cbn [b' b_size]; lia| exact Q34].
  - reflexivity.
  - reflexivity.
  - intros x Hx. rewrite <- (app_nil_r (achunks _)) in Hx. apply (Permutation_in x (Permutation_sym PA)) in Hx.
    apply in_app_or in Hx as [Hx|[<-|[]]]; [right; exact Hx| left; reflexivity].
  - cbn [a_qloc a_qglob set_qloc rev]. rewrite QL, !rcost_app. cbn [rcost b' b_chunks length]. lia.
  - reflexivity.
  - reflexivity.
  - unfold enq_q. rewrite ER, EF. reflexivity.
  - unfold enq_q. rewrite ER, EF. reflexivity.
  - intros c _. reflexivity.
  - apply carve_ok_same; reflexivity.
  - reflexivity.
Qed.

Lemma drain_st_live : forall st, a_live (drain_st st) = a_live st /\ a_next (drain_st st) = a_next st.
Proof.
  intros st. unfold drain_st. cbv zeta. destruct (_ <? _); [|split; reflexivity].
  rewrite recycle_st_eq.
  pose proof (rkeep_do_recycle (snd (recycle_split (drain_xfer st) Q_MIN))
                (set_qglob (fst (fst (recycle_split (drain_xfer st) Q_MIN)))
                           (snd (fst (recycle_split (drain_xfer st) Q_MIN))) (drain_xfer st))) as (_ & _ & _ & K4 & K5 & _).
  rewrite K4, K5. split; reflexivity.
Qed.

(** the queues afree leaves, computed from the queues alone (the class records never decide them) *)
Definition afree_qs (st : astate) (id : aptr) : astate :=
  match (a_live st) !! id with
  | None => st
  | Some ch => let s1 := set_live (delete id (a_live st)) st in
               let s2 := set_qloc (fst (enq_q s1 ch)) (snd (enq_q s1 ch)) s1 in
               if Q_CACHE <? a_qloc_bytes s2 then drain_st s2 else s2
  end.

(** drain_st's queues depend only on the queues it starts from *)
Lemma drain_st_queues : forall s s', a_qloc s = a_qloc s' -> a_qloc_bytes s = a_qloc_bytes s' ->
  a_qglob s = a_qglob s' -> a_qglob_bytes s = a_qglob_bytes s' ->
  a_qloc (drain_st s) = a_qloc (drain_st s') /\ a_qglob (drain_st s) = a_qglob (drain_st s').
Proof.
  intros s s' L1 L2 G1 G2. unfold drain_st. cbv zeta.
  change (a_qglob_bytes (drain_xfer s)) with (a_qglob_bytes s + a_qloc_bytes s).
  change (a_qglob_bytes (drain_xfer s')) with (a_qglob_bytes s' + a_qloc_bytes s'). rewrite L2, G2.
  assert (ES : recycle_split (drain_xfer s) Q_MIN = recycle_split (drain_xfer s') Q_MIN).
  { unfold recycle_split, drain_xfer. cbn [a_qglob a_qglob_bytes set_qglob set_qloc]. rewrite L1, L2, G1, G2. reflexivity. }
  destruct (_ <? _).
  - rewrite !recycle_st_eq, ES.
    pose proof (rkeep_do_recycle (snd (recycle_split (drain_xfer s') Q_MIN))
                  (set_qglob (fst (fst (recycle_split (drain_xfer s') Q_MIN)))
                             (snd (fst (recycle_split (drain_xfer s') Q_MIN))) (drain_xfer s))) as (_ & _ & _ & _ & _ & A6 & _ & A8 & _).
    pose proof (rkeep_do_recycle (snd (recycle_split (drain_xfer s') Q_MIN))
                  (set_qglob (fst (fst (recycle_split (drain_xfer s') Q_MIN)))
                             (snd (fst (recycle_split (drain_xfer s') Q_MIN))) (drain_xfer s'))) as (_ & _ & _ & _ & _ & B6 & _ & B8 & _).
    rewrite A6, A8, B6, B8. split; reflexivity.
  - unfold drain_xfer. cbn [a_qloc a_qglob set_qglob set_qloc]. rewrite L1, G1. split; reflexivity.
Qed.

(** side 2's free of a live chunk is total WITHOUT the quarantine premise: drain recycles (M2). It keeps the
    quarantine's numbers and the capacity, the id counter and the live map less [id]; the chunks after are among
    those before, and the queues after are afree_qs's.          every class moves by a carve at most (only the batch
    class can carve, for the local cache's new batch), and a_nres stays *)
Theorem afree_total_x : forall st id ch,
  addr_ok st -> awf st -> qinv st -> acap st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
  cls_room (get_cls st K_BATCH_CLASS) ->
  exists n, gtot (fun st' => (addr_ok st' /\ awf st' /\ qinv st' /\ acap st' /\ incl (achunks st') (achunks st)
                              /\ a_next st' = a_next st /\ a_live st' = delete id (a_live st)
                              /\ a_qloc st' = a_qloc (afree_qs st id) /\ a_qglob st' = a_qglob (afree_qs st id))
                             /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c))
                             /\ a_nres st' = a_nres st)
                 (afree st (Some id)) n.
Proof.
  intros st id ch Hao Hwf Hq Hcap Hlive Hn Hroom.
  exists (2 + (rcost (a_qglob st ++ a_qloc st) + 3))%nat.
  unfold afree. rewrite Hlive. cbv zeta. destruct (Z.leb_spec (chunk_size ch) Q_MAX) as [_|GT]; [|lia].
  assert (PL : Permutation (achunks st ++ []) (achunks (set_live (delete id (a_live st)) st) ++ [ch])).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_live]. rewrite app_nil_r.
    pose proof (map_to_list_delete (a_live st) id ch Hlive) as PM.
    apply (Permutation_map snd) in PM. cbn [map snd] in PM.
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_sym; exact PM|].
    cbn [app]. rewrite app_assoc. apply Permutation_cons_append. }
  assert (INL : incl (achunks (set_live (delete id (a_live st)) st)) (achunks st)).
  { intros x Hx. rewrite <- (app_nil_r (achunks st)). apply (Permutation_in x (Permutation_sym PL)).
    apply in_or_app. left. exact Hx. }
  assert (INC : In ch (achunks st)).
  { rewrite <- (app_nil_r (achunks st)). apply (Permutation_in ch (Permutation_sym PL)). apply in_or_app. right. left. reflexivity. }
  apply enqueue_x.
  - exact Hao.
  - exact Hwf.
  - apply (acapx_move st _ [] 0 [ch] 0); [reflexivity| reflexivity| exact PL| reflexivity| lia| exact Hcap].
  - lia.
  - exact (qinv_qacc st Hq).
  - exact Hroom.
  - intros st2 Hao2 Hwf2 Hcap2 Hq2 G2 GB2 Hinc2 Hcost2 HL2 HN2 QL2 QLB2 SC2 CV2 NR2.
    cbn [a_qglob a_qglob_bytes a_live a_next set_live] in G2, GB2, HL2, HN2.
    assert (CVS : forall st3, ukeep st2 st3 ->
                    forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st3 c)).
    { intros st3 UK c Hc. destruct (UK c) as [UA UM]. destruct (Z.eq_dec c K_BATCH_CLASS) as [->|NE].
      - exact (carve_ok_then_same _ _ _ _ CV2 UA UM).
      - apply carve_ok_same; [rewrite UA, (SC2 c NE); reflexivity| rewrite UM, (SC2 c NE); reflexivity]. }
    assert (INC2 : forall st3, incl (achunks st3) (achunks st2) -> incl (achunks st3) (achunks st)).
    { intros st3 H3 x Hx. apply H3 in Hx. apply Hinc2 in Hx. destruct Hx as [<-|Hx]; [exact INC| apply INL; exact Hx]. }
    assert (AQ : afree_qs st id = (if Q_CACHE <? a_qloc_bytes st2
                                   then drain_st (set_qloc (fst (enq_q (set_live (delete id (a_live st)) st) ch))
                                                           (snd (enq_q (set_live (delete id (a_live st)) st) ch))
                                                           (set_live (delete id (a_live st)) st))
                                   else set_qloc (fst (enq_q (set_live (delete id (a_live st)) st) ch))
                                                 (snd (enq_q (set_live (delete id (a_live st)) st) ch))
                                                 (set_live (delete id (a_live st)) st))).
    { unfold afree_qs. rewrite Hlive. cbv zeta. cbn [a_qloc_bytes set_qloc]. rewrite <- QLB2. reflexivity. }
    destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [QC|QC].
    + apply (gmono _ _ _ (rcost (a_qglob st2 ++ a_qloc st2) + 0)); [cbn [a_qglob a_qloc set_live] in Hcost2; lia|].
      destruct Hq2 as (QA1 & QA2 & QA3).
      apply drain_total; [exact Hao2| exact Hwf2| exact Hcap2| exact QA1| exact QA2| exact QA3|].
      intros st3 E3 Hao3 Hwf3 Hcap3 Hq3 Hinc3. apply gtotal_ret.
      destruct (ukeep_drain st2) as [UK NR]. rewrite <- E3 in UK, NR.
      split; [|split; [exact (CVS st3 UK)| rewrite NR, NR2; reflexivity]].
      split; [exact Hao3|]. split; [exact Hwf3|]. split; [exact Hq3|]. split; [exact Hcap3|].
      split; [apply INC2; exact Hinc3|]. destruct (drain_st_live st2) as [DL DN].
      split; [rewrite E3, DN, HN2; reflexivity|]. split; [rewrite E3, DL, HL2; reflexivity|].
      rewrite AQ, E3. apply drain_st_queues; cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_qloc set_live].
      * exact QL2.
      * exact QLB2.
      * exact G2.
      * exact GB2.
    + apply gtotal_ret. split; [|split; [exact (CVS st2 (ukeep_refl st2))| exact NR2]].
      split; [exact Hao2|]. split; [exact Hwf2|].
      split.
      * destruct Hq2 as (QA1 & QA2 & QA3). destruct Hq as (_ & _ & _ & _ & QM).
        split; [exact QA1|]. split; [exact QA2|]. split; [exact QA3|]. split; [exact QC|]. rewrite GB2. exact QM.
      * split; [exact Hcap2|]. split; [apply INC2; intros x Hx; exact Hx|]. split; [exact HN2|]. split; [exact HL2|].
        rewrite AQ. cbn [a_qloc a_qglob set_qloc set_live]. split; [exact QL2| exact G2].
Qed.

Corollary afree_total : forall st id ch,
  addr_ok st -> awf st -> qinv st -> acap st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
  cls_room (get_cls st K_BATCH_CLASS) ->
  exists n, gtot (fun st' => addr_ok st' /\ awf st' /\ qinv st' /\ acap st' /\ incl (achunks st') (achunks st)
                             /\ a_next st' = a_next st /\ a_live st' = delete id (a_live st)
                             /\ a_qloc st' = a_qloc (afree_qs st id) /\ a_qglob st' = a_qglob (afree_qs st id))
                 (afree st (Some id)) n.
Proof.
  intros st id ch Hao Hwf Hq Hcap Hlive Hn Hroom.
  destruct (afree_total_x st id ch Hao Hwf Hq Hcap Hlive Hn Hroom) as [n Hn'].
  exists n. exact (gtotal_mono AV ATOP _ _ _ _ n n (fun r H => proj1 H) (le_n n) Hn').
Qed.

End QTot.

(** the must-avoid list after free: its secondary ranges are among those before *)
Lemma asec_ranges_incl : forall st st', incl (achunks st') (achunks st) -> incl (asec_ranges st') (asec_ranges st).
Proof.
  intros st st' H iv Hiv. unfold asec_ranges in *. apply in_flat_map in Hiv as (c & Hc & Hi).
  apply in_flat_map. exists c. split; [apply H; exact Hc| exact Hi].
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** **          the batches' shape                                                                                    *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition bsum (l : list achunk) : Z := fold_right (fun ch a => chunk_size ch + a) 0 l.

(** a batch's bytes are its header's and its chunks' sizes; its count is the number of its chunks, at most Q_BATCH *)
Definition bshape (b : abatch) : Prop :=
  b_size b = Q_BATCH_BYTES + bsum (b_chunks b) /\ b_count b = Z.of_nat (length (b_chunks b)) /\ b_count b <= Q_BATCH.

Definition qshape (st : astate) : Prop := Forall bshape (a_qloc st ++ a_qglob st).

Lemma bsum_cons : forall ch l, bsum (ch :: l) = chunk_size ch + bsum l.
Proof. reflexivity. Qed.

Lemma bsum_app : forall l1 l2, bsum (l1 ++ l2) = bsum l1 + bsum l2.
Proof. induction l1 as [|ch l1 IH]; intros l2; [cbn [app]; unfold bsum at 2; cbn [fold_right]; lia|]. cbn [app]. rewrite !bsum_cons, IH. lia. Qed.

Lemma qshape_queues : forall s s', a_qloc s' = a_qloc s -> a_qglob s' = a_qglob s -> qshape s -> qshape s'.
Proof. intros s s' L G H. unfold qshape in *. rewrite L, G. exact H. Qed.

Lemma qshape_init : forall sb pa, qshape (ainit sb pa).
Proof. intros. unfold qshape. cbn. constructor. Qed.

Lemma merge_batches_shape : forall rest cur l ex exb,
  merge_batches cur rest = (l, ex, exb) -> Forall bshape (cur :: rest) -> Forall bshape l.
Proof.
  induction rest as [|nx rest IH]; intros cur l ex exb E HF; cbn [merge_batches] in E.
  - inversion E; subst. exact HF.
  - apply Forall_cons_iff in HF as [Hc HF]. apply Forall_cons_iff in HF as [Hn HF].
    destruct (b_count cur + b_count nx <=? Q_BATCH) eqn:LE.
    + apply Z.leb_le in LE. destruct (merge_batches _ rest) as [[l1 ex1] exb1] eqn:E1. inversion E; subst.
      apply (IH _ _ _ _ E1). constructor; [|exact HF].
      destruct Hc as (C1 & C2 & C3). destruct Hn as (N1 & N2 & N3).
      unfold bshape. cbn [b_size b_count b_chunks]. rewrite bsum_app, length_app. lia.
    + destruct (merge_batches nx rest) as [[l1 ex1] exb1] eqn:E1. inversion E; subst.
      constructor; [exact Hc|]. apply (IH _ _ _ _ E1). constructor; assumption.
Qed.

(** the batches a recycle leaves in the global cache keep their shape *)
Lemma recycle_split_shape : forall st min rest b2 bs,
  recycle_split st min = (rest, b2, bs) -> Forall bshape (a_qglob st) -> Forall bshape rest.
Proof.
  intros st min rest b2 bs E HF. unfold recycle_split in E. cbv zeta in E.
  assert (MS : forall gl ex exb,
      (if (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <? a_qglob_bytes st)
          && (a_qglob_bytes st * 100 <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) * 200)
       then match a_qglob st with [] => ([], [], 0) | b :: rest0 => merge_batches b rest0 end
       else (a_qglob st, [], 0)) = (gl, ex, exb) -> Forall bshape gl).
  { intros gl ex exb EM. destruct (_ && _).
    - destruct (a_qglob st) as [|b0 rest0] eqn:EQ.
      + inversion EM; subst. constructor.
      + exact (merge_batches_shape rest0 b0 gl ex exb EM HF).
    - inversion EM; subst. exact HF. }
  destruct (if _ && _ then _ else _) as [[gl ex] exb] eqn:EM.
  pose proof (MS gl ex exb eq_refl) as W.
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min) as [[taken rest1] b21] eqn:ED. inversion E; subst.
  destruct (dequeue_while_facts _ _ _ _ _ _ ED) as (T1 & _ & _).
  rewrite <- T1 in W. apply Forall_app in W as [_ W]. exact W.
Qed.

Lemma qshape_drain : forall s, qshape s -> qshape (drain_st s).
Proof.
  intros s HF. unfold qshape in *.
  assert (HX : Forall bshape (a_qglob (drain_xfer s))).
  { unfold drain_xfer. cbn [a_qglob set_qglob set_qloc]. apply Forall_app in HF as [H1 H2]. apply Forall_app. split; assumption. }
  unfold drain_st. cbv zeta. destruct (_ <? _).
  - pose proof (recycle_st_queues (drain_xfer s) Q_MIN) as RQ.
    destruct (recycle_split (drain_xfer s) Q_MIN) as [[rest b2] bs] eqn:ES.
    destruct RQ as (R1 & _ & R3 & _). rewrite R1, R3.
    change (a_qloc (drain_xfer s)) with (@nil abatch). cbn [app].
    exact (recycle_split_shape _ _ _ _ _ ES HX).
  - change (a_qloc (drain_xfer s)) with (@nil abatch). cbn [app]. exact HX.
Qed.

Lemma enq_q_shape : forall st ch, Forall bshape (a_qloc st) -> Forall bshape (fst (enq_q st ch)).
Proof.
  intros st ch HF. unfold enq_q. cbv zeta.
  assert (NB : Forall bshape (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])).
  { apply Forall_app. split; [exact HF|]. constructor; [|constructor].
    unfold bshape. cbn [b_size b_count b_chunks length]. rewrite bsum_cons. unfold bsum, Q_BATCH. cbn [fold_right]. lia. }
  destruct (rev (a_qloc st)) as [|b rl] eqn:ER; [exact NB|].
  destruct (b_count b =? Q_BATCH) eqn:EF; [exact NB|].
  cbn [fst]. assert (QL : a_qloc st = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc st)), ER; reflexivity).
  rewrite QL in HF. apply Forall_app in HF as [H1 H2]. apply Forall_cons_iff in H2 as [Hb _].
  cbn [rev]. apply Forall_app. split; [exact H1|]. constructor; [|constructor].
  destruct Hb as (B1 & B2 & B3). apply Z.eqb_neq in EF. unfold bshape. cbn [b_size b_count b_chunks length].
  rewrite bsum_cons. lia.
Qed.

(** a free leaves the batches their shape: the queues it computes (afree_total's post says they are afree_qs's) *)
Lemma qshape_afree_qs : forall st id, qshape st -> qshape (afree_qs st id).
Proof.
  intros st id HQ. unfold afree_qs. destruct ((a_live st) !! id) as [ch|]; [|exact HQ]. cbv zeta.
  set (s1 := set_live (delete id (a_live st)) st).
  assert (H2 : qshape (set_qloc (fst (enq_q s1 ch)) (snd (enq_q s1 ch)) s1)).
  { unfold qshape in *. cbn [a_qloc a_qglob set_qloc]. apply Forall_app in HQ as [Q1 Q2].
    apply Forall_app. split; [apply enq_q_shape; exact Q1| exact Q2]. }
  destruct (_ <? _); [apply qshape_drain; exact H2| exact H2].
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** **          what the quarantine holds, per class                                                                  *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** a chunk as malloc makes it: at least one byte; a primary one of its request's class, a secondary one past 64512 *)
Definition achunk_wf (ch : achunk) : Prop :=
  1 <= chunk_size ch
  /\ match ch with CPrim c n => is_primary n = true /\ c = class_id (needed_size n) | CSec _ _ n => 64512 < n end.

(** the class memory of a primary request of n >= 1 bytes: 8 * f(n) <= 29 * n + 232, and 8 * f(n) <= 29 * n in the
    batch class (         's                    , here by computation over every primary n) *)
Definition qm_ok (n : Z) : bool :=
  let c := class_id (needed_size n) in
  (8 * size_of_class c <=? 29 * n + 232) && (negb (c =? K_BATCH_CLASS) || (8 * size_of_class c <=? 29 * n)).

Lemma qm_ok_range : forallb qm_ok (zseq 1 (Z.to_nat 64512)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma qm_facts : forall n, 1 <= n -> is_primary n = true ->
  8 * size_of_class (class_id (needed_size n)) <= 29 * n + 232
  /\ (class_id (needed_size n) = K_BATCH_CLASS -> 8 * size_of_class (class_id (needed_size n)) <= 29 * n).
Proof.
  intros n Hn Hp.
  assert (n <= 64512) by (destruct (Z_le_gt_dec n 64512); auto; rewrite large_not_primary in Hp by lia; discriminate).
  pose proof (forallb_zseq qm_ok 1 (Z.to_nat 64512) qm_ok_range n ltac:(rewrite Z2Nat.id; lia)) as Q.
  unfold qm_ok in Q. cbv zeta in Q. apply andb_prop in Q as [Q1 Q2]. apply Z.leb_le in Q1. split; [exact Q1|].
  intros E. rewrite E in Q2 |- *. rewrite Z.eqb_refl in Q2. cbn [negb orb] in Q2. apply Z.leb_le in Q2. exact Q2.
Qed.

Lemma nprim_mem_le : forall c l, c <> K_BATCH_CLASS -> Forall achunk_wf l ->
  8 * (nprim c l * size_of_class c) <= 29 * bsum l + 232 * Z.of_nat (length l).
Proof.
  intros c l NE HF. induction l as [|ch l IH]; [rewrite nprim_nil; unfold bsum; cbn [fold_right length]; lia|].
  apply Forall_cons_iff in HF as [Hch HF]. specialize (IH HF).
  rewrite nprim_cons, bsum_cons. cbn [length].
  destruct ch as [c' n|mb ms n]; destruct Hch as (H1 & H2); cbn [cprim chunk_size] in *.
  - destruct (Z.eqb_spec c' c) as [<-|NE'].
    + destruct H2 as [Hp Ec]. destruct (qm_facts n H1 Hp) as [F1 _]. rewrite <- Ec in F1. nia.
    + nia.
  - nia.
Qed.

Lemma nprim_mem_le_b : forall l, Forall achunk_wf l ->
  8 * (nprim K_BATCH_CLASS l * size_of_class K_BATCH_CLASS) <= 29 * bsum l.
Proof.
  intros l HF. induction l as [|ch l IH]; [rewrite nprim_nil; unfold bsum; cbn [fold_right]; lia|].
  apply Forall_cons_iff in HF as [Hch HF]. specialize (IH HF).
  rewrite nprim_cons, bsum_cons.
  destruct ch as [c' n|mb ms n]; destruct Hch as (H1 & H2); cbn [cprim chunk_size] in *.
  - destruct (Z.eqb_spec c' K_BATCH_CLASS) as [E|NE'].
    + destruct H2 as [Hp Ec]. destruct (qm_facts n H1 Hp) as [_ F2]. rewrite <- Ec in F2.
      specialize (F2 E). rewrite E in F2. nia.
    + nia.
  - nia.
Qed.

(** one batch's class memory (its chunks of class c, and itself in the batch class) is at most 29 / 8 of its bytes *)
Lemma batch_mem_le : forall c b, bshape b -> Forall achunk_wf (b_chunks b) ->
  8 * ((nprim c (b_chunks b) + (if c =? K_BATCH_CLASS then 1 else 0)) * size_of_class c) <= 29 * b_size b.
Proof.
  intros c b (S1 & S2 & S3) HF. rewrite S1.
  destruct (Z.eqb_spec c K_BATCH_CLASS) as [->|NE].
  - pose proof (nprim_mem_le_b _ HF). pose proof batch_class_facts as (Bsz & _). rewrite Bsz in *.
    unfold Q_BATCH_BYTES. lia.
  - pose proof (nprim_mem_le c _ NE HF). unfold Q_BATCH, Q_BATCH_BYTES in *. nia.
Qed.

(** the queues' class memory, per class, is at most 29 / 8 of their bytes *)
Lemma qmem_le : forall c bs, Forall bshape bs -> Forall achunk_wf (flat_map b_chunks bs) ->
  8 * ((nprim c (flat_map b_chunks bs) + (if c =? K_BATCH_CLASS then Z.of_nat (length bs) else 0)) * size_of_class c)
    <= 29 * batches_bytes bs.
Proof.
  intros c bs. induction bs as [|b bs IH]; intros HS HF.
  - cbn [flat_map length batches_bytes fold_right]. rewrite nprim_nil. destruct (c =? K_BATCH_CLASS); lia.
  - apply Forall_cons_iff in HS as [Hb HS]. cbn [flat_map] in HF |- *. apply Forall_app in HF as [Hb' HF].
    specialize (IH HS HF). pose proof (batch_mem_le c b Hb Hb') as B.
    rewrite nprim_app, bb_cons. cbn [length]. revert B IH. destruct (c =? K_BATCH_CLASS); intros B IH; nia.
Qed.

(** the secondaries queued: each is past 64512 bytes, so their number is at most the queues' bytes / 64513 *)
Lemma nsecs_le_bsum : forall l, Forall achunk_wf l -> 64513 * nsecs l <= bsum l.
Proof.
  intros l HF. induction l as [|ch l IH]; [unfold nsecs, bsum; cbn; lia|].
  apply Forall_cons_iff in HF as [Hch HF]. specialize (IH HF). rewrite nsecs_cons, bsum_cons.
  destruct ch as [c n|mb ms n]; destruct Hch as (H1 & H2); cbn [csec chunk_size] in *; lia.
Qed.

Lemma qsec_le : forall bs, Forall bshape bs -> Forall achunk_wf (flat_map b_chunks bs) ->
  64513 * nsecs (flat_map b_chunks bs) <= batches_bytes bs.
Proof.
  induction bs as [|b bs IH]; intros HS HF; [unfold nsecs; cbn; lia|].
  apply Forall_cons_iff in HS as [(S1 & _) HS]. cbn [flat_map] in HF |- *. apply Forall_app in HF as [Hb HF].
  specialize (IH HS HF). pose proof (nsecs_le_bsum _ Hb). rewrite nsecs_app, bb_cons, S1. unfold Q_BATCH_BYTES. lia.
Qed.

(** the chunks a class holds in a state: the live ones, and the quarantine's (with its batches in the batch class) *)
Lemma held_split : forall st c,
  held st [] 0 c = nprim c (map snd (map_to_list (a_live st)))
                   + (nprim c (flat_map b_chunks (a_qloc st ++ a_qglob st)) + (if c =? K_BATCH_CLASS then nbat st else 0)).
Proof. intros. unfold held, achunks. rewrite app_nil_r, nprim_app. destruct (c =? K_BATCH_CLASS); lia. Qed.

(** with qinv's bounds: the quarantine's class memory per class, and its secondaries *)
Lemma qmem_state : forall st c, qinv st -> qshape st -> Forall achunk_wf (flat_map b_chunks (a_qloc st ++ a_qglob st)) ->
  8 * ((nprim c (flat_map b_chunks (a_qloc st ++ a_qglob st)) + (if c =? K_BATCH_CLASS then nbat st else 0))
       * size_of_class c) <= 29 * (Q_CACHE + Q_MAX)
  /\ 64513 * nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= Q_CACHE + Q_MAX.
Proof.
  intros st c (Q1 & Q2 & _ & Q4 & Q5) HS HF.
  assert (BB : batches_bytes (a_qloc st ++ a_qglob st) <= Q_CACHE + Q_MAX) by (rewrite bb_app; lia).
  pose proof (qmem_le c _ HS HF) as M. pose proof (qsec_le _ HS HF) as N. unfold nbat. split; lia.
Qed.

