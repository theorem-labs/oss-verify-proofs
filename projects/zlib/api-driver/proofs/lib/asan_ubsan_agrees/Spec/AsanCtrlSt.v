(* mmap-port (Q), the reuse code: the SUCCESS-PATH
   state of each recycle-side model function of Spec/AsanCtrl (after (M1) / (M2)). On every path that does not end in
   aundef_, the function hands its continuation exactly this state; the machine contracts of AsanW/ARecycleS pin their
   continuations' st' to it (fit point (iii) of note q-shape       ). Definitions and their branch equations only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ensure_free_array's state when it answers ok *)
Definition ensure_st (st : astate) (c num_freed : Z) : astate :=
  let r := get_cls st c in
  if num_freed * 4 <=? c_mapped_free_array r then st
  else put_cls c (cls_set_mapped_free_array (rup (num_freed * 4) K_FREEARR_MAP) r) st.

(** cache_dealloc: the count goes up by one; on a full cache, half of it goes to the free array first *)
Definition cache_dealloc_st (st : astate) (c : Z) : astate :=
  let st1 := init_cache st in
  let r := get_cls st1 c in
  let mc := max_count st1 c in
  if c_count r =? mc then
    let cnt := mc / 2 in
    let st2 := ensure_st st1 c (c_num_freed r + cnt) in
    let r2 := get_cls st2 c in
    put_cls c (cls_set_count (c_count r2 - cnt + 1) (cls_set_num_freed (c_num_freed r2 + cnt) r2)) st2
  else put_cls c (cls_set_count (c_count r + 1) r) st1.

Definition large_dealloc_st (st : astate) : astate := set_nsec (a_nsec st - 1) st.

Definition recycle_chunk_st (st : astate) (ch : achunk) : astate :=
  match ch with
  | CPrim c _ => cache_dealloc_st st c
  | CSec _ _ _ => large_dealloc_st st
  end.

Fixpoint recycle_chunks_st (st : astate) (l : list achunk) {struct l} : astate :=
  match l with
  | [] => st
  | ch :: l' => recycle_chunks_st (recycle_chunk_st st ch) l'
  end.

(** do_recycle: each batch's chunks in array order (rev (b_chunks b)), then the batch itself into the batch class *)
Fixpoint do_recycle_st (st : astate) (bs : list abatch) {struct bs} : astate :=
  match bs with
  | [] => st
  | b :: bs' => do_recycle_st (cache_dealloc_st (recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS) bs'
  end.

(** recycle's split of the global cache: the batches that stay, their bytes, and the batches recycled (the extracted
    empty ones, then the taken ones), as recycle computes them *)
Definition recycle_split (st : astate) (min_size : Z) : list abatch * Z * list abatch :=
  let cache_size := a_qglob_bytes st in
  let overhead := Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) in
  let '(gl, extracted, exb) :=
    (if (overhead <? cache_size) && (cache_size * 100 <? overhead * 200)
     then match a_qglob st with
          | [] => ([], [], 0)
          | b :: rest => merge_batches b rest
          end
     else (a_qglob st, [], 0)) in
  let '(taken, rest, bytes2) := dequeue_while gl (cache_size - exb) min_size in
  (rest, bytes2, extracted ++ taken).

Definition recycle_st (st : astate) (min_size : Z) : astate :=
  let '(rest, bytes2, bs) := recycle_split st min_size in
  do_recycle_st (set_qglob rest bytes2 st) bs.

(** drain's transfer, and drain (M2): recycle at Q_MIN past Q_MAX *)
Definition drain_xfer (st : astate) : astate :=
  set_qglob (a_qglob st ++ a_qloc st) (a_qglob_bytes st + a_qloc_bytes st) (set_qloc [] 0 st).

Definition drain_st (st : astate) : astate :=
  let st1 := drain_xfer st in
  if Q_MAX <? a_qglob_bytes st1 then recycle_st st1 Q_MIN else st1.

(** the batches a recycle frees (their keys come from the representation: ARepQ.qprim_ids over the batch slots) *)
Definition recycled_batches (st : astate) (min_size : Z) : list abatch := snd (recycle_split st min_size).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** branch equations                                                                                                  *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma ensure_st_have : forall st c nf, nf * 4 <= c_mapped_free_array (get_cls st c) -> ensure_st st c nf = st.
Proof. intros st c nf H. unfold ensure_st. destruct (Z.leb_spec (nf * 4) (c_mapped_free_array (get_cls st c))); [reflexivity| lia]. Qed.

Lemma ensure_st_grow : forall st c nf, c_mapped_free_array (get_cls st c) < nf * 4 ->
  ensure_st st c nf = put_cls c (cls_set_mapped_free_array (rup (nf * 4) K_FREEARR_MAP) (get_cls st c)) st.
Proof. intros st c nf H. unfold ensure_st. destruct (Z.leb_spec (nf * 4) (c_mapped_free_array (get_cls st c))); [lia| reflexivity]. Qed.

Lemma cache_dealloc_st_room : forall st c,
  c_count (get_cls (init_cache st) c) <> max_count (init_cache st) c ->
  cache_dealloc_st st c
  = put_cls c (cls_set_count (c_count (get_cls (init_cache st) c) + 1) (get_cls (init_cache st) c)) (init_cache st).
Proof. intros st c H. unfold cache_dealloc_st. cbv zeta. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma cache_dealloc_st_full : forall st c,
  c_count (get_cls (init_cache st) c) = max_count (init_cache st) c ->
  let st1 := init_cache st in let r := get_cls st1 c in let cnt := max_count st1 c / 2 in
  let st2 := ensure_st st1 c (c_num_freed r + cnt) in let r2 := get_cls st2 c in
  cache_dealloc_st st c = put_cls c (cls_set_count (c_count r2 - cnt + 1) (cls_set_num_freed (c_num_freed r2 + cnt) r2)) st2.
Proof. intros st c H. unfold cache_dealloc_st. cbv zeta. apply Z.eqb_eq in H. rewrite H. reflexivity. Qed.

Lemma do_recycle_st_nil : forall st, do_recycle_st st [] = st.
Proof. reflexivity. Qed.

Lemma do_recycle_st_cons : forall st b bs,
  do_recycle_st st (b :: bs) = do_recycle_st (cache_dealloc_st (recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS) bs.
Proof. reflexivity. Qed.

Lemma do_recycle_st_app : forall bs1 bs2 st, do_recycle_st st (bs1 ++ bs2) = do_recycle_st (do_recycle_st st bs1) bs2.
Proof. induction bs1 as [|b bs1 IH]; intros; [reflexivity| apply IH]. Qed.

Lemma recycle_chunks_st_app : forall l1 l2 st, recycle_chunks_st st (l1 ++ l2) = recycle_chunks_st (recycle_chunks_st st l1) l2.
Proof. induction l1 as [|ch l1 IH]; intros; [reflexivity| apply IH]. Qed.

Lemma recycle_st_eq : forall st min_size,
  recycle_st st min_size
  = do_recycle_st (set_qglob (fst (fst (recycle_split st min_size))) (snd (fst (recycle_split st min_size))) st)
                  (snd (recycle_split st min_size)).
Proof. intros. unfold recycle_st. destruct (recycle_split st min_size) as [[rest b2] bs]. reflexivity. Qed.

Lemma drain_st_rec : forall st, Q_MAX < a_qglob_bytes st + a_qloc_bytes st -> drain_st st = recycle_st (drain_xfer st) Q_MIN.
Proof.
  intros st H. unfold drain_st. cbv zeta. unfold drain_xfer at 1. cbn [a_qglob_bytes set_qglob].
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes st + a_qloc_bytes st)); [reflexivity| lia].
Qed.

Lemma drain_st_norec : forall st, a_qglob_bytes st + a_qloc_bytes st <= Q_MAX -> drain_st st = drain_xfer st.
Proof.
  intros st H. unfold drain_st. cbv zeta. unfold drain_xfer at 1. cbn [a_qglob_bytes set_qglob].
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes st + a_qloc_bytes st)); [lia| reflexivity].
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** what the recycle side keeps: the queues, the live map and the id counter (only a_cls, a_cinit, a_nsec move)       *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** the fields recycling never touches *)
Definition rkeep (st st' : astate) : Prop :=
     a_space_beg st' = a_space_beg st /\ a_ptr_array st' = a_ptr_array st /\ a_nres st' = a_nres st
  /\ a_live st' = a_live st /\ a_next st' = a_next st
  /\ a_qloc st' = a_qloc st /\ a_qloc_bytes st' = a_qloc_bytes st
  /\ a_qglob st' = a_qglob st /\ a_qglob_bytes st' = a_qglob_bytes st.

Lemma rkeep_refl : forall st, rkeep st st.
Proof. intros. repeat split; reflexivity. Qed.

Lemma rkeep_trans : forall a b c, rkeep a b -> rkeep b c -> rkeep a c.
Proof. unfold rkeep. intros a b c H1 H2. intuition congruence. Qed.

Lemma rkeep_put : forall st c r, rkeep st (put_cls c r st).
Proof. intros. repeat split; reflexivity. Qed.

Lemma rkeep_init_cache : forall st, rkeep st (init_cache st).
Proof. intros. unfold init_cache. destruct (a_cinit st); repeat split; reflexivity. Qed.

Lemma rkeep_ensure : forall st c nf, rkeep st (ensure_st st c nf).
Proof. intros. unfold ensure_st. destruct (_ <=? _); [apply rkeep_refl| apply rkeep_put]. Qed.

Lemma rkeep_cache_dealloc : forall st c, rkeep st (cache_dealloc_st st c).
Proof.
  intros st c. unfold cache_dealloc_st. cbv zeta. destruct (_ =? _).
  - eapply rkeep_trans; [apply rkeep_init_cache|]. eapply rkeep_trans; [apply rkeep_ensure| apply rkeep_put].
  - eapply rkeep_trans; [apply rkeep_init_cache| apply rkeep_put].
Qed.

Lemma rkeep_recycle_chunk : forall st ch, rkeep st (recycle_chunk_st st ch).
Proof. intros st [c n|mb ms n]; [apply rkeep_cache_dealloc| repeat split; reflexivity]. Qed.

Lemma rkeep_recycle_chunks : forall l st, rkeep st (recycle_chunks_st st l).
Proof.
  induction l as [|ch l IH]; intros st; [apply rkeep_refl|].
  cbn [recycle_chunks_st]. eapply rkeep_trans; [apply rkeep_recycle_chunk| apply IH].
Qed.

Lemma rkeep_do_recycle : forall bs st, rkeep st (do_recycle_st st bs).
Proof.
  induction bs as [|b bs IH]; intros st; [apply rkeep_refl|].
  rewrite do_recycle_st_cons. eapply rkeep_trans; [|apply IH].
  eapply rkeep_trans; [apply rkeep_recycle_chunks| apply rkeep_cache_dealloc].
Qed.

(** after a recycle the global cache is the split's rest, the local one untouched *)
Lemma recycle_st_queues : forall st min_size,
  let '(rest, bytes2, _) := recycle_split st min_size in
  a_qglob (recycle_st st min_size) = rest /\ a_qglob_bytes (recycle_st st min_size) = bytes2
  /\ a_qloc (recycle_st st min_size) = a_qloc st /\ a_qloc_bytes (recycle_st st min_size) = a_qloc_bytes st
  /\ a_live (recycle_st st min_size) = a_live st /\ a_next (recycle_st st min_size) = a_next st.
Proof.
  intros st min_size. unfold recycle_st. destruct (recycle_split st min_size) as [[rest b2] bs].
  pose proof (rkeep_do_recycle bs (set_qglob rest b2 st)) as (_ & _ & _ & K4 & K5 & K6 & K7 & K8 & K9).
  rewrite K4, K5, K6, K7, K8, K9. repeat split; reflexivity.
Qed.
