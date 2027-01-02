(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2Q.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2Q.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2Q
   = the r2 port of         D17b/AsanW/ARecW2Q.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(*            (W2, Quarantine::Recycle;          ): the model side of W2's composition.
   - recycle_eq: recycle is do_recycle over recycle_split when neither check refuses (mmap-port's Spec/AsanQTot
     recycle_eq, env-k, copied; env-n14 does not have AsanQTot).
   - deq_q_le: what dequeue leaves is at most min_size (the model's UCheck 0 never fires on qnum's accounting).
   - rec_lists / recycle_split_q: Recycle's split over (batch, slot record) pairs: the batches that stay ([rest]) and
     those recycled ([ex ++ tk]), their bytes, and the slots / chunks / entries of the merged list as permutations of
     the global cache's. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep ARepQ ARepQP ARecycleS ARecW2S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma map_fst_combineQ : forall {A B} (l1 : list A) (l2 : list B), length l1 = length l2 -> map fst (combine l1 l2) = l1.
Proof. intros A B l1. induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.
Lemma map_snd_combineQ : forall {A B} (l1 : list A) (l2 : list B), length l1 = length l2 -> map snd (combine l1 l2) = l2.
Proof. intros A B l1. induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.

(** recycle, when neither of its checks refuses, is do_recycle over the split (mmap-port's AsanQTot.recycle_eq) *)
Lemma recycle_eq : forall R st min_size (k : astate -> AM R),
  Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <= a_qglob_bytes st ->
  snd (fst (AsanCtrlSt.recycle_split st min_size)) <= min_size ->
  recycle st min_size k
  = do_recycle (set_qglob (fst (fst (AsanCtrlSt.recycle_split st min_size)))
                          (snd (fst (AsanCtrlSt.recycle_split st min_size))) st)
               (snd (AsanCtrlSt.recycle_split st min_size)) k.
Proof.
  intros R st min_size k HO. unfold recycle, AsanCtrlSt.recycle_split. cbv zeta.
  destruct (Z.ltb_spec (a_qglob_bytes st) (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)))) as [LT|_]; [lia|].
  destruct (if _ && _ then _ else _) as [[gl ex] exb].
  destruct (dequeue_while gl (a_qglob_bytes st - exb) min_size) as [[taken rest] b2].
  cbn [fst snd]. intros HB. destruct (Z.ltb_spec min_size b2); [lia| reflexivity].
Qed.

(** dequeue stops at or below min_size, or with nothing left (bytes = the list's) *)
Lemma deq_q_le : forall l bytes min t r b2, deq_q l bytes min = (t, r, b2) ->
  bytes = batches_bytes (map fst l) -> 0 <= min -> b2 <= min.
Proof.
  induction l as [|p l IH]; intros bytes min t r b2 E HB HM; cbn [deq_q] in E.
  - injection E as <- <- <-. cbn in HB. lia.
  - destruct (Z.ltb_spec min bytes) as [LT|GE].
    + destruct (deq_q l (bytes - b_size (fst p)) min) as [[t1 r1] b1] eqn:E1. injection E as <- <- <-.
      eapply IH; [exact E1| |exact HM]. rewrite HB. cbn [map]. rewrite ARepQP.batches_bytes_cons. lia.
    + injection E as <- <- <-. lia.
Qed.

(** Recycle's split over pairs: the merged list [gl] is what is taken ([tk]) then what stays ([rest]); the bytes; the
    slots / chunks / entries of the merged and extracted batches are the global cache's *)
Lemma rec_lists : forall (D : bool) (bs : list abatch) (qs : list qbatchc) gl ex exb tk rest b2,
  length bs = length qs -> Forall qok (combine bs qs) ->
  (gl, ex, exb) = (if D then match combine bs qs with [] => ([], [], 0) | c :: r => merge_bq c r end
                   else (combine bs qs, [], 0)) ->
  deq_q gl (batches_bytes (map fst gl)) Q_MIN = (tk, rest, b2) ->
     gl = tk ++ rest /\ b2 = batches_bytes (map fst rest) /\ b2 <= Q_MIN
  /\ batches_bytes (map fst gl) + exb = batches_bytes bs /\ exb = batches_bytes (map fst ex)
  /\ Permutation (qslots (gl ++ ex)) (qslots (combine bs qs))
  /\ Permutation (qchunks (gl ++ ex)) (qchunks (combine bs qs))
  /\ Permutation (qents (gl ++ ex)) (qents (combine bs qs))
  /\ Forall qok (gl ++ ex).
Proof.
  intros D bs qs gl ex exb tk rest b2 LEN OK MDL DQ.
  assert (MV : batches_bytes (map fst gl) + exb = batches_bytes (map fst (combine bs qs))
               /\ exb = batches_bytes (map fst ex)
               /\ Permutation (qslots (gl ++ ex)) (qslots (combine bs qs))
               /\ Permutation (qchunks (gl ++ ex)) (qchunks (combine bs qs))
               /\ Permutation (qents (gl ++ ex)) (qents (combine bs qs)) /\ Forall qok (gl ++ ex)).
  { destruct D.
    - revert MDL OK. destruct (combine bs qs) as [|c r]; intros MDL OKc.
      + injection MDL as -> -> ->. cbn. split; [lia|]. split; [reflexivity|].
        split; [apply Permutation_refl|]. split; [apply Permutation_refl|]. split; [apply Permutation_refl| constructor].
      + apply Forall_cons_iff in OKc. destruct OKc as (OKc & OKr).
        pose proof (merge_bq_inv r c OKc OKr) as MB. rewrite <- MDL in MB.
        destruct MB as (E1 & E2 & E3 & E4 & E5 & E6). cbn [map]. rewrite ARepQP.batches_bytes_cons.
        split; [lia|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5| exact E6].
    - injection MDL as -> -> ->. rewrite app_nil_r. split; [lia|]. split; [reflexivity|].
      split; [apply Permutation_refl|]. split; [apply Permutation_refl|]. split; [apply Permutation_refl| exact OK]. }
  rewrite map_fst_combineQ in MV by exact LEN.
  destruct MV as (M1 & M2 & M3 & M4 & M5 & M6).
  pose proof (deq_q_split gl (batches_bytes (map fst gl)) Q_MIN) as SPL. rewrite DQ in SPL. destruct SPL as (SPL & EB2).
  pose proof (deq_q_le _ _ _ _ _ _ DQ eq_refl ltac:(unfold Q_MIN; lia)) as LE.
  assert (EBR : b2 = batches_bytes (map fst rest)).
  { rewrite EB2. rewrite <- SPL, map_app, ARepQP.batches_bytes_app. lia. }
  split; [symmetry; exact SPL|]. split; [exact EBR|]. split; [exact LE|].
  split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|]. split; [exact M5| exact M6].
Qed.

(** the model's split is the pairs' split *)
Lemma recycle_split_q : forall st (qs : list qbatchc) (D : bool) gl ex exb tk rest b2,
  length (a_qglob st) = length qs -> Forall qok (combine (a_qglob st) qs) ->
  a_qglob_bytes st = batches_bytes (a_qglob st) ->
  D = (Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) <? batches_bytes (a_qglob st))
      && (batches_bytes (a_qglob st) * 100 <? Q_BATCH_BYTES * Z.of_nat (length (a_qglob st)) * 200) ->
  (gl, ex, exb) = (if D then match combine (a_qglob st) qs with [] => ([], [], 0) | c :: r => merge_bq c r end
                   else (combine (a_qglob st) qs, [], 0)) ->
  deq_q gl (batches_bytes (map fst gl)) Q_MIN = (tk, rest, b2) ->
  AsanCtrlSt.recycle_split st Q_MIN = (map fst rest, b2, map fst (ex ++ tk)).
Proof.
  intros st qs D gl ex exb tk rest b2 LEN OK HB ED MDL DQ.
  pose proof (rec_lists D _ _ _ _ _ _ _ _ LEN OK MDL DQ) as (EG & _ & _ & EB & _).
  unfold AsanCtrlSt.recycle_split. cbv zeta. rewrite HB, <- ED.
  assert (EM : (if D then match a_qglob st with [] => ([], [], 0) | b :: rest0 => merge_batches b rest0 end
                else (a_qglob st, [], 0)) = (map fst gl, map fst ex, exb)).
  { destruct D.
    - revert MDL LEN OK. generalize (a_qglob st) as bs0. intros bs0 MDL LEN OK.
      destruct bs0 as [|b bs0]; destruct qs as [|q qs0]; cbn [length] in LEN; try discriminate.
      + cbn [combine] in MDL. injection MDL as -> -> ->. reflexivity.
      + cbn [combine] in MDL. pose proof (merge_bq_fst (combine bs0 qs0) (b, q)) as MF. rewrite <- MDL in MF.
        rewrite map_fst_combineQ in MF by lia. exact MF.
    - injection MDL as -> -> ->. cbn [map]. rewrite map_fst_combineQ by exact LEN. reflexivity. }
  rewrite EM. replace (batches_bytes (a_qglob st) - exb) with (batches_bytes (map fst gl)) by lia.
  pose proof (deq_q_fst gl (batches_bytes (map fst gl)) Q_MIN) as DF. rewrite DQ in DF.
  cbv beta iota zeta in DF. rewrite DF. rewrite map_app. reflexivity.
Qed.

(** every batch at least sizeof(QuarantineBatch): the cache's bytes cover its overhead (the model's UCheck 159) *)
Lemma bb_ge_len : forall bs, Forall (fun b => Q_BATCH_BYTES <= b_size b) bs ->
  Q_BATCH_BYTES * Z.of_nat (length bs) <= batches_bytes bs.
Proof.
  induction bs as [|b bs IH]; intros F; [cbn; lia|].
  apply Forall_cons_iff in F. destruct F as (F1 & F2). specialize (IH F2).
  cbn [length]. rewrite ARepQP.batches_bytes_cons, Nat2Z.inj_succ. lia.
Qed.

(** the batch facts a cache's cells carry, with qnum's size bound *)
Lemma abatches_qok : forall L m bs qs nx, abatches_to L m bs qs nx -> Forall (fun b => Q_BATCH_BYTES <= b_size b) bs ->
  Forall qok (combine bs qs).
Proof.
  intros L m bs. induction bs as [|b bs IH]; intros [|q qs] nx AB FS; cbn [abatches_to combine] in AB |- *;
    try contradiction; [constructor|].
  destruct AB as ((_ & _ & _ & E1 & E2 & E3) & AB). apply Forall_cons_iff in FS. destruct FS as (F1 & FS).
  constructor; [| eapply IH; eassumption].
  unfold qok. cbn [fst snd]. split; [exact E2|]. split; [exact F1|]. split; [exact E3| exact E1].
Qed.

End CANSEC1.
