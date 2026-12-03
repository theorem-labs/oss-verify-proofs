(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2G.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2G.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2G
   = the r2 port of         D17b/AsanW/ARecW2G.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(*            (W2, Quarantine::Recycle;          ): the quarantine-side facts W2's composition hands W4: the batch
   slots (busy BBatch entries of the batch class, so inside its region: qbok), rbatches_ok and the entries' NoDup for
   the recycled batches, the secondary chunks as a permutation at qplus (arng's RSEC, sec_same for ASecFrame). All
   from AQUARr_at's qcoupled and Recycle's split (ARecW2Q.rec_lists). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AQConst ARep ARepQ ARepQP AHeapP ASec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ARepFrame ASecFrame ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2N ARecW2Q.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** a busy entry's slot lies in its class's mapped user area (mmap-port's F_adorec.busy_slot_ok, copied) *)
Lemma busy_slot_okQ : forall L st X b, awf L st X -> In b (x_busy X) ->
  1 <= xb_class b < K_NUM_CLASSES /\ 0 <= xb_slot b
  /\ (xb_slot b + 1) * size_of_class (xb_class b) <= c_mapped_user (get_cls st (xb_class b))
  /\ c_mapped_user (get_cls st (xb_class b)) <= K_FREEARR_OFF.
Proof.
  intros L st X b AWF IN. destruct AWF as (_ & _ & _ & _ & _ & W6 & _ & W8 & _).
  destruct (W8 b IN) as (HC & _).
  destruct (W6 (xb_class b) HC) as (A1 & (A2 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & KR).
  assert (INS : In (xb_slot b) (busy_slots X (xb_class b))).
  { unfold busy_slots. apply in_map. apply filter_In. split; [exact IN| apply Z.eqb_refl]. }
  specialize (KR (xb_slot b) ltac:(apply in_app_iff; right; apply in_app_iff; right; exact INS)).
  pose proof (size_of_class_facts _ HC) as (S1 & _). unfold ndist in KR.
  pose proof (Z.mul_div_le (c_allocated_user (get_cls st (xb_class b))) (size_of_class (xb_class b)) ltac:(lia)) as MD.
  split; [exact HC|]. split; [lia|]. split; [| exact A2]. nia.
Qed.

Definition bslot_busy (X : aconc) (q : qbatchc) : Prop :=
  exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b = qb_slot q.
Definition bslot_ok (st : astate) (q : qbatchc) : Prop :=
  0 <= qb_slot q /\ (qb_slot q + 1) * 8192 <= c_mapped_user (get_cls st K_BATCH_CLASS)
  /\ c_mapped_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF.

(** the batch slots: busy BBatch entries of the batch class, so inside the class's mapped user area *)
Lemma batch_slots_ok : forall L st X (qs : list qbatchc), awf L st X ->
  Forall (bslot_busy X) qs -> Forall (bslot_ok st) qs.
Proof.
  intros L st X qs AWF F. assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
  eapply Forall_impl; [| exact F]. intros q (b & INB & BS & BC & BSL).
  pose proof (busy_slot_okQ _ _ _ _ AWF INB) as (_ & B1 & B2 & B3). rewrite BC, BSL, S24 in *.
  split; [exact B1| split; [exact B2| exact B3]].
Qed.

Lemma batch_bounds : forall L st q, alayout_ok L -> bslot_ok st q ->
     al_res L <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104
  /\ AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= ATOP
  /\ aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q)
  /\ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_mapped_user (get_cls st K_BATCH_CLASS).
Proof.
  intros L st q ALO (Q0 & Q1 & Q2). assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_space L ALO) as RSP.
  unfold abatch_addr, aslot_addr. rewrite S24. unfold aregion, K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA, K_BATCH_CLASS,
    K_FREEARR_OFF, AIMG_HI in *.
  change (2^32) with 4294967296 in *. change (2^37) with 137438953472 in *. lia.
Qed.

(** the batches of the cache, as qbok pairs *)
Lemma qbok_of : forall L RNG st (bs : list abatch) (qs : list qbatchc), alayout_ok L -> arng L RNG st ->
  Forall (bslot_ok st) qs -> Forall (qbok L RNG) (combine bs qs).
Proof.
  intros L RNG st bs qs ALO ARNG F. rewrite Forall_forall in F |- *. intros [b q] IN.
  pose proof (in_combine_r _ _ _ _ IN) as INq.
  destruct (batch_bounds L st q ALO (F q INq)) as (_ & _ & B3 & B4 & B5 & B6).
  pose proof ARNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A7 & _).
  pose proof (A7 K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS, K_NUM_CLASSES; lia)) as A724. cbv zeta in A724.
  destruct A724 as (AR24 & _).
  unfold qbok, qa. cbn [snd]. unfold Q_BATCH_BYTES. split; [exact B3|]. split; [exact B4|].
  eapply rng_sub; [exact AR24| lia| lia].
Qed.

Lemma qslots_combine : forall (bs : list abatch) (qs : list qbatchc), length bs = length qs ->
  qslots (combine bs qs) = map qb_slot qs.
Proof. intros bs qs LEN. unfold qslots. rewrite <- (map_snd_combineQ bs qs LEN) at 2. rewrite map_map. reflexivity. Qed.

Lemma combine_fst_snd : forall {A B} (l : list (A * B)), combine (map fst l) (map snd l) = l.
Proof. intros A B l. induction l as [|[a b] l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma qentries_pairs : forall l, qentries (map fst l) (map snd l) = qents l.
Proof. intros l. rewrite qentries_qents by (rewrite !length_map; reflexivity). rewrite combine_fst_snd. reflexivity. Qed.

Lemma qprim_ids_app : forall l1 l2, qprim_ids (l1 ++ l2) = qprim_ids l1 ++ qprim_ids l2.
Proof. intros. unfold qprim_ids. apply flat_map_app. Qed.

(** the recycled batches [D] (of a split D ++ Rr of the cache) meet rbatches_ok *)
Lemma rbatches_ok_of : forall X (D Rr : list (abatch * qbatchc)) (bs : list abatch) (qs : list qbatchc) es0,
  length bs = length qs ->
  Permutation (qslots (D ++ Rr)) (qslots (combine bs qs)) -> Permutation (qents (D ++ Rr)) (qents (combine bs qs)) ->
  Forall (qentry_ok X) (es0 ++ qentries bs qs) -> List.NoDup (map qb_slot qs) -> Forall (fun q => 0 <= qb_slot q) qs ->
  Forall (bslot_busy X) qs ->
  rbatches_ok X (map fst D) (map snd D).
Proof.
  intros X D Rr bs qs es0 LEN PS PE QOK NDS POS BUSY. rewrite qslots_combine in PS by exact LEN.
  assert (SIN : forall p, In p D -> exists q, In q qs /\ qb_slot q = qb_slot (snd p)).
  { intros p IN. assert (I1 : In (qb_slot (snd p)) (map qb_slot qs)).
    { eapply Permutation_in; [exact PS|]. rewrite qslots_app. apply in_or_app. left. unfold qslots.
      apply in_map_iff. exists p. split; [reflexivity| exact IN]. }
    apply in_map_iff in I1. destruct I1 as (q & E & INq). exists q. split; [exact INq| exact E]. }
  unfold rbatches_ok. rewrite qentries_pairs. split; [| split; [| split]].
  - rewrite Forall_forall in QOK |- *. intros e IN. apply QOK. apply in_or_app. right.
    rewrite qentries_qents by exact LEN. eapply Permutation_in; [exact PE|]. rewrite qents_app. apply in_or_app. left. exact IN.
  - rewrite map_map. change (List.NoDup (qslots D)).
    assert (ND2 : List.NoDup (qslots (D ++ Rr))) by (eapply Permutation_NoDup; [apply Permutation_sym; exact PS| exact NDS]).
    rewrite qslots_app in ND2. exact (NoDup_app_remove_r _ _ ND2).
  - apply Forall_map. rewrite Forall_forall in POS |- *. intros p IN. destruct (SIN p IN) as (q & INq & E).
    rewrite <- E. exact (POS q INq).
  - apply Forall_map. rewrite Forall_forall in BUSY |- *. intros p IN. destruct (SIN p IN) as (q & INq & E).
    destruct (BUSY q INq) as (b & B1 & B2 & B3 & B4). exists b. split; [exact B1|]. split; [exact B2|].
    split; [exact B3|]. rewrite B4. exact E.
Qed.

(** the recycled batches' primary entries are distinct *)
Lemma nodup_prim_of : forall (D Rr : list (abatch * qbatchc)) (bs : list abatch) (qs : list qbatchc) es0 pend,
  length bs = length qs -> Permutation (qents (D ++ Rr)) (qents (combine bs qs)) ->
  List.NoDup (qprim_ids (es0 ++ qentries bs qs) ++ pend) ->
  List.NoDup (qprim_ids (qentries (map fst D) (map snd D))).
Proof.
  intros D Rr bs qs es0 pend LEN PE ND. rewrite qentries_pairs.
  apply NoDup_app_remove_r in ND. rewrite qprim_ids_app in ND. apply NoDup_app_remove_l in ND.
  rewrite qentries_qents in ND by exact LEN.
  assert (ND2 : List.NoDup (qprim_ids (qents (D ++ Rr)))).
  { eapply Permutation_NoDup; [| exact ND]. unfold qprim_ids. apply Permutation_flat_map. apply Permutation_sym. exact PE. }
  rewrite qents_app, qprim_ids_app in ND2. exact (NoDup_app_remove_r _ _ ND2).
Qed.

Lemma qchunks_fst : forall l, qchunks l = flat_map b_chunks (map fst l).
Proof. intros l. unfold qchunks. induction l as [|p l IH]; cbn [flat_map map]; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma filter_permQ : forall {A} (f : A -> bool) (l l' : list A), Permutation l l' -> Permutation (List.filter f l) (List.filter f l').
Proof.
  intros A f l l' P. induction P as [|x l l' P IH|x y l|l l' l'' P1 IH1 P2 IH2]; cbn [List.filter].
  - constructor.
  - destruct (f x); [constructor; exact IH| exact IH].
  - destruct (f x), (f y); try constructor; try apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.

(** the secondary chunks after the split: the staying batches back in the cache, the recycled ones in qplus *)
Lemma sec_chunks_perm : forall st (D Rr : list (abatch * qbatchc)) b2 (qs : list qbatchc),
  length (a_qglob st) = length qs -> Permutation (qchunks (D ++ Rr)) (qchunks (combine (a_qglob st) qs)) ->
  Permutation (sec_chunks_of (qplus (set_qglob (map fst Rr) b2 st) (map fst D))) (sec_chunks_of st).
Proof.
  intros st D Rr b2 qs LEN PC. rewrite !qchunks_fst in PC. rewrite map_fst_combineQ in PC by exact LEN.
  unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob].
  apply filter_permQ. apply Permutation_app_head. rewrite !flat_map_app. apply Permutation_app_head.
  eapply Permutation_trans; [| exact PC]. rewrite map_app, flat_map_app. apply Permutation_app_comm.
Qed.

(** arng at qplus after the split: RSEC is a Forall over the secondary chunks, the rest reads no quarantine list *)
Lemma arng_qplus : forall L RNG st (D Rr : list (abatch * qbatchc)) b2 (qs : list qbatchc),
  length (a_qglob st) = length qs -> Permutation (qchunks (D ++ Rr)) (qchunks (combine (a_qglob st) qs)) ->
  arng L RNG st -> arng L RNG (qplus (set_qglob (map fst Rr) b2 st) (map fst D)).
Proof.
  intros L RNG st D Rr b2 qs LEN PC (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A6a (conj A6b (conj A6c (conj A7 (conj A8
    (conj _ A10)))))))))))).
  eapply RSEC_perm; [apply Permutation_sym; exact (sec_chunks_perm st D Rr b2 qs LEN PC)| exact A9].
Qed.

(** ASecFrame's state condition at qplus after the split *)
Lemma sec_same_qplus : forall st (D Rr : list (abatch * qbatchc)) b2 (qs : list qbatchc),
  length (a_qglob st) = length qs -> Permutation (qchunks (D ++ Rr)) (qchunks (combine (a_qglob st) qs)) ->
  sec_same st (qplus (set_qglob (map fst Rr) b2 st) (map fst D)).
Proof.
  intros st D Rr b2 qs LEN PC. unfold sec_same. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros p mb ms n; reflexivity|]. exact (sec_chunks_perm st D Rr b2 qs LEN PC).
Qed.

End CANSEC1.
