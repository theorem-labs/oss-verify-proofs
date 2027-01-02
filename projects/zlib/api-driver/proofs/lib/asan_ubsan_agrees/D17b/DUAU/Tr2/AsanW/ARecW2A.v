(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2A.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2A.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2A
   = the r2 port of         D17b/AsanW/ARecW2A.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(*            (W2, Quarantine::Recycle;          ): the quarantine after W2 + W4, the model and list half of
   AQUAR at recycle_st: do_recycle_st keeps the quarantine's lists; qnum at the new state (the staying batches hold
   bytes2 <= Q_MIN); qcoupled at the busy list less the recycled keys (xrec), with the global cache = the batches
   that stay. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AQConst ARep ARepQ ARepQP AHeapP ASec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ARepFrame ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2Q ARecW2G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** ** do_recycle_st keeps the quarantine's lists and bytes *)
Lemma recycle_chunk_st_q : forall st ch,
     a_qloc (AsanCtrlSt.recycle_chunk_st st ch) = a_qloc st
  /\ a_qloc_bytes (AsanCtrlSt.recycle_chunk_st st ch) = a_qloc_bytes st
  /\ a_qglob (AsanCtrlSt.recycle_chunk_st st ch) = a_qglob st
  /\ a_qglob_bytes (AsanCtrlSt.recycle_chunk_st st ch) = a_qglob_bytes st.
Proof.
  intros st ch. destruct ch as [c n | mb ms n]; cbn [AsanCtrlSt.recycle_chunk_st].
  - unfold AsanCtrlSt.cache_dealloc_st, AsanCtrlSt.ensure_st, init_cache, put_cls, set_cls. cbv zeta.
    destruct (a_cinit st) eqn:EC; cbn [negb];
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      (split; [reflexivity| split; [reflexivity| split; reflexivity]]).
  - unfold AsanCtrlSt.large_dealloc_st. split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

Lemma recycle_chunks_st_q : forall l st,
     a_qloc (AsanCtrlSt.recycle_chunks_st st l) = a_qloc st
  /\ a_qloc_bytes (AsanCtrlSt.recycle_chunks_st st l) = a_qloc_bytes st
  /\ a_qglob (AsanCtrlSt.recycle_chunks_st st l) = a_qglob st
  /\ a_qglob_bytes (AsanCtrlSt.recycle_chunks_st st l) = a_qglob_bytes st.
Proof.
  induction l as [|ch l IH]; intros st; [split; [reflexivity| split; [reflexivity| split; reflexivity]]|].
  cbn [AsanCtrlSt.recycle_chunks_st].
  destruct (IH (AsanCtrlSt.recycle_chunk_st st ch)) as (E1 & E2 & E3 & E4).
  destruct (recycle_chunk_st_q st ch) as (F1 & F2 & F3 & F4).
  split; [congruence| split; [congruence| split; congruence]].
Qed.

Lemma do_recycle_st_q : forall bs st,
     a_qloc (AsanCtrlSt.do_recycle_st st bs) = a_qloc st
  /\ a_qloc_bytes (AsanCtrlSt.do_recycle_st st bs) = a_qloc_bytes st
  /\ a_qglob (AsanCtrlSt.do_recycle_st st bs) = a_qglob st
  /\ a_qglob_bytes (AsanCtrlSt.do_recycle_st st bs) = a_qglob_bytes st.
Proof.
  induction bs as [|b bs IH]; intros st; [split; [reflexivity| split; [reflexivity| split; reflexivity]]|].
  cbn [AsanCtrlSt.do_recycle_st].
  set (st1 := AsanCtrlSt.cache_dealloc_st (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS).
  destruct (IH st1) as (E1 & E2 & E3 & E4).
  destruct (recycle_chunks_st_q (rev (b_chunks b)) st) as (F1 & F2 & F3 & F4).
  destruct (recycle_chunk_st_q (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) (CPrim K_BATCH_CLASS 0))
    as (G1 & G2 & G3 & G4).
  cbn [AsanCtrlSt.recycle_chunk_st] in G1, G2, G3, G4. fold st1 in G1, G2, G3, G4.
  split; [congruence| split; [congruence| split; congruence]].
Qed.

(** ** qnum after the recycle: the local cache as before, the global cache the staying batches *)
Lemma qnum_after : forall st st2 (Rr : list abatch) b2,
  qnumR st -> a_qloc st2 = a_qloc st -> a_qloc_bytes st2 = a_qloc_bytes st ->
  a_qglob st2 = Rr -> a_qglob_bytes st2 = b2 -> b2 = batches_bytes Rr -> b2 <= Q_MIN ->
  Forall (fun b => Q_BATCH_BYTES <= b_size b) Rr ->
  qnum st2.
Proof.
  intros st st2 Rr b2 (N1 & N2 & N3 & N4 & N5) E1 E2 E3 E4 EB LE FR.
  unfold qnum. rewrite E1, E2, E3, E4. split; [exact N1|]. split; [exact EB|].
  split; [apply Forall_app in N3; apply Forall_app; split; [exact (proj1 N3)| exact FR]|].
  split; [exact N4| unfold Q_MIN, Q_MAX in *; lia].
Qed.

(** ** list facts *)
Lemma nodup_app_disjQ : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x ND I1 I2; [destruct I1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
  destruct I1 as [<- | I1]; [apply N1; apply in_app_iff; right; exact I2| exact (IH l2 x N2 I1 I2)].
Qed.

Lemma nodup_map_injQ : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND IX IY E; [destruct IX|].
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
  destruct IX as [<-|IX]; destruct IY as [<-|IY]; [reflexivity| | |exact (IH x y N2 IX IY E)].
  - exfalso. apply N1. rewrite E. apply in_map. exact IY.
  - exfalso. apply N1. rewrite <- E. apply in_map. exact IX.
Qed.

(** a busy entry is determined by its class and slot *)
Lemma busy_unique : forall L st X b1 b2, awf L st X -> In b1 (x_busy X) -> In b2 (x_busy X) ->
  xb_class b1 = xb_class b2 -> xb_slot b1 = xb_slot b2 -> b1 = b2.
Proof.
  intros L st X b1 b2 AWF I1 I2 EC ES. pose proof AWF as (_ & _ & _ & _ & _ & W6 & _ & W8 & _).
  destruct (W8 b1 I1) as (HC & _).
  destruct (W6 (xb_class b1) HC) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
  apply NoDup_app_remove_l, NoDup_app_remove_l in ND. unfold busy_slots in ND.
  eapply (nodup_map_injQ xb_slot _ _ _ ND); [| | exact ES].
  - apply filter_In. split; [exact I1| apply Z.eqb_refl].
  - apply filter_In. split; [exact I2| rewrite <- EC; apply Z.eqb_refl].
Qed.

Lemma qprim_ids_inQ : forall es e c n, In e es -> fst e = CPrim c n -> In (c, snd e) (qprim_ids es).
Proof.
  intros es [ch k] c n IN E. cbn in E. subst ch. unfold qprim_ids. apply in_flat_map. exists (CPrim c n, k).
  split; [exact IN| left; reflexivity].
Qed.

Lemma qentry_ok_xrecQ : forall X R X' e, xrec X R X' -> qentry_ok X e ->
  (forall c n, fst e = CPrim c n -> ~ In (c, snd e) R) -> qentry_ok X' e.
Proof.
  intros X R X' [ch k] XR QE NI. destruct ch as [c n | mb ms n]; cbn in QE |- *; [| exact I].
  destruct QE as (b1 & ctx & IN). exists b1, ctx. apply (proj2 (XR _)). split; [exact IN|]. cbn. apply (NI c n eq_refl).
Qed.

(** ** qcoupled after the recycle: the recycled keys (the batches' entries and slots) out of the busy list *)
Lemma qcoupled_rec : forall L st st2 X X2 Qc (D Rr : list (abatch * qbatchc)),
  awf L st X -> qcoupled L st X Qc ->
  length (a_qglob st) = length (q_glob Qc) ->
  Permutation (qslots (D ++ Rr)) (qslots (combine (a_qglob st) (q_glob Qc))) ->
  Permutation (qents (D ++ Rr)) (qents (combine (a_qglob st) (q_glob Qc))) ->
  a_qloc st2 = a_qloc st -> a_qglob st2 = map fst Rr ->
  xrec X (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D)) X2 ->
  qcoupled L st2 X2 (mkQConc (q_loc Qc) (map snd Rr) (q_ia Qc) (q_pend Qc)).
Proof.
  intros L st st2 X X2 Qc D Rr AWF (LQ & LG & QOK & QND & QNDS & QBB & QBQ & QSP) LEN PS PE EQL EQG XR.
  cbv zeta in *.
  set (K0 := qprim_ids (qentries (a_qloc st) (q_loc Qc))) in *. set (P := q_pend Qc) in *.
  set (KD := qprim_ids (qents D)). set (KR := qprim_ids (qents Rr)).
  set (S0 := map qb_slot (q_loc Qc)) in *. set (SD := qslots D). set (SR := qslots Rr).
  (* the keys *)
  assert (PKG : Permutation (qprim_ids (qentries (a_qglob st) (q_glob Qc))) (KD ++ KR)).
  { rewrite qentries_qents by exact LEN. unfold KD, KR. rewrite <- qprim_ids_app, <- qents_app.
    unfold qprim_ids. apply Permutation_flat_map. apply Permutation_sym. exact PE. }
  rewrite qprim_ids_app in QND, QBQ. fold K0 in QND, QBQ.
  assert (NDK : List.NoDup (KD ++ (K0 ++ (KR ++ P)))).
  { eapply Permutation_NoDup; [| exact QND]. rewrite <- app_assoc.
    eapply Permutation_trans; [apply Permutation_app_head; apply Permutation_app_tail; exact PKG|].
    rewrite <- app_assoc. apply Permutation_app_swap_app. }
  assert (ND2K : List.NoDup (K0 ++ (KR ++ P))) by exact (NoDup_app_remove_l _ _ NDK).
  assert (INK : forall x, In x ((K0 ++ qprim_ids (qentries (a_qglob st) (q_glob Qc))) ++ P) <-> In x KD \/ In x (K0 ++ (KR ++ P))).
  { intros x. split; intros IN.
    - apply in_app_iff. eapply Permutation_in; [| exact IN]. rewrite <- app_assoc.
      eapply Permutation_trans; [apply Permutation_app_head; apply Permutation_app_tail; exact PKG|].
      rewrite <- app_assoc. apply Permutation_app_swap_app.
    - apply in_app_iff in IN. eapply Permutation_in; [| exact IN]. apply Permutation_sym. rewrite <- app_assoc.
      eapply Permutation_trans; [apply Permutation_app_head; apply Permutation_app_tail; exact PKG|].
      rewrite <- app_assoc. apply Permutation_app_swap_app. }
  (* the batch slots *)
  rewrite qslots_combine in PS by exact LEN.
  rewrite map_app in QNDS, QSP, QBB. fold S0 in QNDS, QSP, QBB.
  assert (PSG : Permutation (map qb_slot (q_glob Qc)) (SD ++ SR))
    by (apply Permutation_sym; unfold SD, SR; rewrite <- qslots_app; exact PS).
  assert (NDS : List.NoDup (SD ++ (S0 ++ SR))).
  { eapply Permutation_NoDup; [| exact QNDS].
    eapply Permutation_trans; [apply Permutation_app_head; exact PSG|]. apply Permutation_app_swap_app. }
  assert (ND2S : List.NoDup (S0 ++ SR)) by exact (NoDup_app_remove_l _ _ NDS).
  assert (INS : forall s, In s (S0 ++ map qb_slot (q_glob Qc)) <-> In s SD \/ In s (S0 ++ SR)).
  { intros s. split; intros IN.
    - apply in_app_iff. eapply Permutation_in; [| exact IN].
      eapply Permutation_trans; [apply Permutation_app_head; exact PSG|]. apply Permutation_app_swap_app.
    - apply in_app_iff in IN. eapply Permutation_in; [| exact IN]. apply Permutation_sym.
      eapply Permutation_trans; [apply Permutation_app_head; exact PSG|]. apply Permutation_app_swap_app. }
  (* the recycled keys *)
  assert (RIN : forall c k, In (c, k) (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D))
                  -> In (c, k) KD \/ (c = K_BATCH_CLASS /\ In k SD)).
  { intros c k IN. apply in_app_iff in IN. destruct IN as [IN|IN]; [left; rewrite qentries_pairs in IN; exact IN| right].
    rewrite map_map in IN. apply in_map_iff in IN. destruct IN as (p & E & INp). injection E as <- <-.
    split; [reflexivity| unfold SD, qslots; apply in_map_iff; exists p; split; [reflexivity| exact INp]]. }
  (* a quarantined key is no batch slot *)
  assert (QNB : forall k, In (K_BATCH_CLASS, k) ((K0 ++ qprim_ids (qentries (a_qglob st) (q_glob Qc))) ++ P) ->
                  In k (S0 ++ map qb_slot (q_glob Qc)) -> False).
  { intros k IK IS. destruct (proj1 (QBQ K_BATCH_CLASS k) IK) as (b1 & B1 & B2 & B3 & B4).
    destruct (proj1 (QBB k) IS) as (b2 & C1 & C2 & C3 & C4).
    assert (EB : b1 = b2) by (eapply busy_unique; [exact AWF| exact B1| exact C1| congruence| congruence]).
    subst b2. congruence. }
  assert (GK : forall x, In x (K0 ++ (KR ++ P)) -> In x ((K0 ++ qprim_ids (qentries (a_qglob st) (q_glob Qc))) ++ P))
    by (intros x IN; apply INK; right; exact IN).
  assert (GS : forall s, In s (S0 ++ SR) -> In s (S0 ++ map qb_slot (q_glob Qc))) by (intros s IN; apply INS; right; exact IN).
  (* a staying key or slot is not recycled *)
  assert (NR : forall c k, In (c, k) (K0 ++ (KR ++ P)) ->
                 ~ In (c, k) (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D))).
  { intros c k IN INR. destruct (RIN c k INR) as [IKD|(EC & IS)].
    - exact (nodup_app_disjQ _ _ _ NDK IKD IN).
    - subst c. apply (QNB k (GK _ IN)). apply INS. left. exact IS. }
  assert (NRS : forall k, In k (S0 ++ SR) ->
                  ~ In (K_BATCH_CLASS, k) (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D))).
  { intros k IN INR. destruct (RIN _ k INR) as [IKD|(_ & IS)].
    - apply (QNB k); [apply INK; left; exact IKD| exact (GS _ IN)].
    - exact (nodup_app_disjQ _ _ _ NDS IS IN). }
  unfold qcoupled. cbn [q_loc q_glob q_pend]. rewrite EQL, EQG, qentries_pairs. rewrite map_app. fold S0 KR.
  change (map qb_slot (map snd Rr)) with (map (fun p => qb_slot (snd p)) Rr) || rewrite map_map. fold (qslots Rr). fold SR.
  rewrite qprim_ids_app. fold K0 KR. fold P.
  split; [exact LQ|]. split; [rewrite !length_map; reflexivity|].
  split.
  { rewrite Forall_forall in QOK |- *. intros e IN. eapply qentry_ok_xrecQ; [exact XR| |].
    - apply QOK. apply in_app_iff in IN. apply in_app_iff. destruct IN as [IN|IN]; [left; exact IN| right].
      rewrite qentries_qents by exact LEN. eapply Permutation_in; [exact PE|]. rewrite qents_app. apply in_or_app. right. exact IN.
    - intros c n E. apply NR. apply in_app_iff in IN. destruct IN as [IN|IN].
      + apply in_or_app. left. exact (qprim_ids_inQ _ _ _ _ IN E).
      + apply in_or_app. right. apply in_or_app. left. exact (qprim_ids_inQ _ _ _ _ IN E). }
  split; [rewrite <- app_assoc; exact ND2K|].
  split; [exact ND2S|].
  split.
  { intros k. split.
    - intros IN. destruct (proj1 (QBB k) (GS _ IN)) as (b & B1 & B2 & B3 & B4). exists b.
      split; [apply (proj2 (XR b)); split; [exact B1| rewrite B3, B4; exact (NRS k IN)]|]. split; [exact B2| split; assumption].
    - intros (b & B1 & B2 & B3 & B4). apply (proj1 (XR b)) in B1. destruct B1 as (B1 & NI).
      assert (IS : In k (S0 ++ map qb_slot (q_glob Qc))) by (apply (proj2 (QBB k)); exists b; repeat split; assumption).
      apply INS in IS. destruct IS as [IS|IS]; [| exact IS]. exfalso. apply NI. rewrite B3, B4.
      apply in_or_app. right. rewrite map_map. apply in_map_iff.
      unfold SD, qslots in IS. apply in_map_iff in IS. destruct IS as (p & E & INp). exists p. split; [rewrite E; reflexivity| exact INp]. }
  split.
  { intros c k. split.
    - intros IN. rewrite <- app_assoc in IN. destruct (proj1 (QBQ c k) (GK _ IN)) as (b & B1 & B2 & B3 & B4). exists b.
      split; [apply (proj2 (XR b)); split; [exact B1| rewrite B3, B4; exact (NR c k IN)]|]. split; [exact B2| split; assumption].
    - intros (b & B1 & B2 & B3 & B4). apply (proj1 (XR b)) in B1. destruct B1 as (B1 & NI).
      assert (IK : In (c, k) ((K0 ++ qprim_ids (qentries (a_qglob st) (q_glob Qc))) ++ P))
        by (apply (proj2 (QBQ c k)); exists b; repeat split; assumption).
      apply INK in IK. rewrite <- app_assoc. destruct IK as [IK|IK]; [| exact IK]. exfalso. apply NI. rewrite B3, B4.
      apply in_or_app. left. rewrite qentries_pairs. exact IK. }
  rewrite Forall_forall in QSP |- *. intros k IN. apply QSP. exact (GS _ IN).
Qed.

End CANSEC1.
