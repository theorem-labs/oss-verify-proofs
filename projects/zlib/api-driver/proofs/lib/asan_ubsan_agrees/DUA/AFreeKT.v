(* mmap-port (K), the reuse code: side 2's free action (ModelA.afreeD) is run-level
   total under the recycling free (M1 / M2) and keeps the kernel agreement for the NEW must-avoid list. It replaces
            's trial AFreeT.afreeD_tot, which took the quarantine premise. The must-avoid list's secondary ranges stay
   well-formed, pairwise disjoint and clear of RESV (sec_ok), so every chunk the free recycles is unmapped clear of the
   list that stays (FV = RESV ++ asec_ranges (afree_qs st p)). NEW. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AEvents AKl AFreeK AFreeKE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the secondary ranges: well-formed, pairwise disjoint, clear of RESV                                            *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition ivd (x y : Z * Z) : Prop := snd x <= fst y \/ snd y <= fst x.

Definition sec_wf (iv : Z * Z) : Prop :=
  0 < fst iv /\ fst iv mod PG = 0 /\ 0 < snd iv - fst iv < 2^63 /\ (snd iv - fst iv) mod PG = 0 /\ snd iv <= TASK_SIZE.

Definition sec_ok (RESV : list (Z * Z)) (st : astate) : Prop :=
  Forall sec_wf (asec_ranges st) /\ ForallOrdPairs ivd (asec_ranges st)
  /\ Forall (fun iv => Forall (ivd iv) RESV) (asec_ranges st).

Lemma ivd_sym : forall x y, ivd x y -> ivd y x.
Proof. unfold ivd. intros. lia. Qed.

Lemma FOP_perm : forall l l', Permutation l l' -> ForallOrdPairs ivd l -> ForallOrdPairs ivd l'.
Proof.
  intros l l' HP. induction HP as [|x l l' HP IH|x y l|l l' l'' H1 IH1 H2 IH2]; intros H.
  - exact H.
  - inversion H as [|? ? Hx Hl]; subst. constructor; [eapply Permutation_Forall; [exact HP| exact Hx]| exact (IH Hl)].
  - inversion H as [|? ? Hy Hl]; subst. inversion Hl as [|? ? Hx Hl']; subst.
    inversion Hy as [|? ? Hyx Hyl]; subst.
    constructor; [constructor; [apply ivd_sym; exact Hyx| exact Hx]|]. constructor; [exact Hyl| exact Hl'].
  - exact (IH2 (IH1 H)).
Qed.

Lemma FOP_app_l : forall l1 l2, ForallOrdPairs ivd (l1 ++ l2) -> ForallOrdPairs ivd l1.
Proof.
  induction l1 as [|x l1 IH]; intros l2 H; [constructor|]. inversion H as [|? ? Hx Hl]; subst.
  constructor; [apply Forall_app in Hx as [Hx _]; exact Hx| exact (IH l2 Hl)].
Qed.

Lemma FOP_app_cross : forall l1 l2, ForallOrdPairs ivd (l1 ++ l2) -> forall x y, In x l1 -> In y l2 -> ivd x y.
Proof.
  induction l1 as [|z l1 IH]; intros l2 H x y Hx Hy; [destruct Hx|]. inversion H as [|? ? Hz Hl]; subst.
  destruct Hx as [<-|Hx]; [|exact (IH l2 Hl x y Hx Hy)].
  rewrite Forall_forall in Hz. apply Hz. apply in_or_app. right. exact Hy.
Qed.

Lemma flat_map_perm : forall {A B} (f : A -> list B) l l', Permutation l l' -> Permutation (flat_map f l) (flat_map f l').
Proof.
  intros A B f l l' HP. induction HP; cbn [flat_map].
  - constructor.
  - apply Permutation_app_head. exact IHHP.
  - rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - eapply Permutation_trans; eassumption.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the chunks a free recycles                                                                                     *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** enq_q adds the chunk to the local cache *)
Lemma enq_q_chunks : forall st ch, Permutation (flat_map b_chunks (fst (enq_q st ch))) (flat_map b_chunks (a_qloc st) ++ [ch]).
Proof.
  intros st ch. unfold enq_q. cbv zeta.
  assert (NB : Permutation (flat_map b_chunks (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]]))
                           (flat_map b_chunks (a_qloc st) ++ [ch])) by (rewrite flat_map_app; cbn; rewrite ?app_nil_r; reflexivity).
  destruct (rev (a_qloc st)) as [|b rl] eqn:ER; [exact NB|]. destruct (b_count b =? Q_BATCH); [exact NB|].
  cbn [fst]. rewrite <- (rev_involutive (a_qloc st)), ER. cbn [rev]. rewrite !flat_map_app. cbn [flat_map b_chunks].
  rewrite !app_nil_r. rewrite <- app_assoc. apply Permutation_app_head. cbn [app].
  apply Permutation_cons_append.
Qed.

(** the quarantine's accounting survives enq_q *)
Lemma enq_q_acc : forall st ch, qacc st -> 0 <= chunk_size ch ->
  snd (enq_q st ch) = batches_bytes (fst (enq_q st ch))
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (fst (enq_q st ch) ++ a_qglob st).
Proof.
  intros st ch (A1 & A2 & A3) Hn. unfold enq_q. cbv zeta.
  assert (NB : snd (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]], a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES)
                 = batches_bytes (fst (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]], a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES))
               /\ Forall (fun b => Q_BATCH_BYTES <= b_size b)
                    (fst (a_qloc st ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]], a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES) ++ a_qglob st)).
  { cbn [fst snd]. rewrite bb_app, A1. cbn [batches_bytes fold_right b_size]. split; [lia|].
    rewrite <- app_assoc. apply Forall_app in A3 as [B1 B2]. apply Forall_app. split; [exact B1|].
    constructor; [cbn; unfold Q_BATCH_BYTES; lia| exact B2]. }
  destruct (rev (a_qloc st)) as [|b rl] eqn:ER; [exact NB|]. destruct (b_count b =? Q_BATCH); [exact NB|].
  cbn [fst snd]. assert (QL : a_qloc st = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc st)), ER; reflexivity).
  rewrite QL in A1, A3. cbn [rev]. rewrite bb_app in A1 |- *. cbn [batches_bytes fold_right b_size] in A1 |- *.
  split; [lia|]. rewrite <- !app_assoc in A3 |- *. apply Forall_app in A3 as [B1 B2]. apply Forall_cons_iff in B2 as [B3 B4].
  apply Forall_app. split; [exact B1|]. constructor; [cbn; lia| exact B4].
Qed.

(** what a free recycles (nothing unless its drain runs past Q_MAX) *)
Definition rec_chunks (st : astate) (id : aptr) : list achunk :=
  match (a_live st) !! id with
  | None => []
  | Some ch =>
      let s1 := set_live (delete id (a_live st)) st in
      let s2 := set_qloc (fst (enq_q s1 ch)) (snd (enq_q s1 ch)) s1 in
      if Q_CACHE <? a_qloc_bytes s2 then
        if Q_MAX <? a_qglob_bytes s2 + a_qloc_bytes s2 then flat_map b_chunks (recycled_batches (drain_xfer s2) Q_MIN) else []
      else []
  end.

(** the chunks before a free are those after it and those it recycled *)
Lemma afree_qs_perm : forall st id ch, qinv st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch ->
  Permutation (achunks st) (achunks (afree_qs st id) ++ rec_chunks st id).
Proof.
  intros st id ch Hq Hlive Hn. unfold afree_qs, rec_chunks. rewrite Hlive. cbv zeta.
  set (s1 := set_live (delete id (a_live st)) st).
  set (s2 := set_qloc (fst (enq_q s1 ch)) (snd (enq_q s1 ch)) s1).
  assert (P1 : Permutation (achunks st) (achunks s1 ++ [ch])).
  { unfold achunks, s1. cbn [a_live a_qloc a_qglob set_live].
    pose proof (map_to_list_delete (a_live st) id ch Hlive) as PM. apply (Permutation_map snd) in PM. cbn [map snd] in PM.
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_sym; exact PM|].
    cbn [app]. rewrite app_assoc. apply Permutation_cons_append. }
  assert (P2 : Permutation (achunks st) (achunks s2)).
  { eapply Permutation_trans; [exact P1|]. unfold achunks, s2. cbn [a_live a_qloc a_qglob set_qloc].
    rewrite <- app_assoc. apply Permutation_app_head. rewrite !flat_map_app.
    eapply Permutation_trans; [|apply Permutation_app_tail; apply Permutation_sym; apply enq_q_chunks].
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm. }
  destruct (Q_CACHE <? a_qloc_bytes s2); [|rewrite app_nil_r; exact P2].
  pose proof (achunks_xfer s2) as PX.
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes s2 + a_qloc_bytes s2)) as [OV|NO].
  - rewrite (drain_st_rec s2 OV).
    destruct (recycle_split (drain_xfer s2) Q_MIN) as [[rest b2] bs] eqn:ES.
    destruct (enq_q_acc s1 ch (qinv_qacc s1 Hq) Hn) as [EB EF].
    assert (HB : a_qglob_bytes (drain_xfer s2) = batches_bytes (a_qglob (drain_xfer s2))).
    { unfold drain_xfer, s2. cbn [a_qglob a_qglob_bytes a_qloc a_qloc_bytes set_qglob set_qloc].
      change (a_qglob s1) with (a_qglob st). change (a_qglob_bytes s1) with (a_qglob_bytes st).
      destruct Hq as (_ & Q2 & _). rewrite bb_app, <- EB, Q2. lia. }
    assert (HF : Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qglob (drain_xfer s2))).
    { unfold drain_xfer, s2. cbn [a_qglob a_qloc set_qglob set_qloc].
      apply Forall_app in EF as [E1 E2]. apply Forall_app. split; assumption. }
    destruct (recycle_split_facts (drain_xfer s2) Q_MIN rest b2 bs ES ltac:(unfold Q_MIN; lia) HB HF) as (PR & _).
    unfold recycled_batches. rewrite ES. cbn [snd].
    rewrite recycle_st_eq, ES. cbn [fst snd].
    pose proof (rkeep_do_recycle bs (set_qglob rest b2 (drain_xfer s2))) as (_ & _ & _ & K4 & _ & K6 & _ & K8 & _).
    eapply Permutation_trans; [exact P2|]. eapply Permutation_trans; [exact PX|].
    unfold achunks at 2. rewrite K4, K6, K8. unfold achunks. cbn [a_live a_qloc a_qglob set_qglob set_qloc].
    rewrite <- app_assoc. apply Permutation_app_head. cbn [app]. exact PR.
  - rewrite (drain_st_norec s2 ltac:(lia)), app_nil_r. eapply Permutation_trans; [exact P2| exact PX].
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** side 2's free                                                                                                  *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section AFreeKT. Context {rc : runConstT}.

(** what the recycled chunks must meet for free's munmaps (AFreeKE's CU at FV) *)
Definition CUF (FV : list (Z * Z)) (ch : achunk) : Prop :=
  match ch with CPrim c _ => 1 <= c <= 31 | CSec mb ms _ => sec_unmap_ok FV mb ms end.

Lemma live_afree_qs : forall st id ch, (a_live st) !! id = Some ch -> a_live (afree_qs st id) = delete id (a_live st).
Proof.
  intros st id ch Hlive. unfold afree_qs. rewrite Hlive. cbv zeta. destruct (_ <? _); [|reflexivity].
  rewrite (proj1 (drain_st_live _)). reflexivity.
Qed.

(** side 2's free action of a live block: run-level total under the recycling free, stdout untouched, akeep and
    sec_ok kept, and the kernel agreement (with the ledger invariant) for the NEW must-avoid list *)
Theorem afreeD_totK : forall RESV p s mo ch,
  akeep (psa_m s) -> sec_ok RESV (psa_m s) -> (a_live (psa_m s)) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
  cls_room (get_cls (psa_m s) K_BATCH_CLASS) ->
  AKLw (RESV ++ asec_ranges (psa_m s)) mo ->
  tglob nstep PhiPA (afreeD p s) mo ->
  STOTA (afreeD p s) mo (fun _ s' mo' => psa_so s' = psa_so s /\ akeep (psa_m s') /\ sec_ok RESV (psa_m s')
                                          /\ AKLw (RESV ++ asec_ranges (psa_m s')) mo').
Proof.
  intros RESV p s mo ch HK Hsec Hlive Hn Hroom HKL HT.
  set (st := psa_m s) in *.
  set (FV := RESV ++ asec_ranges (afree_qs st p)).
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  pose proof (afree_qs_perm st p ch Hq Hlive (proj1 Hn)) as PQ.
  assert (PR : Permutation (asec_ranges st) (asec_ranges (afree_qs st p) ++ flat_map sec_iv (rec_chunks st p))).
  { unfold asec_ranges at 1 2. rewrite <- flat_map_app. apply flat_map_perm. exact PQ. }
  pose proof Hsec as (S1 & S2 & S3).
  pose proof (FOP_perm _ _ PR S2) as S2'.
  assert (INI : forall x, In x (asec_ranges (afree_qs st p)) -> In x (asec_ranges st)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym PR)). apply in_or_app. left. exact Hx. }
  (* every recycled chunk meets CUF *)
  assert (CUR : Forall (CUF FV) (rec_chunks st p)).
  { rewrite Forall_forall. intros x Hx. assert (Hx0 : In x (achunks st)).
    { apply (Permutation_in x (Permutation_sym PQ)). apply in_or_app. right. exact Hx. }
    destruct x as [c n0|mb ms n0]; cbn [CUF].
    - destruct Hcap as (A1 & _). rewrite app_nil_r in A1. rewrite Forall_forall in A1. exact (A1 _ Hx0).
    - assert (HR : In (mb, mb + ms) (flat_map sec_iv (rec_chunks st p))) by (apply in_flat_map; exists (CSec mb ms n0); split; [exact Hx| left; reflexivity]).
      assert (HR0 : In (mb, mb + ms) (asec_ranges st)) by (apply (Permutation_in _ (Permutation_sym PR)); apply in_or_app; right; exact HR).
      rewrite Forall_forall in S1, S3. pose proof (S1 _ HR0) as (W1 & W2 & W3 & W4 & W5). cbn [fst snd] in W1, W2, W3, W4, W5.
      split; [lia|]. split; [exact W2|]. split; [lia|]. split; [replace ms with (mb + ms - mb) by lia; exact W4|]. split; [exact W5|].
      apply Forall_app. split.
      + rewrite Forall_forall. intros iv Hiv. pose proof (S3 _ HR0) as SR. rewrite Forall_forall in SR. specialize (SR iv Hiv).
        unfold ivd in SR. cbn [fst snd] in SR. lia.
      + rewrite Forall_forall. intros iv Hiv. pose proof (FOP_app_cross _ _ S2' iv (mb, mb + ms) Hiv HR) as D.
        unfold ivd in D. cbn [fst snd] in D. lia. }
  (* free's good paths raise only EV_F FV's events *)
  assert (GEV : gevents FV (EV_F FV) (afree st (Some p))).
  { refine (afree_gev FV (EV_F FV) (EV_A_F FV) (CUF FV) _ _ _ st p ch _ Hlive _).
    - intros c n0 H. exact H.
    - intros mb ms n0 H. right. exact H.
    - intros a l adv. right. exact I.
    - destruct Hao as [A1 _]. split; [lia|]. intros c Hc. destruct Hwf as (_ & _ & _ & _ & _ & W6).
      destruct (W6 c Hc) as (F1 & _ & F3 & _). lia.
    - cbv zeta. intros QC OV. unfold rec_chunks in CUR. rewrite Hlive in CUR. cbv zeta in CUR.
      rewrite (proj2 (Z.ltb_lt _ _) QC), (proj2 (Z.ltb_lt _ _) OV) in CUR. exact CUR. }
  (* model-level totality, at must-avoid list FV *)
  destruct (afree_total FV ATOP st p ch Hao Hwf Hq Hcap Hlive Hn Hroom) as [m Htot].
  assert (HK0 : AKLw FV mo).
  { eapply AKLw_incl; [|exact HKL]. apply incl_app; [apply incl_appl, incl_refl| apply incl_appr; exact INI]. }
  unfold afreeD in HT |- *. unfold mbind at 1 in HT. unfold mbind at 1. unfold mget in HT |- *.
  cbn [ebind ITree.bind fst snd] in HT |- *.
  pose proof (tglob_ebind_l nstep PhiPA _ _ _ HT) as HTm.
  eapply STOT_bind.
  - exact (amembed_stot_g FV (AKLw FV) (EV_F FV) (aev_ok_EVF FV) _ _ m s mo HK0 GEV Htot HTm).
  - intros st' s' mo' (HP & -> & HK'). cbv beta.
    change (mupd (set_ma st') s) with (mret tt (set_ma st' s)).
    eapply STOT_mono; [apply STOT_ret|]. intros a s2 mo2 (-> & -> & ->).
    destruct HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    assert (AC : achunks st' = achunks (afree_qs st p)).
    { unfold achunks. rewrite P7, P8, P9, (live_afree_qs st p ch Hlive). reflexivity. }
    assert (AR : asec_ranges st' = asec_ranges (afree_qs st p)) by (unfold asec_ranges; rewrite AC; reflexivity).
    cbn [psa_so psa_m set_ma]. split; [reflexivity|].
    split; [split; [exact P1|]; split; [exact P2|]; split; [exact P3|]; split; [exact P4|]|].
    + intros i c H. rewrite P6. rewrite P7 in H. apply lookup_delete_Some in H as [_ H]. exact (Hfr i c H).
    + split; [|rewrite AR; exact HK'].
      unfold sec_ok. rewrite AR. split; [|split].
      * rewrite Forall_forall in S1 |- *. intros x Hx. apply S1. apply INI. exact Hx.
      * exact (FOP_app_l _ _ S2').
      * rewrite Forall_forall in S3 |- *. intros x Hx. apply S3. apply INI. exact Hx.
Qed.

End AFreeKT.

