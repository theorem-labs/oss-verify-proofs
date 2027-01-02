(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Ledger — the session ledger with markers (J2-M2, RT side;             ,           ; DRAFT, proposal A
      of                    )

    M1Session's [EvChainS] over ITEMS: a flush event, or a marker ([SAlign] = [_tr_align], [SStored0] = the empty
    stored block of Z_SYNC_FLUSH / Z_FULL_FLUSH).  A marker steps the bit writer by its own function of the writer
    ([bw_align] / [bw_stored0], exactly RT's [tr_align] / [tr_stored_block [] 0 0] on [ts_bw]) and leaves the output.
    Proved here: [bwo_eq] is an equivalence, the item chain composes ([EvChainI_app]), an M1 chain is an item chain
    ([chainS_items]), and RT's two marker calls append one item ([chain_align] / [chain_stored0]).  With M2Dec (the
    markers decode to nothing) that is M2's part of the end assembly.

    r3 (          , level 0 = (B),                     item 5): a fourth item [SStoredD d], a NON-final stored
    block carrying the data [d] (RT's [tr_stored_block d (zlen d) 0], Deflate.v:978-982 / :1110; the step carries
    [zlen d < 65536] and byte-ness of [d]), and the item tiling [ItTile] of the consumed input: an event tiles
    [[fe_start, fe_end)] as SwStep's [EvTile] does, [SStoredD d] tiles [[p, p + zlen d)] with
    [firstn p done ++ d = firstn (p + zlen d) done], a marker tiles nothing. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv Core.SwStep Core.J2M1.M1Session.
Local Open Scope Z_scope.

Inductive SItem : Type :=
| SEv (ev : FlushEv)
| SAlign
| SStored0
| SStoredD (d : list Z).

Definition bw_align (b : BW) : BW :=
  bw_flush (send_code END_BLOCK static_ltree (bw_send_bits (Z.shiftl STATIC_TREES 1) 3 b)).

Definition bw_stored0 (b : BW) : BW :=
  let b3 := bw_put_short (u16 (- 0 - 1)) (bw_put_short 0 (bw_windup (bw_send_bits (Z.shiftl STORED_BLOCK 1 + 0) 3 b))) in
  {| bw_out := bw_out b3 ++ map u8 []; bw_buf := bw_buf b3; bw_valid := bw_valid b3 |}.

(** r3: a non-final stored block of the data [d]. *)
Definition bw_storedD (d : list Z) (b : BW) : BW :=
  let b3 := bw_put_short (u16 (- zlen d - 1))
              (bw_put_short (zlen d) (bw_windup (bw_send_bits (Z.shiftl STORED_BLOCK 1 + 0) 3 b))) in
  {| bw_out := bw_out b3 ++ map u8 d; bw_buf := bw_buf b3; bw_valid := bw_valid b3 |}.

Lemma ts_bw_align : forall ts, ts_bw (tr_align ts) = bw_align (ts_bw ts).
Proof. intros ts. reflexivity. Qed.

Lemma ts_bw_stored0 : forall ts, ts_bw (tr_stored_block [] 0 0 ts) = bw_stored0 (ts_bw ts).
Proof. intros ts. reflexivity. Qed.

Lemma ts_bw_storedD : forall d ts, ts_bw (tr_stored_block d (zlen d) 0 ts) = bw_storedD d (ts_bw ts).
Proof. intros d ts. reflexivity. Qed.

Fixpoint EvChainI (its : list SItem) (bw : BW) (out : list Z) (bw' : BW) (out' : list Z) : Prop :=
  match its with
  | [] => bwo_eq bw out bw' out'
  | SEv ev :: r =>
      bwo_eq bw out (ts_bw (d_ts (fe_s ev))) (zs_out (d_strm (fe_s ev)))
      /\ EvChainI r (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
                    (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev)))) bw' out'
  | SAlign :: r => exists b0 o0, bwo_eq bw out b0 o0 /\ EvChainI r (bw_align b0) o0 bw' out'
  | SStored0 :: r => exists b0 o0, bwo_eq bw out b0 o0 /\ EvChainI r (bw_stored0 b0) o0 bw' out'
  | SStoredD d :: r =>
      zlen d < 65536 /\ Forall (fun v => 0 <= v < 256) d
      /\ exists b0 o0, bwo_eq bw out b0 o0 /\ EvChainI r (bw_storedD d b0) o0 bw' out'
  end.

(** The flush events of an item list (m1_evs_ok reads only these; r3: the tiling reads [ItTile], below). *)
Fixpoint item_evs (its : list SItem) : list FlushEv :=
  match its with
  | [] => []
  | SEv ev :: r => ev :: item_evs r
  | _ :: r => item_evs r
  end.

(* ------------------------------------------------------------------------- *)
(* bwo_eq                                                                    *)
(* ------------------------------------------------------------------------- *)

(** M1Session r3's [bwo_eq] (stream kept, well-formedness and byte-ness carried forward) is reflexive and
    transitive; it is NOT symmetric (its last two clauses are implications), and nothing here needs symmetry. *)
Lemma bwo_eq_refl : forall b o, bwo_eq b o b o.
Proof. intros b o. split; [reflexivity|]. split; intros H; exact H. Qed.

Lemma bwo_eq_trans : forall b1 o1 b2 o2 b3 o3, bwo_eq b1 o1 b2 o2 -> bwo_eq b2 o2 b3 o3 -> bwo_eq b1 o1 b3 o3.
Proof.
  intros b1 o1 b2 o2 b3 o3 (S2 & W2 & Y2) (S3 & W3 & Y3).
  split; [rewrite S3; exact S2|]. split; intros H; [exact (W3 (W2 H)) | exact (Y3 (Y2 H))].
Qed.

(* ------------------------------------------------------------------------- *)
(* The chain                                                                 *)
(* ------------------------------------------------------------------------- *)

(** An item chain may start from any state equal up to draining. *)
Lemma EvChainI_pre : forall its b o b1 o1 b' o',
  bwo_eq b o b1 o1 -> EvChainI its b1 o1 b' o' -> EvChainI its b o b' o'.
Proof.
  intros its b o b1 o1 b' o' E H. destruct its as [|[ev| | |d] r]; cbn [EvChainI] in *.
  - exact (bwo_eq_trans _ _ _ _ _ _ E H).
  - destruct H as (H1 & H2). split; [exact (bwo_eq_trans _ _ _ _ _ _ E H1) | exact H2].
  - destruct H as (b0 & o0 & H1 & H2). exists b0, o0. split; [exact (bwo_eq_trans _ _ _ _ _ _ E H1) | exact H2].
  - destruct H as (b0 & o0 & H1 & H2). exists b0, o0. split; [exact (bwo_eq_trans _ _ _ _ _ _ E H1) | exact H2].
  - destruct H as (L & B & b0 & o0 & H1 & H2). refine (conj L (conj B _)).
    exists b0, o0. split; [exact (bwo_eq_trans _ _ _ _ _ _ E H1) | exact H2].
Qed.

(** ... and end at any state equal up to draining. *)
Lemma EvChainI_post : forall its b o b' o' b2 o2,
  EvChainI its b o b' o' -> bwo_eq b' o' b2 o2 -> EvChainI its b o b2 o2.
Proof.
  induction its as [|[ev| | |d] r IH]; intros b o b' o' b2 o2 H E; cbn [EvChainI] in *.
  - exact (bwo_eq_trans _ _ _ _ _ _ H E).
  - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ _ _ _ _ _ H2 E)].
  - destruct H as (b0 & o0 & H1 & H2). exists b0, o0. split; [exact H1 | exact (IH _ _ _ _ _ _ H2 E)].
  - destruct H as (b0 & o0 & H1 & H2). exists b0, o0. split; [exact H1 | exact (IH _ _ _ _ _ _ H2 E)].
  - destruct H as (L & B & b0 & o0 & H1 & H2). refine (conj L (conj B _)).
    exists b0, o0. split; [exact H1 | exact (IH _ _ _ _ _ _ H2 E)].
Qed.

Lemma EvChainI_app : forall a c b o b1 o1 b2 o2,
  EvChainI a b o b1 o1 -> EvChainI c b1 o1 b2 o2 -> EvChainI (a ++ c) b o b2 o2.
Proof.
  induction a as [|[ev| | |d] r IH]; intros c b o b1 o1 b2 o2 H1 H2; cbn [EvChainI app] in *.
  - exact (EvChainI_pre c b o b1 o1 b2 o2 H1 H2).
  - destruct H1 as (E & H). split; [exact E | exact (IH _ _ _ _ _ _ _ H H2)].
  - destruct H1 as (b0 & o0 & E & H). exists b0, o0. split; [exact E | exact (IH _ _ _ _ _ _ _ H H2)].
  - destruct H1 as (b0 & o0 & E & H). exists b0, o0. split; [exact E | exact (IH _ _ _ _ _ _ _ H H2)].
  - destruct H1 as (L & B & b0 & o0 & E & H). refine (conj L (conj B _)).
    exists b0, o0. split; [exact E | exact (IH _ _ _ _ _ _ _ H H2)].
Qed.

(** M1's chain is the item chain of its events. *)
Lemma chainS_items : forall evs b o b' o',
  EvChainS evs b o b' o' -> EvChainI (map SEv evs) b o b' o'.
Proof.
  induction evs as [|ev r IH]; intros b o b' o' H; cbn [EvChainS EvChainI map] in *.
  - exact H.
  - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ _ _ _ H2)].
Qed.

Lemma item_evs_map : forall evs, item_evs (map SEv evs) = evs.
Proof. induction evs as [|ev r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(* ------------------------------------------------------------------------- *)
(* RT's marker calls append one item                                         *)
(* ------------------------------------------------------------------------- *)

Theorem chain_align : forall its b o t,
  EvChainI its b o (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  EvChainI (its ++ [SAlign]) b o (ts_bw (d_ts (setD_ts (tr_align (d_ts t)) t))) (zs_out (d_strm (setD_ts (tr_align (d_ts t)) t))).
Proof.
  intros its b o t H. apply (EvChainI_app its [SAlign] b o _ _ _ _ H).
  cbn [EvChainI]. exists (ts_bw (d_ts t)), (zs_out (d_strm t)).
  split; [apply bwo_eq_refl | apply bwo_eq_refl].
Qed.

Theorem chain_stored0 : forall its b o t,
  EvChainI its b o (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  EvChainI (its ++ [SStored0]) b o (ts_bw (d_ts (setD_ts (tr_stored_block [] 0 0 (d_ts t)) t)))
           (zs_out (d_strm (setD_ts (tr_stored_block [] 0 0 (d_ts t)) t))).
Proof.
  intros its b o t H. apply (EvChainI_app its [SStored0] b o _ _ _ _ H).
  cbn [EvChainI]. exists (ts_bw (d_ts t)), (zs_out (d_strm t)).
  split; [apply bwo_eq_refl | apply bwo_eq_refl].
Qed.

(** r3: RT's non-final stored block of [d] appends one [SStoredD d]. *)
Theorem chain_storedD : forall its b o t d,
  zlen d < 65536 -> Forall (fun v => 0 <= v < 256) d ->
  EvChainI its b o (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  EvChainI (its ++ [SStoredD d]) b o (ts_bw (d_ts (setD_ts (tr_stored_block d (zlen d) 0 (d_ts t)) t)))
           (zs_out (d_strm (setD_ts (tr_stored_block d (zlen d) 0 (d_ts t)) t))).
Proof.
  intros its b o t d L B H. apply (EvChainI_app its [SStoredD d] b o _ _ _ _ H).
  cbn [EvChainI]. refine (conj L (conj B _)). exists (ts_bw (d_ts t)), (zs_out (d_strm t)).
  split; [apply bwo_eq_refl | apply bwo_eq_refl].
Qed.

(* ------------------------------------------------------------------------- *)
(* r3: the item tiling of the consumed input                                 *)
(* ------------------------------------------------------------------------- *)

(** An event tiles [[fe_start, fe_end)] (SwStep's [EvTile]); a data-carrying stored block tiles [[p, p + zlen d)]
    and its data IS that span of [done]; a marker tiles nothing. *)
Fixpoint ItTile (done : list Z) (its : list SItem) (p q : Z) : Prop :=
  match its with
  | [] => q = p
  | SEv ev :: r => fe_start ev = p /\ ItTile done r (fe_end ev) q
  | SAlign :: r => ItTile done r p q
  | SStored0 :: r => ItTile done r p q
  | SStoredD d :: r =>
      (0 <= p /\ firstn (Z.to_nat p) done ++ d = firstn (Z.to_nat (p + zlen d)) done)
      /\ ItTile done r (p + zlen d) q
  end.

Lemma ittile_map : forall done evs p q, EvTile evs p q -> ItTile done (map SEv evs) p q.
Proof.
  intros done evs. induction evs as [|ev r IH]; intros p q H; cbn [EvTile ItTile map] in *.
  - exact H.
  - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ _ H2)].
Qed.

Lemma ittile_app : forall done a c p q r, ItTile done a p q -> ItTile done c q r -> ItTile done (a ++ c) p r.
Proof.
  intros done a. induction a as [|[ev| | |d] a IH]; intros c p q r H1 H2; cbn [ItTile app] in *.
  - subst q. exact H2.
  - destruct H1 as (E & H). split; [exact E | exact (IH _ _ _ _ H H2)].
  - exact (IH _ _ _ _ H1 H2).
  - exact (IH _ _ _ _ H1 H2).
  - destruct H1 as (E & H). split; [exact E | exact (IH _ _ _ _ H H2)].
Qed.

Lemma ittile_snoc_ev : forall done its ev p q, ItTile done (its ++ [SEv ev]) p q ->
  exists m, ItTile done its p m /\ fe_start ev = m /\ fe_end ev = q.
Proof.
  intros done its. induction its as [|[e| | |d] r IH]; intros ev p q H; cbn [ItTile app] in H |- *.
  - destruct H as (H1 & H2). exists p. split; [reflexivity | split; [exact H1 | symmetry; exact H2]].
  - destruct H as (H1 & H2). destruct (IH _ _ _ H2) as (m & A & B & C).
    exists m. split; [split; [exact H1 | exact A] | split; assumption].
  - exact (IH _ _ _ H).
  - exact (IH _ _ _ H).
  - destruct H as (H1 & H2). destruct (IH _ _ _ H2) as (m & A & B & C).
    exists m. split; [split; [exact H1 | exact A] | split; assumption].
Qed.

Lemma ittile_align : forall done its p q, ItTile done its p q -> ItTile done (its ++ [SAlign]) p q.
Proof. intros done its p q H. apply (ittile_app done its [SAlign] p q q H). reflexivity. Qed.

Lemma ittile_stored0 : forall done its p q, ItTile done its p q -> ItTile done (its ++ [SStored0]) p q.
Proof. intros done its p q H. apply (ittile_app done its [SStored0] p q q H). reflexivity. Qed.

Lemma ittile_storedD : forall done its d p q, ItTile done its p q ->
  0 <= q -> firstn (Z.to_nat q) done ++ d = firstn (Z.to_nat (q + zlen d)) done ->
  ItTile done (its ++ [SStoredD d]) p (q + zlen d).
Proof.
  intros done its d p q H Hq E. apply (ittile_app done its [SStoredD d] p q _ H).
  cbn [ItTile]. split; [split; assumption | reflexivity].
Qed.

Lemma firstn_app_ext : forall (l nd d : list Z) a,
  firstn a l ++ d = firstn (a + length d) l -> firstn a (l ++ nd) ++ d = firstn (a + length d) (l ++ nd).
Proof.
  intros l nd d a H.
  assert (Hl : length (firstn a l ++ d) = length (firstn (a + length d) l)) by (rewrite H; reflexivity).
  rewrite length_app, !firstn_length in Hl.
  rewrite !firstn_app.
  destruct (Nat.le_gt_cases (a + length d) (length l)) as [Hle | Hgt].
  - replace (a - length l)%nat with 0%nat by lia. replace (a + length d - length l)%nat with 0%nat by lia.
    cbn [firstn]. rewrite !app_nil_r. exact H.
  - destruct d as [|x d']; [cbn [length]; rewrite !app_nil_r, Nat.add_0_r; reflexivity|].
    exfalso. cbn [length] in *. lia.
Qed.

(** More input consumed keeps the tiling. *)
Lemma ittile_ext : forall done nd its p q, ItTile done its p q -> ItTile (done ++ nd) its p q.
Proof.
  intros done nd its. induction its as [|[ev| | |d] r IH]; intros p q H; cbn [ItTile] in *.
  - exact H.
  - destruct H as (E & H). split; [exact E | exact (IH _ _ H)].
  - exact (IH _ _ H).
  - exact (IH _ _ H).
  - destruct H as ((Hp & E) & H). split; [|exact (IH _ _ H)]. split; [exact Hp|].
    unfold zlen in *. rewrite Z2Nat.inj_add, Nat2Z.id in * by lia.
    exact (firstn_app_ext done nd d _ E).
Qed.
