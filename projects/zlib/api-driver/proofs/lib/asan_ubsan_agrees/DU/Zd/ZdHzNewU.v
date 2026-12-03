(*                   (zlib 1.4; the HZ restatement, the team     's    and        of       ; STAGE 1).
   DEQs' second conjunct, DU/Zd/ZdDeqU.HZ, is not kept by zlib 1.4's deflateCopy at level 0 with a slide pending
   (the copy takes only Api14.dcopy14_prev_n entries of prev). The new form of that conjunct is the pair

     HZ14 s1 s2 := HZn s1 s2 /\ PH s1   (first form; since the        of        FOUR conjuncts, see below)

   - [HZn]: the level-0 clause over the arrays AFTER the pending slide ([pend_view]), in current coordinates, with
     the sharp bound `Ins p -> p < strstart - insert`. Word for word the lead's spec/zmodel/DeflPend.HZn.
     Its third clause, the agreement of the two prevs, is on the RAW arrays (the     's       , board       , on my
     question: through the views a dead entry of the twin could come alive under the u16 normalisation ZdNormT).
   - [PH]: the boundary fact at level <> 0. Word for word DeflPend.PH.
   The definitions are COPIES, not references: this text is on the path of every deflate layer once DEQs is turned
   to it, and must not rebuild with each edition of DeflPend.                   states that the copies are the
   lead's definitions (by reflexivity), so a drift fails there.
   STAGE 1 changes nothing that exists: DEQs still carries the old HZ. The rows "HZ14 is kept" are proved beside
   the old ones, text by text; DEQs is turned in one delivery when every row has its new lemma.
   Here: the definitions, the frame lemma (the fields the pair reads) and the empty-hash case (init / reset). *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq DeflateDeqLz.
Local Open Scope Z_scope.

(** the array after the slide that level 0 leaves pending (matches = 1): entries below w_size are dead (NIL), the
    others move down by w_size; with no slide pending the array itself *)
Definition pend_view (m ws n : Z) (a : arr) : arr :=
  if m =? 1 then arr_init n (fun i => if ws <=? arr_get a i then arr_get a i - ws else 0) else a.

(** THE THIRD BOUND (                 , with the     's change of DeflPend.PH / HZn): a hashed position has its three
    bytes inside the data, `Ins p -> p + MIN_MATCH <= strstart + lookahead`. deflate() at a level <> 0 keeps the
    boundary fact only with it (deflate_slow's max_insert test IS this bound). *)
Definition HZn (s1 s2 : deflate_state) : Prop :=
  ds_level s1 = 0 -> 0 <= ds_matches s1 < 2 ->
  exists Ins,
    hc_inv Ins (ds_strstart s1) (ds_w_size s1)
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_hash_size s1) (ds_head s1))
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_w_size s1) (ds_prev s1)) (ds_hash_size s1)
    /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

Definition PH (s : deflate_state) : Prop :=
  ds_level s <> 0 ->
  exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s)
              /\ (forall p, Ins p -> p < ds_strstart s - ds_insert s)
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s).

(** the insert loop has run to its end: word for word the lead's spec/zmodel/DeflPendFwPost.FWQ (a COPY, as PH
    and HZn are; ZdHzBridgeU states the equality) *)
Definition FWQ14 (s : deflate_state) : Prop :=
  ds_lookahead s < MIN_MATCH \/ (ds_insert s = 0 \/ ds_lookahead s + ds_insert s < MIN_MATCH).

(** the new second conjunct of DEQs (the     's       , board         FOUR conjuncts): the hash clause with its
    bounds at every level; at a level <> 0 also matches = 0 (1.4's deflateParams reads matches when the level
    leaves 0, and only deflate_stored raises it) and FWQ14 (a strategy entered with a full lookahead inserts
    strstart before any fill_window) *)
Definition HZ14 (s1 s2 : deflate_state) : Prop :=
  HZn s1 s2 /\ PH s1 /\ (ds_level s1 <> 0 -> ds_matches s1 = 0) /\ (ds_level s1 <> 0 -> FWQ14 s1).

(** THE ONE NAME of the premise "no buffered input" (the     's order,        /       ): zlib 1.4's deflateResetKeep
    stores lookahead := 0 and keeps the hash, so the keep-reset row holds for the pair only from a state with
    nothing buffered. Every row that still takes that premise takes it through this name and never inline: the
    pregrade check refuses the name, and no driver row is graded while a text cites it. THIS TEXT DEFINES IT. *)
Definition KEEP_NOBUF (x : deflate_state) : Prop := ds_lookahead x = 0.

(** ** the frame: the fields the pair reads on the first side (and prev on the second) *)
Definition hz14f (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_strstart s, ds_insert s, ds_lookahead s, ds_w_size s, ds_hash_size s, ds_head s,
   ds_prev s).

Lemma HZ14_by : forall s1 s2 t1 t2, HZ14 s1 s2 -> hz14f t1 = hz14f s1 -> ds_prev t2 = ds_prev s2 -> HZ14 t1 t2.
Proof.
  intros s1 s2 t1 t2 H E P2. unfold hz14f in E. injection E; intros.
  unfold HZ14, HZn, PH, FWQ14 in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
  rewrite P2. exact H.
Qed.

Lemma FWQ14_by : forall s t, ds_lookahead t = ds_lookahead s -> ds_insert t = ds_insert s -> FWQ14 s -> FWQ14 t.
Proof. intros s t L I H. unfold FWQ14 in *. rewrite L, I. exact H. Qed.

(** with nothing buffered (level 0; the end of a strategy, of deflateSetDictionary, of a reset) FWQ14 holds *)
Lemma FWQ14_look0 : forall s, ds_lookahead s = 0 -> FWQ14 s.
Proof. intros s L. left. rewrite L. unfold MIN_MATCH. lia. Qed.

(** ** at a level <> 0 the pair is three facts of the first side *)
Lemma HZ14_nz : forall s1 s2, ds_level s1 <> 0 ->
  (exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)) ->
  ds_matches s1 = 0 -> FWQ14 s1 -> HZ14 s1 s2.
Proof.
  intros s1 s2 L P M Q. split; [| split; [| split]].
  - intros L0. contradiction.
  - intros _. exact P.
  - intros _. exact M.
  - intros _. exact Q.
Qed.

Lemma HZ14_nz_inv : forall s1 s2, ds_level s1 <> 0 -> HZ14 s1 s2 ->
  (exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1))
  /\ ds_matches s1 = 0 /\ FWQ14 s1.
Proof. intros s1 s2 L (_ & P & M & Q). split; [exact (P L) | split; [exact (M L) | exact (Q L)]]. Qed.

(** at level 0 the pair is HZn *)
Lemma HZ14_z : forall s1 s2, ds_level s1 = 0 -> HZn s1 s2 -> HZ14 s1 s2.
Proof.
  intros s1 s2 L H. split; [exact H | split; [| split]]; intros N; contradiction.
Qed.

(** ** an empty hash: init, reset, clear_hash *)
Lemma pend_view_zero : forall m ws n (a : arr), 0 < ws -> (forall h, 0 <= h < n -> arr_get a h = 0) ->
  forall h, 0 <= h < n -> arr_get (pend_view m ws n a) h = 0.
Proof.
  intros m ws n a Hws Z0 h Hh. unfold pend_view. destruct (m =? 1); [| exact (Z0 h Hh)].
  rewrite arr_get_init, (Z0 h Hh). destruct (Z.leb_spec ws 0); [lia | reflexivity].
Qed.

Lemma HZ14_empty : forall s1 s2, 0 < ds_w_size s1 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) ->
  (ds_level s1 <> 0 -> ds_matches s1 = 0) -> (ds_level s1 <> 0 -> FWQ14 s1) -> HZ14 s1 s2.
Proof.
  intros s1 s2 Hws Z0 M Q. split; [| split; [| split; [exact M | exact Q]]].
  - intros _ _. exists (fun _ : Z => False). split; [| split; [| split]].
    + apply hc_inv_empty. exact (pend_view_zero _ _ _ _ Hws Z0).
    + intros p [].
    + intros p [].
    + intros p [].
  - intros _. exists (fun _ : Z => False). split; [apply hc_inv_empty; exact Z0 | split; intros p []].
Qed.

(** ** the frame without the slide counter (a keep-reset stores matches) *)

(** the fields the pair reads on the first side, without the slide counter *)
Definition hz14g (s : deflate_state) :=
  (ds_level s, ds_strstart s, ds_insert s, ds_lookahead s, ds_w_size s, ds_hash_size s, ds_head s, ds_prev s).

(** the slide counter is read at level 0 only; at a level <> 0 the new state has matches = 0 *)
Lemma HZ14_keep : forall s1 s2 t1 t2, HZ14 s1 s2 -> hz14g t1 = hz14g s1 ->
  (ds_level s1 = 0 -> ds_matches t1 = ds_matches s1) -> (ds_level s1 <> 0 -> ds_matches t1 = 0) ->
  ds_prev t2 = ds_prev s2 -> HZ14 t1 t2.
Proof.
  intros s1 s2 t1 t2 (HN & HP & HM & HQ) E M MZ P2. unfold hz14g in E. injection E; intros.
  split; [| split; [| split]].
  - unfold HZn in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    rewrite P2. intros L. rewrite (M L). exact (HN L).
  - unfold PH in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact HP.
  - repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact MZ.
  - unfold FWQ14 in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact HQ.
Qed.

(** ** with no slide pending the view is the array: HZn at matches = 0 in plain words *)
Lemma pend_view_0 : forall ws n (a : arr), pend_view 0 ws n a = a.
Proof. reflexivity. Qed.

Lemma HZn_m0 : forall s1 s2, ds_matches s1 = 0 ->
  (ds_level s1 = 0 ->
   exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
               /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2)) ->
  HZn s1 s2.
Proof.
  intros s1 s2 M H. unfold HZn. intros L _. rewrite M, !pend_view_0. exact (H L).
Qed.

(** an all-zero head with no slide pending and nothing buffered gives the pair (no w_size premise): init, reset *)
Lemma HZ14_empty0 : forall s1 s2, ds_matches s1 = 0 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) -> ds_lookahead s1 = 0 -> HZ14 s1 s2.
Proof.
  intros s1 s2 M0 Z0 LK. split; [| split; [| split]].
  - apply HZn_m0; [exact M0|]. intros _. exists (fun _ : Z => False).
    split; [apply hc_inv_empty; exact Z0 | split; [| split]; intros p []].
  - intros _. exists (fun _ : Z => False). split; [apply hc_inv_empty; exact Z0 | split; intros p []].
  - intros _. exact M0.
  - intros _. exact (FWQ14_look0 s1 LK).
Qed.
