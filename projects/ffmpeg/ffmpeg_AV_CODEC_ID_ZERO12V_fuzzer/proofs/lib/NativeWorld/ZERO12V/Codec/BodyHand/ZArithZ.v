(* SCRATCH (runs/zero12v-body, job zero12v-body / B142; rule 9).  Pure Z arithmetic of zero12v_decode_frame
   (no world imports): the reciprocal division of the default stride, the stride selection and the acceptance
   equivalence (CFG.md "Arithmetic domain and stride"), and the group / tail bounds of the row loop. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

(* 0x95020..0x95044: s8 = hi32 (sext32 (8w) * 0x55555556) + sign bit = floor (8w / 3) for 0 <= 8w < 2^31 *)
Lemma recip3 : forall n, 0 <= n < 2 ^ 31 -> (n * 1431655766) / 2 ^ 32 = n / 3.
Proof.
  intros n Hn.
  pose proof (Z.div_mod n 3 ltac:(lia)) as H3. pose proof (Z.mod_pos_bound n 3 ltac:(lia)) as Hm.
  set (q := n / 3) in *. set (r := n mod 3) in *.
  assert (E : n * 1431655766 = q * 2 ^ 32 + (2 * q + r * 1431655766)) by (rewrite H3; ring).
  rewrite E, Z.add_comm, Z.div_add by lia.
  rewrite Z.div_small; [lia|].
  assert (Hr : r = 0 \/ r = 1 \/ r = 2) by lia.
  destruct Hr as [Hr | [Hr | Hr]]; rewrite Hr in *; lia.
Qed.

Definition sw32 (z : Z) : Z := let m := z mod 2 ^ 32 in if m <? 2 ^ 31 then m else m - 2 ^ 32.
Lemma sw32_small : forall z, - 2 ^ 31 <= z < 2 ^ 31 -> sw32 z = z.
Proof.
  intros z Hz. unfold sw32. destruct (Z_lt_le_dec z 0).
  - rewrite <- (Z.mod_unique z (2 ^ 32) (-1) (z + 2 ^ 32)) by lia.
    destruct (Z.ltb_spec (z + 2 ^ 32) (2 ^ 31)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ 31)); lia.
Qed.

(* the dimension domain of canonical dims_g, as the decoder needs it *)
Definition dom (w h sz : Z) : Prop := 2 <= w < 2 ^ 21 /\ 1 <= h < 2 ^ 21 /\ w * h < 2 ^ 28 /\ 0 <= sz < 2 ^ 31.
Definition B3 (w : Z) : Z := (8 * w) / 3.

(* the machine's stride: selected q = sz / h (exact division, signed32 3q >= 8w) when the tag matches, else B *)
Definition sel_ok (tag_eq : bool) (w h sz : Z) : bool :=
  tag_eq && (sz mod h =? 0) && (8 * w <=? sw32 (3 * (sz / h))).
Definition stride_m (tag_eq : bool) (w h sz : Z) : Z := if sel_ok tag_eq w h sz then sz / h else B3 w.

Lemma sel_ge : forall t w h sz, dom w h sz -> sel_ok t w h sz = true -> 8 * w <= 3 * (sz / h) /\ h * (sz / h) = sz.
Proof.
  intros t w h sz (Hw & Hh & Hwh & Hs) H. unfold sel_ok in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [_ Hm]. apply Z.eqb_eq in Hm. apply Z.leb_le in H3.
  assert (Hq : 0 <= sz / h <= sz) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; nia).
  split.
  - destruct (Z_lt_le_dec (3 * (sz / h)) (2 ^ 31)) as [Hl|Hl].
    + rewrite sw32_small in H3 by lia. exact H3.
    + lia.   (* 3q >= 2^31 > 8w: the selection holds over Z even when signed32 (3q) wraps *)
  - pose proof (Z.div_mod sz h ltac:(lia)). lia.
Qed.

Lemma stride_ge : forall t w h sz, dom w h sz -> B3 w <= stride_m t w h sz.
Proof.
  intros t w h sz D. unfold stride_m. destruct (sel_ok t w h sz) eqn:E; [|lia].
  destruct (sel_ge t w h sz D E) as [H3 _]. unfold B3. apply Z.div_le_upper_bound; lia.
Qed.

Lemma hB_small : forall w h sz, dom w h sz -> 0 <= h * B3 w < 2 ^ 31.
Proof.
  intros w h sz (Hw & Hh & Hwh & Hs). unfold B3.
  assert (0 <= (8 * w) / 3 <= 8 * w / 3) by (split; [apply Z.div_pos|]; lia).
  assert ((8 * w) / 3 * 3 <= 8 * w) by (pose proof (Z.mul_div_le (8 * w) 3); lia).
  nia.
Qed.

(* 0x95070..0x95078: accept iff sz >= signed32 (h * stride); this is exactly h * B3 w <= sz *)
Theorem accept_iff : forall t w h sz, dom w h sz ->
  (sw32 (h * stride_m t w h sz) <= sz <-> h * B3 w <= sz).
Proof.
  intros t w h sz D. pose proof (hB_small w h sz D) as HB. unfold stride_m.
  destruct (sel_ok t w h sz) eqn:E.
  - destruct (sel_ge t w h sz D E) as [H3 He]. destruct D as (Hw & Hh & Hwh & Hs).
    rewrite He, sw32_small by lia. split; [|lia]. intros _.
    assert (B3 w <= sz / h) by (unfold B3; apply Z.div_le_upper_bound; lia). nia.
  - rewrite sw32_small by lia. lia.
Qed.

Lemma accept_stride : forall t w h sz, dom w h sz -> h * B3 w <= sz ->
  B3 w <= stride_m t w h sz /\ h * stride_m t w h sz <= sz /\ 0 <= h * stride_m t w h sz < 2 ^ 31.
Proof.
  intros t w h sz D HB. pose proof (stride_ge t w h sz D). pose proof (hB_small w h sz D).
  unfold stride_m in *. destruct (sel_ok t w h sz) eqn:E.
  - destruct (sel_ge t w h sz D E) as [_ He]. destruct D as (_ & _ & _ & Hs). lia.
  - destruct D as (_ & _ & _ & Hs). lia.
Qed.

(* row loop: a full group (w - 6j >= 6) has 16 packet bytes left in its row *)
Lemma full_group : forall w st j, 0 <= j -> B3 w <= st -> 6 * j + 6 <= w -> 16 * j + 16 <= st.
Proof.
  intros w st j Hj Hs Hw. unfold B3 in Hs.
  assert (16 * j + 16 <= (8 * w) / 3) by (apply Z.div_le_lower_bound; lia). lia.
Qed.
(* the tail group: x = 6 * (w / 6) when w mod 6 <> 0, r = w - x in [1, 5] *)
Lemma tail_r : forall w, 0 <= w -> w mod 6 <> 0 -> 1 <= w - 6 * (w / 6) <= 5.
Proof. intros w Hw Hm. pose proof (Z.div_mod w 6 ltac:(lia)). pose proof (Z.mod_pos_bound w 6 ltac:(lia)). lia. Qed.
(* the U / V copy length 2 * trunc ((r + 1) / 2) (0x95158..0x95168), at most 6 bytes; the Y copy 2r at most 10 *)
Lemma uv_len : forall r, 1 <= r <= 5 -> 2 <= 2 * ((r + 1) / 2) <= 6 /\ 2 * ((r + 1) / 2) = 2 * ((r + 1) / 2).
Proof. intros r Hr. assert (Hc : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5) by lia. destruct Hc as [E|[E|[E|[E|E]]]]; rewrite E; cbn; lia. Qed.
